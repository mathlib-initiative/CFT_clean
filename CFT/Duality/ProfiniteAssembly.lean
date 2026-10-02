/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.FiniteLayerHomologyTransitionContinuous
import CFT.ProfiniteCohomology.CompactBoundedExponent
import CFT.ProfiniteCohomology.Tate
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits

/-!
# Duality — the profinite deflation limit assembling `Ĥⁱ(G,Hom(A,C))` (`i ≤ 0`)

This module discharges task `dual-3-2-3`: the cofiltered-limit assembly of the
`ProfiniteGrp`-valued deflation inverse system of the compact bounded-exponent
finite layers `Ĥⁱ(G/U, Hom(A,C)^U)` (`i ≤ 0`), giving the profinite topology on
`Ĥⁱ(G,Hom(A,C))` claimed in blueprint `dual:topological-pairing`(a)
(blueprint.tex lines ~8244–8248: "the projective limit of these profinite groups
along the continuous deflation maps, and an inverse limit of profinite groups is
profinite").

It mirrors `CFT.ProfiniteCohomology.tateProfiniteFiniteDiagram` /
`tateProfiniteProfiniteGrp` / `tateProfinite_addEquiv_profiniteGrp`, but the
`ProfiniteGrp` layers are assembled from the *compact bounded-exponent* layers of
`CFT/Duality/FiniteLayerCompact.lean` (via `dual-3-2-1`'s
`exists_profiniteGrp_of_compact_boundedExponent` /
`totallyDisconnectedSpace_of_compact_boundedExponent`) rather than from
`FiniteGrp`, since `Hom(A,C)` is not finitely generated over `ℤ`.  The deflation
transitions are continuous by `dual-3-2-2-2-3`'s
`tateProfiniteTransition_continuous`.

No new `sorry`/`axiom`.  Faithful to blueprint `dual:topological-pairing`(a).
-/

open CategoryTheory CategoryTheory.Limits Rep CFT.ProfiniteCohomology CFT.ClassFormations

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C))

/-- **The compact bounded-exponent layer as a `ProfiniteGrp`**
(`dual:topological-pairing`(a), blueprint.tex ~8244–8248).  The finite Tate layer
`Ĥⁱ(G/U, Hom(A,C)^U) = (tateProfiniteDiagram (homRep A C) i hi).obj U`, endowed
with the compact Hausdorff topological-group structure `finiteLayerHomologyTopology`
of `dual-3-2-2` and shown totally disconnected via bounded exponent
(`totallyDisconnectedSpace_of_compact_boundedExponent`, `dual-3-2-1`), packaged
multiplicatively as a `ProfiniteGrp`. -/
-- blueprint.tex dual:topological-pairing (a) (finite layer as a profinite group)
@[implicit_reducible]
noncomputable def homRepProfiniteGrpLayer (U : OpenNormalSubgroup G) (i : ℤ)
    (_hi : i ≤ 0) :
    ProfiniteGrp.{0} := by
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI top : TopologicalSpace
      ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) :=
    finiteLayerHomologyTopology A C hlc U i
  haveI hc : @CompactSpace _ top := finiteLayerHomologyTopology_compactSpace A C hlc U i
  haveI ht2 : @T2Space _ top := finiteLayerHomologyTopology_t2Space A C hlc U i
  haveI htg : @IsTopologicalAddGroup _ top _ :=
    finiteLayerHomologyTopology_isTopologicalAddGroup A C hlc U i
  haveI htd : @TotallyDisconnectedSpace _ top :=
    totallyDisconnectedSpace_of_compact_boundedExponent
      ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))
      (n := Fintype.card (G ⧸ (U : Subgroup G))) Fintype.card_pos
      (fun x => card_quot_smul_finiteLayer A C U i x)
  haveI htdM : TotallyDisconnectedSpace
      (Multiplicative ((tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))) :=
    htd
  exact ProfiniteGrp.of
    (Multiplicative ((tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))))

/-- **The continuous deflation transition between the profinite layers**
(`dual:topological-pairing`(a), blueprint.tex ~8244–8248).  The multiplicative
reinterpretation of the additive deflation transition
`tateProfiniteTransition (homRep A C) hVU i hi`, continuous by
`tateProfiniteTransition_continuous` (`dual-3-2-2-2-3`), as a `ProfiniteGrp`
morphism `homRepProfiniteGrpLayer V ⟶ homRepProfiniteGrpLayer U`. -/
-- blueprint.tex dual:topological-pairing (a) (continuous deflation between profinite layers)
@[implicit_reducible]
noncomputable def homRepProfiniteGrpTransition {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : i ≤ 0) :
    homRepProfiniteGrpLayer A C hlc V i hi ⟶ homRepProfiniteGrpLayer A C hlc U i hi := by
  letI : Fintype (G ⧸ (V : Subgroup G)) := Fintype.ofFinite _
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI topV : TopologicalSpace
      ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :=
    finiteLayerHomologyTopology A C hlc V i
  letI topU : TopologicalSpace
      ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) :=
    finiteLayerHomologyTopology A C hlc U i
  haveI : @CompactSpace _ topV := finiteLayerHomologyTopology_compactSpace A C hlc V i
  haveI : @T2Space _ topV := finiteLayerHomologyTopology_t2Space A C hlc V i
  haveI : @IsTopologicalAddGroup _ topV _ :=
    finiteLayerHomologyTopology_isTopologicalAddGroup A C hlc V i
  haveI htdV : @TotallyDisconnectedSpace _ topV :=
    totallyDisconnectedSpace_of_compact_boundedExponent
      ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))
      (n := Fintype.card (G ⧸ (V : Subgroup G))) Fintype.card_pos
      (fun x => card_quot_smul_finiteLayer A C V i x)
  haveI : TotallyDisconnectedSpace
      (Multiplicative ((tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))) :=
    htdV
  haveI : @CompactSpace _ topU := finiteLayerHomologyTopology_compactSpace A C hlc U i
  haveI : @T2Space _ topU := finiteLayerHomologyTopology_t2Space A C hlc U i
  haveI : @IsTopologicalAddGroup _ topU _ :=
    finiteLayerHomologyTopology_isTopologicalAddGroup A C hlc U i
  haveI htdU : @TotallyDisconnectedSpace _ topU :=
    totallyDisconnectedSpace_of_compact_boundedExponent
      ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))
      (n := Fintype.card (G ⧸ (U : Subgroup G))) Fintype.card_pos
      (fun x => card_quot_smul_finiteLayer A C U i x)
  haveI : TotallyDisconnectedSpace
      (Multiplicative ((tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))) :=
    htdU
  exact ProfiniteGrp.ofHom
    { toMonoidHom :=
        (tateProfiniteTransition (homRep A C) hVU i hi).hom.toAddMonoidHom.toMultiplicative
      continuous_toFun := tateProfiniteTransition_continuous A C hlc hVU i hi }

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- The underlying function of `homRepProfiniteGrpTransition` is (definitionally)
the additive deflation transition `tateProfiniteTransition (homRep A C) hVU i hi`. -/
theorem homRepProfiniteGrpTransition_apply {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : i ≤ 0)
    (x : homRepProfiniteGrpLayer A C hlc V i hi) :
    homRepProfiniteGrpTransition A C hlc hVU i hi x
      = (tateProfiniteTransition (homRep A C) hVU i hi).hom x :=
  rfl

/-- **The `ProfiniteGrp`-valued deflation inverse system** of the compact
bounded-exponent finite layers `Ĥⁱ(G/U, Hom(A,C)^U)` (`i ≤ 0`)
(`dual:topological-pairing`(a), blueprint.tex ~8244–8248).  The `ProfiniteGrp`
analogue of `tateProfiniteFiniteDiagram`: objects are the profinite layers
`homRepProfiniteGrpLayer`, transitions the continuous deflation maps
`homRepProfiniteGrpTransition`; functoriality is inherited from
`tateProfiniteTransition_self` / `tateProfiniteTransition_comp`. -/
-- blueprint.tex dual:topological-pairing (a) (ProfiniteGrp deflation inverse system)
@[implicit_reducible]
noncomputable def homRepProfiniteGrpDiagram (i : ℤ) (hi : i ≤ 0) :
    OpenNormalSubgroup G ⥤ ProfiniteGrp.{0} where
  obj U := homRepProfiniteGrpLayer A C hlc U i hi
  map {V U} f := homRepProfiniteGrpTransition A C hlc
    (show (V : Subgroup G) ≤ (U : Subgroup G) from fun _ hx => (leOfHom f) hx) i hi
  map_id U := by
    apply ProfiniteGrp.hom_ext
    apply DFunLike.ext
    intro x
    rw [ProfiniteGrp.hom_id]
    change (tateProfiniteTransition (homRep A C) _ i hi).hom x = x
    rw [tateProfiniteTransition_self (homRep A C) i hi]
    rfl
  map_comp {V U W} f g := by
    apply ProfiniteGrp.hom_ext
    apply DFunLike.ext
    intro x
    rw [ProfiniteGrp.hom_comp]
    change (tateProfiniteTransition (homRep A C) _ i hi).hom x
        = (tateProfiniteTransition (homRep A C) _ i hi).hom
          ((tateProfiniteTransition (homRep A C) _ i hi).hom x)
    rw [← tateProfiniteTransition_comp (homRep A C)
      (show (V : Subgroup G) ≤ (U : Subgroup G) from fun _ hx => (leOfHom f) hx)
      (show (U : Subgroup G) ≤ (W : Subgroup G) from fun _ hx => (leOfHom g) hx) i hi]
    rfl

/-- **The profinite group `Ĥⁱ(G,Hom(A,C))` for `i ≤ 0`**
(`dual:topological-pairing`(a), blueprint.tex ~8244–8248): the cofiltered `limit`
in `ProfiniteGrp` of the deflation inverse system `homRepProfiniteGrpDiagram`.  An
inverse limit of profinite groups is profinite. -/
-- blueprint.tex dual:topological-pairing (a) (Ĥⁱ(G,Hom(A,C)) as a ProfiniteGrp, i ≤ 0)
@[implicit_reducible]
noncomputable def homRepProfiniteGrp (i : ℤ) (hi : i ≤ 0) : ProfiniteGrp.{0} :=
  limit (homRepProfiniteGrpDiagram A C hlc i hi)

/-- The forgetful functor `ProfiniteGrp ⥤ Type` preserves every limit: it factors as
`forget₂ ProfiniteGrp Profinite ⋙ forget Profinite`, and both factors preserve limits. -/
private theorem preservesLimit_forget_profiniteGrp {J : Type} [SmallCategory J]
    (K : J ⥤ ProfiniteGrp.{0}) : PreservesLimit K (forget ProfiniteGrp) := by
  have h1 : PreservesLimit K (forget₂ ProfiniteGrp Profinite ⋙ forget Profinite) :=
    inferInstance
  rwa [HasForget₂.forget_comp] at h1

/-- **Projection-compatible transport datum** for the profinite structure on
`Ĥⁱ(G,Hom(A,C))` (`i ≤ 0`, `dual:topological-pairing`(a)).

Unlike the bare `Nonempty` faithfulness equivalence
`homRep_addEquiv_profiniteGrp`, this bundles a *concrete* additive equivalence
`Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ Ĥⁱ(G,Hom(A,C))` together with the
record that it commutes with the cofiltered-limit projections: composing with the
`ModuleCat` layer projection `tateProfiniteπ (homRep A C) i hi U` recovers the
underlying function of the `ProfiniteGrp` limit projection
`limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U`.  This is the `eSrc`/`hSrcπ`
incarnation datum the general-branch five-lemma proof (`dual-4-4`) requires for
its `Hom(-,C)` corners; it mirrors
`CFT.ProfiniteCohomology.TateProfiniteTransportGrp`. -/
-- blueprint.tex dual:topological-pairing (a) (projection-compatible transport, `i ≤ 0`)
structure HomRepProfiniteTransportGrp (i : ℤ) (hi : i ≤ 0) where
  /-- The transport additive equivalence
  `Additive ↥(Ĥⁱ_prof(Hom(A,C))) ≃+ Ĥⁱ(G,Hom(A,C))`. -/
  addEquiv : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i)
  /-- Projection compatibility (the cone-leg law `hSrcπ`): `addEquiv` intertwines
  the `ModuleCat` layer projection `tateProfiniteπ` with the `ProfiniteGrp` limit
  projection `limit.π (homRepProfiniteGrpDiagram …)`. -/
  π_apply : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
    (tateProfiniteπ (homRep A C) i hi U) (addEquiv (Additive.ofMul a))
      = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a

/-- **Construction of the projection-compatible transport** for the profinite
structure on `Ĥⁱ(G,Hom(A,C))` (`dual:topological-pairing`(a), `i ≤ 0`).

Builds the section-based bijection `e : ↥(limit F) ≃ ↥(limit D)` between the two
cofiltered limits, *keeping* the projection-commutation fact
`hchar : limit.π D U (e a) = limit.π F U a` (which `homRep_addEquiv_profiniteGrp`,
derived from this, discards), and composes with the `eqToHom` identification
`Ĥⁱ(G,Hom(A,C)) = limit D`.  Mirrors
`CFT.ProfiniteCohomology.tateProfiniteTransportGrp`. -/
-- blueprint.tex dual:topological-pairing (a) (projection-compatible transport, `i ≤ 0`)
-- Length (~70 lines). Necessary? Mostly: the two limits live in different concrete categories
-- (`ProfiniteGrp`, `ModuleCat ℤ`), so the bijection is built from the type-level sections of both
-- diagrams (inverse pair + projection law + additivity). It was duplicated verbatim in
-- `homRep_addEquiv_profiniteGrp`; that theorem is now a one-line corollary of this definition, and
-- the forgetful-preservation step is the separate lemma `preservesLimit_forget_profiniteGrp`.
-- General lemma to extract? Yes in principle ("limits of a `ProfiniteGrp`- and a `ModuleCat ℤ`-
-- diagram with the same underlying `Type`-diagram have additively equivalent points"); its twin
-- `ProfiniteCohomology.tateProfiniteTransportGrp` is not in this repository yet, so the shared
-- lemma belongs with whichever port lands second. Strategy circular? No.
noncomputable def homRepProfiniteTransportGrp (i : ℤ) (hi : i ≤ 0) :
    HomRepProfiniteTransportGrp A C hlc i hi := by
  classical
  set D := tateProfiniteDiagram (homRep A C) i hi with hDdef
  set F := homRepProfiniteGrpDiagram A C hlc i hi with hFdef
  haveI := preservesLimit_forget_profiniteGrp F
  let tP := isLimitOfPreserves (forget ProfiniteGrp) (limit.isLimit F)
  let tM := isLimitOfPreserves (forget (ModuleCat ℤ)) (limit.isLimit D)
  let sP := Types.isLimitEquivSections tP
  let sM := Types.isLimitEquivSections tM
  let sec : ↥(limit F) → (D ⋙ forget (ModuleCat ℤ)).sections := fun a =>
    ⟨fun j => (sP a).val j, fun {u v} f => (sP a).property f⟩
  let secBack : ↥(limit D) → (F ⋙ forget ProfiniteGrp).sections := fun z =>
    ⟨fun j => (sM z).val j, fun {u v} f => (sM z).property f⟩
  let e : ↥(limit F) ≃ ↥(limit D) :=
    { toFun := fun a => sM.symm (sec a)
      invFun := fun z => sP.symm (secBack z)
      left_inv := fun a => by
        dsimp only
        have h : secBack (sM.symm (sec a)) = sP a := by
          apply Subtype.ext; funext j
          change (sM (sM.symm (sec a))).val j = (sP a).val j
          rw [Equiv.apply_symm_apply]
        rw [h, sP.symm_apply_apply]
      right_inv := fun z => by
        dsimp only
        have h : sec (sP.symm (secBack z)) = sM z := by
          apply Subtype.ext; funext j
          change (sP (sP.symm (secBack z))).val j = (sM z).val j
          rw [Equiv.apply_symm_apply]
        rw [h, sM.symm_apply_apply] }
  have hcharP : ∀ (a : ↥(limit F)) (j), (sP a).val j = limit.π F j a := fun a j =>
    Types.isLimitEquivSections_apply tP j a
  have hcharM : ∀ (z : ↥(limit D)) (j), (sM z).val j = limit.π D j z := fun z j =>
    Types.isLimitEquivSections_apply tM j z
  have hchar : ∀ (a : ↥(limit F)) (j), limit.π D j (e a) = limit.π F j a := by
    intro a j
    have h : limit.π D j (e a) = (sM (e a)).val j := (hcharM (e a) j).symm
    rw [h]
    change (sM (sM.symm (sec a))).val j = limit.π F j a
    rw [sM.apply_symm_apply]
    change (sP a).val j = limit.π F j a
    exact hcharP a j
  have key : ∀ a b : ↥(limit F), e (a * b) = e a + e b := by
    intro a b
    apply Concrete.limit_ext D
    intro j
    rw [hchar (a * b) j, map_mul, map_add, hchar a j, hchar b j]
    rfl
  let addE : Additive ↥(limit F) ≃+ ↥(limit D) :=
    { toFun := fun x => e (Additive.toMul x)
      invFun := fun z => Additive.ofMul (e.symm z)
      left_inv := fun x => by
        change Additive.ofMul (e.symm (e (Additive.toMul x))) = x
        rw [e.symm_apply_apply]; rfl
      right_inv := fun z => by
        change e (e.symm z) = z
        exact e.apply_symm_apply z
      map_add' := fun x y => key _ _ }
  let eqE : ↥(tateProfinite (homRep A C) i) ≃+ ↥(limit D) :=
    (eqToIso (tateProfinite_of_nonpos (homRep A C) i hi)).toLinearEquiv.toAddEquiv
  refine { addEquiv := addE.trans eqE.symm, π_apply := ?_ }
  intro U a
  change (tateProfiniteπ (homRep A C) i hi U) (eqE.symm (e a)) = limit.π F U a
  -- rc3 (BUMP.md A.1): `rw [tateProfiniteπ, ModuleCat.comp_apply]` no longer splits the
  -- composite whose codomain is the functor-object seam `D.obj U`; state the pointwise form
  -- (BUMP.md A.1 addenda, `TateProfiniteTopologyLC` row).
  have hcancel : (eqToHom (tateProfinite_of_nonpos (homRep A C) i hi)) (eqE.symm (e a)) = e a := by
    change eqE (eqE.symm (e a)) = e a
    rw [eqE.apply_symm_apply]
  change (limit.π D U) ((eqToHom (tateProfinite_of_nonpos (homRep A C) i hi)) (eqE.symm (e a)))
    = limit.π F U a
  rw [hcancel]
  exact hchar a U

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Faithfulness of the profinite structure** (`dual:topological-pairing`(a)):
the underlying additive group of the profinite group `homRepProfiniteGrp` is
(additively) `Ĥⁱ(G,Hom(A,C)) = tateProfinite (homRep A C) i`.  Both are the
cofiltered limit of the *same* finite-layer diagram — one in `ProfiniteGrp`, one
in `ModuleCat ℤ` — so the underlying abelian groups agree.  The `addEquiv` field of the
projection-compatible transport `homRepProfiniteTransportGrp` (section-transport
argument mirroring `CFT.ProfiniteCohomology.tateProfinite_addEquiv_profiniteGrp`). -/
-- blueprint.tex dual:topological-pairing (a) (profinite group is Ĥⁱ(G,Hom(A,C)))
theorem homRep_addEquiv_profiniteGrp (i : ℤ) (hi : i ≤ 0) :
    Nonempty (Additive ↥(homRepProfiniteGrp A C hlc i hi)
      ≃+ ↥(tateProfinite (homRep A C) i)) :=
  ⟨(homRepProfiniteTransportGrp A C hlc i hi).addEquiv⟩

end CFT.Duality
