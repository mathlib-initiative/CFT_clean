/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerCocone

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitReflect

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyCochainColimit


/-!
# Part 7: cohomology of a profinite group as a colimit over finite layers

This module proves the **colimit description** of continuous group cohomology of
a profinite group `G` with discrete coefficients `A`:

> the inflation direct system `(Hⁿ_cont(G ⧸ U, A^U))_U` over the open normal
> subgroups `U` (ordered by reverse inclusion) has the continuous cohomology
> `Hⁿ_cont(G, A)` as its filtered colimit, the structure maps being the
> canonical inflations `continuousInf`.
>
> -- blueprint.tex profinite-cohom:colim (Prop; "Colimit description")

The cocone objects themselves (`finiteLayerSystemCont`, `finiteLayerCocone`,
`finiteLayerCoconeDiscrete`) live in `FiniteLayerCocone.lean`, which this file
re-exports. Here we assemble the single remaining theorem
`isColimit_finiteLayerCocone`: that `finiteLayerCocone A n` is a colimit cocone.

## The proof

The blueprint proof runs at the cochain level: the natural map
`Θ : colim_U C•(G ⧸ U, A^U) → C•(G, A)` is an isomorphism of complexes, and
filtered colimits are exact and commute with cohomology. This is formalised in
three pieces, all of which depend on the cocone objects of `FiniteLayerCocone.lean`:

* `HomologyCochainColimit.lean` gives `isColimit_homology_finiteLayerCochainCocone`:
  the degree-`n` homology functor sends the inhomogeneous continuous-cochain
  cocone `finiteLayerCochainCocone A` to a colimit cocone in `ModuleCat k`;
* `ColimitBridge.lean` gives the homology-level bridge isos `bridgeG` (`Φ_G`),
  `bridgeU` (`Φ_U`) reconciling Mathlib's `continuousCohomology` model (forgotten
  into `ModuleCat k`) with the homology of the inhomogeneous cochain complex,
  together with the inflation-compatibility squares
  `bridgeU_comp_contCochainInflation` and `continuousInflationMap_comp_bridgeV`;
* `ColimitReflect.lean` gives `isColimit_finiteLayerCocone_of_forget`: a
  `ModuleCat`-level colimit of the forgotten finite-layer cocone reflects (using
  discreteness of the coefficients) to a colimit in `TopModuleCat k`.

The assembly transports the `ModuleCat` homology colimit along the bridge
(`bridgeU` on the diagram, `bridgeG` on the apex; naturality/compatibility from
the two squares) to a `ModuleCat` colimit of
`(forgetTopModuleCat k).mapCocone (finiteLayerCocone A n)`, then reflects it back
to `TopModuleCat k`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  -- The coefficient module is taken in the same universe as the group. This is
  -- the setting in which the `ModuleCat`-level homology colimit
  -- (`isColimit_homology_finiteLayerCochainCocone`) and the homology bridge are
  -- available, and it is the setting in which every consumer instantiates the
  -- colimit description. It is no mathematical restriction: for any concrete
  -- profinite group and discrete module everything lives in one universe.
  (A : Rep.{u, u, u} k G)

/-- The degree-`n` homology functor on `CochainComplex (ModuleCat k) ℕ`, spelled
out for the assembly below. -/
private noncomputable abbrev homologyFunctorN (n : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n

/-- **The bridge natural isomorphism of finite-layer diagrams.**

Componentwise `bridgeU A U.unop n`, this natural iso identifies the forgotten
continuous finite-layer inflation system
`finiteLayerSystemCont A n ⋙ forgetTopModuleCat k` (in `ModuleCat k`) with the
homology of the inhomogeneous continuous-cochain system
`finiteLayerCochainSystem A ⋙ homologyFunctorN n`. Naturality is the
transition-map compatibility square `continuousInflationMap_comp_bridgeV`. -/
-- blueprint.tex profinite-cohom:colim (bridge iso of finite-layer diagrams)
@[implicit_reducible]
noncomputable def finiteLayerBridgeNatIso (n : ℕ) :
    finiteLayerSystemCont A n ⋙ forgetTopModuleCat k ≅
      finiteLayerCochainSystem A ⋙
        HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n :=
  NatIso.ofComponents (fun U => bridgeU A U.unop n) (by
    intro U V f
    -- `f : U ⟶ V` in `(OpenNormalSubgroup G)ᵒᵖ` corresponds to `V.unop ≤ U.unop`
    exact continuousInflationMap_comp_bridgeV A
      (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) n)

-- blueprint.tex profinite-cohom:functor-limit (b) (the `ModuleCat`-level forgotten colimit)
omit [T2Space G] in
/-- **The `ModuleCat`-level forgotten finite-layer colimit** (`profinite-cohom:colim`,
`ModuleCat` half of `profinite-cohom:functor-limit` (b)). Applying the forgetful
functor `forgetTopModuleCat k` to the finite-layer inflation cocone of a discrete
module yields a colimit cocone in `ModuleCat k`, with apex
`(forgetTopModuleCat k).obj (Hⁿ_cont(G, A))`. This is the intermediate
`ModuleCat`-level colimit that `isColimit_finiteLayerCocone` reflects back to
`TopModuleCat k`; it is exported separately so that colimits over reindexed
(codomain-side) systems in `ModuleCat k` can be produced by whiskering it along a
final functor. -/
theorem isColimit_forget_finiteLayerCocone (hA : IsDiscrete A) (n : ℕ) :
    Nonempty (IsColimit ((forgetTopModuleCat k).mapCocone (finiteLayerCocone A n))) := by
  -- The `ModuleCat k` homology colimit of the inhomogeneous cochain cocone.
  obtain ⟨hcoch⟩ := isColimit_homology_finiteLayerCochainCocone A hA n
  -- Precompose it along the bridge iso of diagrams to a colimit over the
  -- forgotten continuous finite-layer system.
  set α := finiteLayerBridgeNatIso A n with hα
  have hpre : IsColimit
      ((Cocone.precompose α.hom).obj
        ((homologyFunctorN (k := k) n).mapCocone (finiteLayerCochainCocone A))) :=
    (IsColimit.precomposeHomEquiv α _).symm hcoch
  -- That precomposed cocone is isomorphic (via `bridgeG` on the apex) to the
  -- forgotten finite-layer inflation cocone.
  refine ⟨hpre.ofIsoColimit (Cocone.ext (bridgeG A hA n).symm ?_)⟩
  intro U
  -- leg compatibility: `bridgeU ≫ homology(contCochainInflation) ≫ bridgeG⁻¹`
  -- `= forget(continuousInf)`.
  have hsq := bridgeU_comp_contCochainInflation A hA U.unop n
  simp only [Iso.symm_hom, Cocone.precompose_obj_ι, NatTrans.comp_app, hα,
    finiteLayerBridgeNatIso, Functor.mapCocone_ι_app, finiteLayerCochainCocone_ι_app,
    finiteLayerCocone_ι_app]
  exact (Iso.comp_inv_eq _).2 hsq

omit [T2Space G] in
/-- **Colimit description of profinite cohomology** (`profinite-cohom:colim`).
For a profinite group `G` and a discrete `G`-module `A`, the inflation cocone
`finiteLayerCocone A n` exhibits the continuous cohomology `Hⁿ_cont(G, A)` as the
filtered colimit `varinjlim_U Hⁿ_cont(G ⧸ U, A^U)` over the open normal subgroups
`U` (ordered by reverse inclusion), for every `n ≥ 0`. Equivalently, the
canonical map `varinjlim_U Hⁿ_cont(G ⧸ U, A^U) → Hⁿ_cont(G, A)` is an
isomorphism. -/
-- blueprint.tex profinite-cohom:colim (Prop; "Colimit description")
theorem isColimit_finiteLayerCocone (hA : IsDiscrete A) (n : ℕ) :
    Nonempty (IsColimit (finiteLayerCocone A n)) := by
  -- Reflect the `ModuleCat` colimit back to `TopModuleCat k`.
  obtain ⟨hforget⟩ := isColimit_forget_finiteLayerCocone A hA n
  exact ⟨isColimit_finiteLayerCocone_of_forget A n hforget⟩

end ContinuousCohomology
