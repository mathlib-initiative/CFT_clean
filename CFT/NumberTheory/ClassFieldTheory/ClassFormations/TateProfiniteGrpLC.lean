/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerTateProfiniteGrp

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateTransitionContinuity


/-!
# The level-compact profinite Tate diagram in `ProfiniteGrp` and its limit

For a level-compact coefficient representation `C : Rep k G` (`IsLevelCompact C`)
and a degree `n ≤ 0`, `class-formations-6-5-5-5-3-1`
(`CFT/ClassFormations/LayerTateProfiniteGrp.lean`) packages each finite-layer Tate
group `Ĥⁿ(G/U, Cᵁ)` as a profinite group `layerTateProfiniteGrpLC C hlc U n hn`,
and `class-formations-6-5-5-5-2-4`
(`CFT/ClassFormations/TateTransitionContinuity.lean`) proves that the deflation
transitions `tateProfiniteTransition C hVU n hn` are continuous for the layer
topologies `wholeLayerTopology`.

This module assembles these into a diagram in `ProfiniteGrp`,

  `tateProfiniteDiagramLC C hlc n hn : OpenNormalSubgroup G ⥤ ProfiniteGrp`,

whose object at `U` is `layerTateProfiniteGrpLC C hlc U n hn` and whose morphism
on `f : V ⟶ U` is the deflation transition `tateProfiniteTransition C hVU n hn`,
reinterpreted multiplicatively (`AddMonoidHom.toMultiplicative`) and made into a
`ProfiniteGrp` morphism using its continuity, and takes its cofiltered limit

  `tateProfiniteProfiniteGrpLC C hlc n hn : ProfiniteGrp
      := limit (tateProfiniteDiagramLC C hlc n hn)`.

This mirrors the `Rep ℤ`/`Module.Finite` template
`tateProfiniteProfiniteGrp` (`CFT/ProfiniteCohomology/Tate.lean`), but the layers
here are profinite (not necessarily finite), so the diagram is built *directly*
in `ProfiniteGrp` rather than through `forget₂ FiniteGrp ProfiniteGrp`. The
functor laws follow from `tateProfiniteTransition_self` /
`tateProfiniteTransition_comp` already in `Tate.lean`.

This is the second step (`class-formations-6-5-5-5-3-2`) of the assembly
`class-formations-6-5-5-5-3` (blueprint `cf:universal-norms-lc`,
blueprint.tex 7268–7302); it feeds `class-formations-6-5-5-5-3-3` and `-3-4`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The deflation transition as a `ProfiniteGrp` morphism between the
level-compact Tate layers** (`cf:universal-norms-lc`, blueprint.tex 7268–7302).

For `C : Rep k G` level-compact, `V ≤ U` open normal and `n ≤ 0`, the profinite
Tate deflation transition `tateProfiniteTransition C hVU n hn : Ĥⁿ(G/V, Cⱽ) ⟶
Ĥⁿ(G/U, Cᵁ)` (a `ModuleCat k` map, hence an additive group hom), reinterpreted
multiplicatively via `AddMonoidHom.toMultiplicative` and bundled with its
continuity (`tateProfiniteTransition_continuous`,
`class-formations-6-5-5-5-2-4`) as a morphism of profinite groups
`layerTateProfiniteGrpLC C hlc V n hn ⟶ layerTateProfiniteGrpLC C hlc U n hn`. -/
-- blueprint.tex cf:universal-norms-lc (continuous deflation transition in ProfiniteGrp, n ≤ 0)
-- Transparent wrapper (`ProfiniteGrp.ofHom` of a known map):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteGrpTransitionLC (C : Rep k G) (hlc : IsLevelCompact C)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (n : ℤ) (hn : n ≤ 0) :
    layerTateProfiniteGrpLC C hlc V n hn ⟶ layerTateProfiniteGrpLC C hlc U n hn :=
  letI tV : TopologicalSpace ((tateCohomologyFunctor n).obj
      (Rep.quotientToInvariants C V.toSubgroup)) :=
    wholeLayerTopology hlc V n
  letI tU : TopologicalSpace ((tateCohomologyFunctor n).obj
      (Rep.quotientToInvariants C U.toSubgroup)) :=
    wholeLayerTopology hlc U n
  haveI : CompactSpace ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C V.toSubgroup)) :=
    wholeLayerTopology_compactSpace hlc V n
  haveI : T2Space ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C V.toSubgroup)) :=
    wholeLayerTopology_t2Space hlc V n
  haveI : TotallyDisconnectedSpace ((tateCohomologyFunctor n).obj
      (Rep.quotientToInvariants C V.toSubgroup)) :=
    totallyDisconnectedSpace_layerTate hlc V n
  haveI : IsTopologicalAddGroup ((tateCohomologyFunctor n).obj
      (Rep.quotientToInvariants C V.toSubgroup)) :=
    wholeLayerTopology_isTopologicalAddGroup hlc V n
  haveI : CompactSpace ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)) :=
    wholeLayerTopology_compactSpace hlc U n
  haveI : T2Space ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants C U.toSubgroup)) :=
    wholeLayerTopology_t2Space hlc U n
  haveI : TotallyDisconnectedSpace ((tateCohomologyFunctor n).obj
      (Rep.quotientToInvariants C U.toSubgroup)) :=
    totallyDisconnectedSpace_layerTate hlc U n
  haveI : IsTopologicalAddGroup ((tateCohomologyFunctor n).obj
      (Rep.quotientToInvariants C U.toSubgroup)) :=
    wholeLayerTopology_isTopologicalAddGroup hlc U n
  ProfiniteGrp.ofHom
    { toMonoidHom :=
        (tateProfiniteTransition C hVU n hn).hom.toAddMonoidHom.toMultiplicative
      continuous_toFun := by
        exact tateProfiniteTransition_continuous C V U hVU hlc n hn }

omit [TotallyDisconnectedSpace G] in
theorem tateProfiniteGrpTransitionLC_apply (C : Rep k G) (hlc : IsLevelCompact C)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (n : ℤ) (hn : n ≤ 0)
    (x : layerTateProfiniteGrpLC C hlc V n hn) :
    (tateProfiniteGrpTransitionLC C hlc hVU n hn) x
      = Multiplicative.ofAdd
          ((tateProfiniteTransition C hVU n hn).hom (Multiplicative.toAdd x)) :=
  rfl

/-- **The level-compact profinite Tate diagram in `ProfiniteGrp`**
(`cf:universal-norms-lc`, blueprint.tex 7268–7302).

The inverse system `U ↦ layerTateProfiniteGrpLC C hlc U n hn` of profinite Tate
layers `Ĥⁿ(G/U, Cᵁ)` (`n ≤ 0`), with deflation transitions
`tateProfiniteGrpTransitionLC`, as a functor into `ProfiniteGrp`. This is the
general level-compact analogue of `tateProfiniteFiniteDiagram`
(`CFT/ProfiniteCohomology/Tate.lean`), built directly in `ProfiniteGrp` because
the layers need not be finite. The functor laws are the profinite-layer
transitivity of deflation `tateProfiniteTransition_self` /
`tateProfiniteTransition_comp`. -/
-- blueprint.tex cf:universal-norms-lc (deflation inverse system in ProfiniteGrp, n ≤ 0)
-- Transparent wrapper (functor literal of known objects and maps):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteDiagramLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) : OpenNormalSubgroup G ⥤ ProfiniteGrp.{u} where
  obj U := layerTateProfiniteGrpLC C hlc U n hn
  map {V U} f := tateProfiniteGrpTransitionLC C hlc
    (show (V : Subgroup G) ≤ (U : Subgroup G) from fun _ hx => (leOfHom f) hx) n hn
  map_id U := by
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    intro x
    have h := tateProfiniteTransition_self C (U := U) n hn
    rw [ProfiniteGrp.id_apply, tateProfiniteGrpTransitionLC_apply]
    rw [h]
    rfl
  map_comp {V U W} f g := by
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    intro x
    have h := tateProfiniteTransition_comp C
      (show (V : Subgroup G) ≤ (U : Subgroup G) from fun _ hx => (leOfHom f) hx)
      (show (U : Subgroup G) ≤ (W : Subgroup G) from fun _ hx => (leOfHom g) hx) n hn
    rw [ProfiniteGrp.comp_apply, tateProfiniteGrpTransitionLC_apply,
      tateProfiniteGrpTransitionLC_apply, tateProfiniteGrpTransitionLC_apply,
      toAdd_ofAdd, ← h]
    rfl

/-- **Profinite structure on `Ĥⁿ(G, C)` for level-compact `C` and `n ≤ 0**
(`cf:universal-norms-lc`, blueprint.tex 7268–7302).

The `ProfiniteGrp` obtained as the cofiltered `limit` of the profinite deflation
inverse system `tateProfiniteDiagramLC C hlc n hn` of the layers `Ĥⁿ(G/U, Cᵁ)`.
This is the general level-compact analogue of `tateProfiniteProfiniteGrp`
(`CFT/ProfiniteCohomology/Tate.lean`, the `Rep ℤ`/`Module.Finite` case): it
realises `Ĥⁿ(G, C)` (`= tateProfinite C n`, `n ≤ 0`) as a profinite group. -/
-- blueprint.tex cf:universal-norms-lc (`Ĥⁿ(G,C)` (n ≤ 0), level-compact `C`, as a ProfiniteGrp)
-- Transparent wrapper (`limit` of a known functor):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteProfiniteGrpLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) : ProfiniteGrp.{u} :=
  limit (tateProfiniteDiagramLC C hlc n hn)

/-- **The additive identification of the two limit carriers** (`cf:universal-norms-lc`).

The `ProfiniteGrp` limit of `tateProfiniteDiagramLC C hlc n hn` and the `ModuleCat k` limit of
`tateProfiniteDiagram C n hn` are limits of the *same* `Type`-valued diagram (the layers of the
former are `Multiplicative` of those of the latter, the transitions `AddMonoidHom.toMultiplicative`
of its transitions): `limitAddEquivOfForgetIsoModule` (`CFT/ProfiniteCohomology/Tate.lean`) applied
to the natural isomorphism given layerwise by `Multiplicative.toAdd` (naturality and the group-law
compatibility hold by `rfl`). Its projection compatibility is `tateProfiniteLimitAddEquivLC_π`. -/
-- blueprint.tex cf:universal-norms-lc (the two limit groups agree)
noncomputable def tateProfiniteLimitAddEquivLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) :
    Additive ↥(limit (tateProfiniteDiagramLC C hlc n hn)) ≃+
      ↥(limit (tateProfiniteDiagram C n hn)) :=
  limitAddEquivOfForgetIsoModule _ _
    (NatIso.ofComponents (fun U =>
      (Multiplicative.toAdd : Multiplicative ↥((tateProfiniteDiagram C n hn).obj U) ≃ _).toIso)
      (fun _ => rfl))
    fun _ _ _ => rfl

omit [TotallyDisconnectedSpace G] in
/-- `tateProfiniteLimitAddEquivLC` commutes with the limit projections. -/
theorem tateProfiniteLimitAddEquivLC_π (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) (x : Additive ↥(limit (tateProfiniteDiagramLC C hlc n hn)))
    (j : OpenNormalSubgroup G) :
    limit.π (tateProfiniteDiagram C n hn) j (tateProfiniteLimitAddEquivLC C hlc n hn x)
      = limit.π (tateProfiniteDiagramLC C hlc n hn) j x.toMul :=
  limitAddEquivOfForgetIsoModule_π _ _ _ _ j x.toMul

omit [TotallyDisconnectedSpace G] in
/-- **Faithfulness of the level-compact profinite structure** (`cf:universal-norms-lc`,
blueprint.tex 7268–7302): the underlying additive group of the profinite group
`tateProfiniteProfiniteGrpLC C hlc n hn` is (additively) `Ĥⁿ(G, C) = tateProfinite C n`.
Both are the cofiltered limit of the *same* layer diagram `Ĥⁿ(G/U, Cᵁ)` — one in
`ProfiniteGrp` (multiplicative), one in `ModuleCat k` (additive) — so the underlying
abelian groups agree; this is what makes `tateProfiniteProfiniteGrpLC` *the* profinite
topology on `Ĥⁿ(G, C)`.

The identification of the two limits is `tateProfiniteLimitAddEquivLC` (built once, with its
projection compatibility, and reused by `tateProfiniteTransportLC`). -/
-- blueprint.tex cf:universal-norms-lc (profinite group is `Ĥⁿ(G,C)`, level-compact `C`)
theorem tateProfiniteProfiniteGrpLC_addEquiv (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) :
    Nonempty (Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn) ≃+ ↥(tateProfinite C n)) := by
  rw [tateProfinite_of_nonpos C n hn]
  exact ⟨tateProfiniteLimitAddEquivLC C hlc n hn⟩

end ClassFieldTheory
