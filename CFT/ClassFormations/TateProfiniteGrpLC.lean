/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.LayerTateProfiniteGrp
import CFT.ClassFormations.TateTransitionContinuity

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

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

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

omit [TotallyDisconnectedSpace G] in
/-- **Faithfulness of the level-compact profinite structure** (`cf:universal-norms-lc`,
blueprint.tex 7268–7302): the underlying additive group of the profinite group
`tateProfiniteProfiniteGrpLC C hlc n hn` is (additively) `Ĥⁿ(G, C) = tateProfinite C n`.
Both are the cofiltered limit of the *same* layer diagram `Ĥⁿ(G/U, Cᵁ)` — one in
`ProfiniteGrp` (multiplicative), one in `ModuleCat k` (additive) — so the underlying
abelian groups agree; this is what makes `tateProfiniteProfiniteGrpLC` *the* profinite
topology on `Ĥⁿ(G, C)`.

Proof mirrors `tateProfinite_addEquiv_profiniteGrp` (`CFT/ProfiniteCohomology/Tate.lean`,
the `Rep ℤ`/`Module.Finite` case): the forgetful functors to `Type` create both limits,
so both underlying sets are the section subgroup of the shared diagram (the transition
maps being `AddMonoidHom.toMultiplicative` of the `ModuleCat` transitions, the section
predicates coincide definitionally), and the bijection transports the group law from
`Multiplicative` to `Additive` coordinatewise. -/
-- blueprint.tex cf:universal-norms-lc (profinite group is `Ĥⁿ(G,C)`, level-compact `C`)
-- Long proof (≈72 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: both limits are read through `Types.isLimitEquivSections`,
--   the two section types are matched coordinatewise (`sec`, `secBack`), and the bijection is
--   checked against both group laws.
-- * General lemma to extract, or a construction to fix?  The general statement exists:
--   `limitAddEquivOfForgetIso` (`ProfiniteCohomology/Tate.lean`), but only for
--   `ProfiniteGrp.{0}` and `ModuleCat.{0} ℤ`, while this diagram lives in `ModuleCat.{u} k`.
--   Generalising it there would reduce this proof to a natural iso and `hmul` (≈10 lines);
--   left as a follow-up (task notes), since `Tate.lean` is outside this task.
-- * Strategy suboptimal or circular?  Neither.
theorem tateProfiniteProfiniteGrpLC_addEquiv (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) :
    Nonempty (Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn) ≃+ ↥(tateProfinite C n)) := by
  classical
  rw [tateProfinite_of_nonpos C n hn]
  -- `forget ProfiniteGrp` preserves limits (it factors through `Profinite`).
  have hpres : ∀ (K : OpenNormalSubgroup G ⥤ ProfiniteGrp.{u}),
      PreservesLimit K (forget ProfiniteGrp) := by
    intro K
    have h1 : PreservesLimit K (forget₂ ProfiniteGrp Profinite ⋙ forget Profinite) :=
      inferInstance
    have e : forget₂ ProfiniteGrp Profinite ⋙ forget Profinite = forget ProfiniteGrp :=
      HasForget₂.forget_comp
    rwa [e] at h1
  set D := tateProfiniteDiagram C n hn with hDdef
  set F := tateProfiniteDiagramLC C hlc n hn with hFdef
  have := hpres F
  let tP := isLimitOfPreserves (forget ProfiniteGrp) (limit.isLimit F)
  let tM := isLimitOfPreserves (forget (ModuleCat k)) (limit.isLimit D)
  -- underlying-set ≃ sections, on each side
  let sP := Types.isLimitEquivSections tP
  let sM := Types.isLimitEquivSections tM
  -- a `D`-section built from a limit-`F` element (the section predicates coincide
  -- definitionally, since `F.map` is `AddMonoidHom.toMultiplicative` of `D.map`)
  let sec : ↥(limit F) → (D ⋙ forget (ModuleCat k)).sections := fun a =>
    ⟨fun j => (sP a).val j, fun {u v} f => (sP a).property f⟩
  let secBack : ↥(limit D) → (F ⋙ forget ProfiniteGrp).sections := fun z =>
    ⟨fun j => (sM z).val j, fun {u v} f => (sM z).property f⟩
  -- the underlying bijection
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
  -- projections read off the section coordinates on both sides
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
  -- `e` sends the multiplicative group law to the additive one
  have key : ∀ a b : ↥(limit F), e (a * b) = e a + e b := by
    intro a b
    apply Concrete.limit_ext D
    intro j
    rw [hchar (a * b) j, map_mul, map_add, hchar a j, hchar b j]
    rfl
  exact ⟨{ toFun := fun x => e (Additive.toMul x)
           invFun := fun z => Additive.ofMul (e.symm z)
           left_inv := fun x => by
             change Additive.ofMul (e.symm (e (Additive.toMul x))) = x
             rw [e.symm_apply_apply]; rfl
           right_inv := fun z => by
             change e (e.symm z) = z
             exact e.apply_symm_apply z
           map_add' := fun x y => key _ _ }⟩

end CFT.ClassFormations
