/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteTopologyLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateCoeffMapContinuity

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# The induced `ProfiniteGrp`-limit morphism of a continuous coefficient map (`n ≤ 0`)

Second step of `class-formations-6-5-5-5-3-4-2` (blueprint `cf:universal-norms-lc`,
blueprint.tex 7268–7302; "with continuous maps" clause `cf:tate-les-lc`).

For level-compact `A B : Rep k G` (`hlcA`, `hlcB`), a coefficient morphism
`f : A ⟶ B` whose induced layer maps are continuous
(`hf : IsContinuousFixedMap hlcA hlcB f`), and `n ≤ 0`, this module builds:

* `tateProfiniteDiagramNatTransLC` — the natural transformation of
  `ProfiniteGrp`-valued deflation diagrams
  `tateProfiniteDiagramLC A hlcA n hn ⟶ tateProfiniteDiagramLC B hlcB n hn`, whose
  `U`-component is the per-layer Tate coefficient map
  `(tateCohomologyFunctor n).map (fixedRepMap A B f U)` bundled as a `ProfiniteGrp`
  morphism using its continuity `wholeLayer_continuous_fixedRepMap`
  (`class-formations-6-5-5-5-3-4-2-1`), reinterpreted multiplicatively via
  `AddMonoidHom.toMultiplicative` (as with `tateProfiniteGrpTransitionLC`).
  Naturality is the naturality of `tateProfiniteDiagramNatTrans` transported.
* `tateProfiniteProfiniteGrpMapLC` — its cofiltered-limit morphism (`limMap`).
* `tateProfiniteProfiniteGrpMapLC_carrier` — the compatibility, under the carrier
  equivs `tateProfiniteEquivProfiniteGrpLC`, of the underlying function of this
  `ProfiniteGrp` morphism with the underlying function of `tateProfiniteMap A B f n`
  (`CFT/ProfiniteCohomology/TateFunctor.lean`).  This is what lets the (automatic)
  continuity of the `ProfiniteGrp` morphism descend to `tateProfiniteMap`
  (`class-formations-6-5-5-5-3-4-2-3`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A B : Rep k G}

/-- **The per-layer Tate coefficient map as a `ProfiniteGrp` morphism between the
level-compact Tate layers** (`cf:tate-les-lc`, blueprint.tex 7268–7302).

For a continuous coefficient morphism `f : A ⟶ B`, an open normal `U` and `n ≤ 0`,
the per-layer Tate map `(tateCohomologyFunctor n).map (fixedRepMap A B f U) :
Ĥⁿ(G/U, Aᵁ) ⟶ Ĥⁿ(G/U, Bᵁ)` (a `ModuleCat k` map, hence an additive group hom),
reinterpreted multiplicatively via `AddMonoidHom.toMultiplicative` and bundled with
its continuity (`wholeLayer_continuous_fixedRepMap`, `class-formations-6-5-5-5-3-4-2-1`)
as a morphism of profinite groups. -/
-- blueprint.tex cf:tate-les-lc (per-layer Tate coefficient map in ProfiniteGrp, n ≤ 0)
noncomputable def tateProfiniteGrpMapLC (hlcA : IsLevelCompact A) (hlcB : IsLevelCompact B)
    {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (U : OpenNormalSubgroup G) (n : ℤ) (hn : n ≤ 0) :
    layerTateProfiniteGrpLC A hlcA U n hn ⟶ layerTateProfiniteGrpLC B hlcB U n hn :=
  letI tA : TopologicalSpace
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology hlcA U n
  letI tB : TopologicalSpace
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants B U.toSubgroup)) :=
    wholeLayerTopology hlcB U n
  haveI : CompactSpace ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology_compactSpace hlcA U n
  haveI : T2Space ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology_t2Space hlcA U n
  haveI : TotallyDisconnectedSpace
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    totallyDisconnectedSpace_layerTate hlcA U n
  haveI : IsTopologicalAddGroup
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U.toSubgroup)) :=
    wholeLayerTopology_isTopologicalAddGroup hlcA U n
  haveI : CompactSpace ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants B U.toSubgroup)) :=
    wholeLayerTopology_compactSpace hlcB U n
  haveI : T2Space ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants B U.toSubgroup)) :=
    wholeLayerTopology_t2Space hlcB U n
  haveI : TotallyDisconnectedSpace
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants B U.toSubgroup)) :=
    totallyDisconnectedSpace_layerTate hlcB U n
  haveI : IsTopologicalAddGroup
      ((tateCohomologyFunctor n).obj (Rep.quotientToInvariants B U.toSubgroup)) :=
    wholeLayerTopology_isTopologicalAddGroup hlcB U n
  ProfiniteGrp.ofHom
    { toMonoidHom :=
        (((tateCohomologyFunctor n).map
          (fixedRepMap A B f U.toSubgroup)).hom).toAddMonoidHom.toMultiplicative
      continuous_toFun := by
        exact wholeLayer_continuous_fixedRepMap hlcA hlcB hf U n }

omit [TotallyDisconnectedSpace G] in
theorem tateProfiniteGrpMapLC_apply (hlcA : IsLevelCompact A) (hlcB : IsLevelCompact B)
    {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (U : OpenNormalSubgroup G) (n : ℤ) (hn : n ≤ 0)
    (x : layerTateProfiniteGrpLC A hlcA U n hn) :
    (tateProfiniteGrpMapLC hlcA hlcB hf U n hn) x
      = Multiplicative.ofAdd
          (((tateCohomologyFunctor n).map (fixedRepMap A B f U.toSubgroup)).hom
            (Multiplicative.toAdd x)) :=
  rfl

/-- **The natural transformation of level-compact `ProfiniteGrp` Tate diagrams
induced by a continuous coefficient morphism** (`cf:tate-les-lc`, blueprint.tex
7268–7302).

Its `U`-component is `tateProfiniteGrpMapLC` (the per-layer Tate coefficient map
bundled multiplicatively as a `ProfiniteGrp` morphism).  Naturality — commutation
with the deflation transitions `tateProfiniteGrpTransitionLC` — is the naturality
of `tateProfiniteDiagramNatTrans` (`profinite-cohom-4-1-2-1`) transported
multiplicatively. -/
-- blueprint.tex cf:tate-les-lc (natural transformation of ProfiniteGrp Tate diagrams, n ≤ 0)
noncomputable def tateProfiniteDiagramNatTransLC (hlcA : IsLevelCompact A)
    (hlcB : IsLevelCompact B) {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (n : ℤ) (hn : n ≤ 0) :
    tateProfiniteDiagramLC A hlcA n hn ⟶ tateProfiniteDiagramLC B hlcB n hn where
  app U := tateProfiniteGrpMapLC hlcA hlcB hf U n hn
  naturality {V U} φ := by
    have hVU2 : (V : Subgroup G) ≤ (U : Subgroup G) := fun _ hx => (leOfHom φ) hx
    have hmapA : (tateProfiniteDiagramLC A hlcA n hn).map φ
        = tateProfiniteGrpTransitionLC A hlcA hVU2 n hn := rfl
    have hmapB : (tateProfiniteDiagramLC B hlcB n hn).map φ
        = tateProfiniteGrpTransitionLC B hlcB hVU2 n hn := rfl
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    intro x
    have hVU : (V : Subgroup G) ≤ (U : Subgroup G) := hVU2
    -- Additive naturality of `tateProfiniteDiagramNatTrans` at `φ`, pointwise.
    have hmapDA : (tateProfiniteDiagram A n hn).map φ = tateProfiniteTransition A hVU n hn := rfl
    have hmapDB : (tateProfiniteDiagram B n hn).map φ = tateProfiniteTransition B hVU n hn := rfl
    have hnat := (tateProfiniteDiagramNatTrans A B f n hn).naturality φ
    rw [hmapDA, hmapDB, tateProfiniteDiagramNatTrans_app, tateProfiniteDiagramNatTrans_app] at hnat
    have hkey : ((tateCohomologyFunctor n).map (fixedRepMap A B f U.toSubgroup)).hom
          ((tateProfiniteTransition A hVU n hn).hom (Multiplicative.toAdd x))
        = (tateProfiniteTransition B hVU n hn).hom
            (((tateCohomologyFunctor n).map (fixedRepMap A B f V.toSubgroup)).hom
              (Multiplicative.toAdd x)) := by
      exact congrArg (fun m => ModuleCat.Hom.hom m (Multiplicative.toAdd x)) hnat
    change (tateProfiniteGrpMapLC hlcA hlcB hf U n hn)
          ((tateProfiniteGrpTransitionLC A hlcA hVU2 n hn) x)
        = (tateProfiniteGrpTransitionLC B hlcB hVU2 n hn)
            ((tateProfiniteGrpMapLC hlcA hlcB hf V n hn) x)
    -- BUMP: the old `rw […_apply, …_apply, …]` chain no longer threads through the
    -- `Multiplicative ↑(…)` carrier of `tateProfiniteProfiniteGrpLC` (A.1: the rewrite motive is
    -- ill-typed at implicit transparency); assemble the same equalities as an explicit `Eq.trans`
    -- chain instead (`toAdd_ofAdd` steps are `rfl`).
    have h1 := tateProfiniteGrpTransitionLC_apply A hlcA hVU2 n hn x
    have h2 := tateProfiniteGrpMapLC_apply hlcA hlcB hf V n hn x
    refine (congrArg (fun y => (tateProfiniteGrpMapLC hlcA hlcB hf U n hn) y) h1).trans ?_
    refine (tateProfiniteGrpMapLC_apply hlcA hlcB hf U n hn _).trans ?_
    refine Eq.trans ?_ (tateProfiniteGrpTransitionLC_apply B hlcB hVU2 n hn _).symm
    refine Eq.trans ?_ (congrArg (fun y => Multiplicative.ofAdd
      ((tateProfiniteTransition B hVU2 n hn).hom (Multiplicative.toAdd y))) h2.symm)
    exact congrArg Multiplicative.ofAdd hkey

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateProfiniteDiagramNatTransLC_app (hlcA : IsLevelCompact A)
    (hlcB : IsLevelCompact B) {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (n : ℤ) (hn : n ≤ 0) (U : OpenNormalSubgroup G) :
    (tateProfiniteDiagramNatTransLC hlcA hlcB hf n hn).app U
      = tateProfiniteGrpMapLC hlcA hlcB hf U n hn :=
  rfl

/-- **The induced `ProfiniteGrp`-limit morphism of a continuous coefficient map**
(`cf:tate-les-lc`, blueprint.tex 7268–7302).

The cofiltered-limit morphism `limMap` of `tateProfiniteDiagramNatTransLC`, a
morphism of profinite groups
`tateProfiniteProfiniteGrpLC A hlcA n hn ⟶ tateProfiniteProfiniteGrpLC B hlcB n hn`.
Being a `ProfiniteGrp` morphism it is automatically continuous; the carrier
compatibility below transports that continuity to `tateProfiniteMap`. -/
-- blueprint.tex cf:tate-les-lc (induced ProfiniteGrp-limit morphism, n ≤ 0)
@[implicit_reducible]
noncomputable def tateProfiniteProfiniteGrpMapLC (hlcA : IsLevelCompact A)
    (hlcB : IsLevelCompact B) {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (n : ℤ) (hn : n ≤ 0) :
    tateProfiniteProfiniteGrpLC A hlcA n hn ⟶ tateProfiniteProfiniteGrpLC B hlcB n hn :=
  limMap (tateProfiniteDiagramNatTransLC hlcA hlcB hf n hn)

omit [TotallyDisconnectedSpace G] in
/-- **Carrier compatibility of the induced `ProfiniteGrp` morphism with
`tateProfiniteMap`** (`cf:tate-les-lc`, blueprint.tex 7268–7302).

Under the transport carrier equivs `tateProfiniteAddEquivLC`
(`CFT/ClassFormations/TateProfiniteTopologyLC.lean`), the underlying function of
`tateProfiniteProfiniteGrpMapLC hlcA hlcB hf n hn` corresponds to the underlying
function of `tateProfiniteMap A B f n` (`CFT/ProfiniteCohomology/TateFunctor.lean`):
transporting `v : Ĥⁿ(G,A)` into the profinite limit, applying the `ProfiniteGrp`
morphism, and transporting back recovers `tateProfiniteMap A B f n v`.

Proved layerwise: both sides project, via the projection-compatible transport
`tateProfiniteπ_eq_limitπ_LC` and `limMap_π`, to the same per-layer Tate coefficient
map applied to the `U`-projection of `v` (using `tateProfiniteMap_comp_π`). -/
-- blueprint.tex cf:tate-les-lc (ProfiniteGrp morphism carrier = tateProfiniteMap, n ≤ 0)
-- Proof length (~50 lines): necessary — the comparison runs through two transport equivs
-- and `Concrete.limit_ext`, which needs `forget ProfiniteGrp` to preserve the limit (not
-- found by instance search at this Mathlib, hence `hpres`; tried `inferInstance`, fails).
-- The per-layer steps use the API lemmas `tateProfiniteDiagramNatTransLC_app` /
-- `tateProfiniteGrpMapLC_apply`.  No construction to fix; not circular.
theorem tateProfiniteProfiniteGrpMapLC_carrier (hlcA : IsLevelCompact A)
    (hlcB : IsLevelCompact B) {f : A ⟶ B} (hf : IsContinuousFixedMap hlcA hlcB f)
    (n : ℤ) (hn : n ≤ 0) (v : ↥(tateProfinite A n)) :
    (tateProfiniteAddEquivLC B hlcB n hn)
        (Additive.ofMul ((tateProfiniteProfiniteGrpMapLC hlcA hlcB hf n hn)
          (Additive.toMul ((tateProfiniteAddEquivLC A hlcA n hn).symm v))))
      = tateProfiniteMap A B f n v := by
  -- Reduce to equality in `Additive ↥(profinite B)` via the injective equiv.
  apply (tateProfiniteAddEquivLC B hlcB n hn).symm.injective
  rw [AddEquiv.symm_apply_apply]
  -- `Additive.toMul` is injective; compare in the multiplicative limit `F_B`.
  apply Additive.toMul.injective
  change (tateProfiniteProfiniteGrpMapLC hlcA hlcB hf n hn)
        (Additive.toMul ((tateProfiniteAddEquivLC A hlcA n hn).symm v))
      = Additive.toMul
          ((tateProfiniteAddEquivLC B hlcB n hn).symm (tateProfiniteMap A B f n v))
  have hpres : ∀ (K : OpenNormalSubgroup G ⥤ ProfiniteGrp.{u}),
      PreservesLimit K (forget ProfiniteGrp) := by
    intro K
    have h1 : PreservesLimit K (forget₂ ProfiniteGrp Profinite ⋙ forget Profinite) :=
      inferInstance
    have e : forget₂ ProfiniteGrp Profinite ⋙ forget Profinite = forget ProfiniteGrp :=
      HasForget₂.forget_comp
    rwa [e] at h1
  have := hpres (tateProfiniteDiagramLC B hlcB n hn)
  -- Compare the two elements of `↥(limit F_B)` layerwise.
  apply Concrete.limit_ext (tateProfiniteDiagramLC B hlcB n hn)
  intro U
  -- RHS layer: `tateProfiniteProfiniteGrpMapLC = limMap ntLC`; use `limMap_π`.
  have hlimMap := limMap_π (tateProfiniteDiagramNatTransLC hlcA hlcB hf n hn) U
  have hRHS : limit.π (tateProfiniteDiagramLC B hlcB n hn) U
        ((tateProfiniteProfiniteGrpMapLC hlcA hlcB hf n hn)
          (Additive.toMul ((tateProfiniteAddEquivLC A hlcA n hn).symm v)))
      = (tateProfiniteDiagramNatTransLC hlcA hlcB hf n hn).app U
          (limit.π (tateProfiniteDiagramLC A hlcA n hn) U
            (Additive.toMul ((tateProfiniteAddEquivLC A hlcA n hn).symm v))) := by
    change limit.π (tateProfiniteDiagramLC B hlcB n hn) U
          ((limMap (tateProfiniteDiagramNatTransLC hlcA hlcB hf n hn))
            (Additive.toMul ((tateProfiniteAddEquivLC A hlcA n hn).symm v)))
        = _
    have := congrArg (fun m => m
        (Additive.toMul ((tateProfiniteAddEquivLC A hlcA n hn).symm v))) hlimMap
    simpa only [ProfiniteGrp.comp_apply] using this
  -- Layer projections on both sides, and the per-layer `tateProfiniteMap` compatibility.
  have hA := tateProfiniteπ_eq_limitπ_LC A hlcA n hn U v
  have hB := tateProfiniteπ_eq_limitπ_LC B hlcB n hn U (tateProfiniteMap A B f n v)
  have hcomp' : tateProfiniteπ B n hn U (tateProfiniteMap A B f n v)
      = ((tateCohomologyFunctor n).map (fixedRepMap A B f U.toSubgroup)).hom
          (tateProfiniteπ A n hn U v) := by
    have := congrArg (fun m => m v) (tateProfiniteMap_comp_π A B f n hn U)
    simpa only [ModuleCat.comp_apply] using this
  rw [hRHS, tateProfiniteDiagramNatTransLC_app, tateProfiniteGrpMapLC_apply]
  have hAt : Multiplicative.toAdd
        (limit.π (tateProfiniteDiagramLC A hlcA n hn) U
          (Additive.toMul ((tateProfiniteAddEquivLC A hlcA n hn).symm v)))
      = tateProfiniteπ A n hn U v := hA.symm
  exact (congrArg (fun t => Multiplicative.ofAdd
      (((tateCohomologyFunctor n).map (fixedRepMap A B f U.toSubgroup)).hom t)) hAt).trans
    ((congrArg Multiplicative.ofAdd hcomp'.symm).trans hB)

end ClassFieldTheory
