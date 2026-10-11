/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteGrpLC

public import Mathlib.Topology.Homeomorph.TransferInstance
public import Mathlib.Topology.Algebra.Module.TransferInstance

/-!
# The transported profinite topology on `Ĥⁿ(G, C)` for level-compact `C` (`n ≤ 0`)

For a level-compact coefficient representation `C : Rep k G` (`IsLevelCompact C`)
and a degree `n ≤ 0`, `class-formations-6-5-5-5-3-2`
(`CFT/ClassFormations/TateProfiniteGrpLC.lean`) builds the profinite group
`tateProfiniteProfiniteGrpLC C hlc n hn : ProfiniteGrp` (the cofiltered limit of
the level-compact Tate diagram), and `class-formations-6-5-5-5-3-3` proves the
faithfulness equivalence

  `Nonempty (Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn) ≃+ ↥(tateProfinite C n))`

(`tateProfiniteProfiniteGrpLC_addEquiv`), identifying the underlying additive
group of that profinite group with the Tate cohomology group `Ĥⁿ(G, C)`.

This module *transports* the profinite topology across that additive equivalence
onto the underlying additive group of `tateProfinite C n`:

  `tateProfiniteTopologyLC C hlc n hn : TopologicalSpace ↥(tateProfinite C n)`,

exposes the transport as a `Homeomorph`
`tateProfiniteHomeomorphProfiniteGrpLC` (and a bundled `ContinuousAddEquiv`
`tateProfiniteContinuousAddEquivLC`), and records, for this topology, the four
profinite-group facts

  `CompactSpace`, `T2Space`, `TotallyDisconnectedSpace`, `IsTopologicalAddGroup`

on `↥(tateProfinite C n)`.

Because the additive equivalence of `-3-3` is only available up to `Nonempty`,
the transported topology depends on a `Classical.choice` of that equivalence
(`tateProfiniteAddEquivLC`); we therefore expose everything as `def`s/`theorem`s
that later continuity tasks reference explicitly, rather than as global
`instance`s that would fire everywhere.  This is the first step
(`class-formations-6-5-5-5-3-4-1`) of `class-formations-6-5-5-5-3-4`
(blueprint `cf:universal-norms-lc`, blueprint.tex 7268–7302).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

-- blueprint.tex cf:universal-norms-lc (projection-compatible transport datum)
/-- **Projection-compatible transport datum** for level-compact `C`, `n ≤ 0`
(`cf:universal-norms-lc`, blueprint.tex 7268–7302).

Unlike the bare `Nonempty` faithfulness equivalence of `-3-3`
(`tateProfiniteProfiniteGrpLC_addEquiv`), this bundles a *concrete* additive
equivalence `Additive ↥(Ĥⁿ_prof) ≃+ Ĥⁿ(G,C)` together with the record that it
commutes with the cofiltered-limit projections: composing with the `ModuleCat`
limit projection `tateProfiniteπ C n hn U` recovers the underlying function of
the `ProfiniteGrp` limit projection `limit.π (tateProfiniteDiagramLC …) U`.  This
is exactly the datum discarded when `-3-3`'s equivalence is `Classical.choice`-
selected, and it is what the continuity lemmas below (and `-4-2`/`-4-3`) consume. -/
structure TateProfiniteTransportLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) where
  /-- The transport additive equivalence `Additive ↥(Ĥⁿ_prof) ≃+ Ĥⁿ(G,C)`. -/
  addEquiv : Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn) ≃+ ↥(tateProfinite C n)
  /-- Projection compatibility: `addEquiv` intertwines the `ModuleCat` layer
  projection `tateProfiniteπ` with the `ProfiniteGrp` limit projection. -/
  π_apply : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrpLC C hlc n hn)),
    (tateProfiniteπ C n hn U) (addEquiv (Additive.ofMul a))
      = limit.π (tateProfiniteDiagramLC C hlc n hn) U a

/-- **Construction of the projection-compatible transport** (`cf:universal-norms-lc`).

Composes the limit identification `tateProfiniteLimitAddEquivLC` (`TateProfiniteGrpLC`, the
additive equivalence behind `tateProfiniteProfiniteGrpLC_addEquiv`, whose projection
compatibility `tateProfiniteLimitAddEquivLC_π` the `Nonempty` statement discards) with the
`eqToIso` identification `Ĥⁿ(G,C) = limit D`.  This makes `Ĥⁿ(G,C)` carry the profinite topology
via a transport that is compatible with the limit structure. -/
noncomputable def tateProfiniteTransportLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) : TateProfiniteTransportLC C hlc n hn :=
  let eqE : ↥(tateProfinite C n) ≃+ ↥(limit (tateProfiniteDiagram C n hn)) :=
    (eqToIso (tateProfinite_of_nonpos C n hn)).toLinearEquiv.toAddEquiv
  { addEquiv := (tateProfiniteLimitAddEquivLC C hlc n hn).trans eqE.symm
    π_apply := fun U a => by
      -- `tateProfiniteπ = eqToHom … ≫ limit.π D U`; BUMP: `rw [tateProfiniteπ, comp_apply]` no
      -- longer fires (A.1), so `change` to the definitional normal form instead.
      change limit.π (tateProfiniteDiagram C n hn) U ((eqToHom (tateProfinite_of_nonpos C n hn))
          (eqE.symm (tateProfiniteLimitAddEquivLC C hlc n hn (Additive.ofMul a))))
        = limit.π (tateProfiniteDiagramLC C hlc n hn) U a
      have hcancel : (eqToHom (tateProfinite_of_nonpos C n hn))
          (eqE.symm (tateProfiniteLimitAddEquivLC C hlc n hn (Additive.ofMul a)))
          = tateProfiniteLimitAddEquivLC C hlc n hn (Additive.ofMul a) :=
        eqE.apply_symm_apply _
      rw [hcancel, tateProfiniteLimitAddEquivLC_π]
      rfl }

-- blueprint.tex cf:universal-norms-lc (chosen `Additive Ĥⁿ_prof ≃+ Ĥⁿ(G,C)`)
-- Transparent wrapper (field projection `(tateProfiniteTransportLC …).addEquiv`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteAddEquivLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) :
    Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn) ≃+ ↥(tateProfinite C n) :=
  (tateProfiniteTransportLC C hlc n hn).addEquiv

/-- The underlying `Equiv` from `Ĥⁿ(G, C)` to the (additive) underlying set of the
profinite group `tateProfiniteProfiniteGrpLC C hlc n hn`, used to transport the
profinite topology. -/
-- blueprint.tex cf:universal-norms-lc (transport carrier equiv)
-- Transparent wrapper (`.symm.toEquiv` of a known equivalence):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteEquivProfiniteGrpLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) :
    ↥(tateProfinite C n) ≃ Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn) :=
  (tateProfiniteAddEquivLC C hlc n hn).symm.toEquiv

/-- **The transported profinite topology on `Ĥⁿ(G, C)`** for level-compact `C`,
`n ≤ 0` (`cf:universal-norms-lc`, blueprint.tex 7268–7302).

It is the topology induced from the profinite topology of
`tateProfiniteProfiniteGrpLC C hlc n hn` along the chosen faithfulness
equivalence `tateProfiniteEquivProfiniteGrpLC`.  Exposed as a `def` (not a
global `instance`), so continuity of maps into/out of `tateProfinite C n`
reduces to continuity of the corresponding maps on the `ProfiniteGrp` limit via
`tateProfiniteHomeomorphProfiniteGrpLC` below. -/
-- blueprint.tex cf:universal-norms-lc (profinite topology on `Ĥⁿ(G,C)`, level-compact `C`)
@[reducible] noncomputable def tateProfiniteTopologyLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) : TopologicalSpace ↥(tateProfinite C n) :=
  (tateProfiniteEquivProfiniteGrpLC C hlc n hn).topologicalSpace

/-- **The transport homeomorphism**: with the topology `tateProfiniteTopologyLC`,
`Ĥⁿ(G, C)` is homeomorphic to the underlying (additive) space of the profinite
group `tateProfiniteProfiniteGrpLC C hlc n hn` (`cf:universal-norms-lc`). -/
-- blueprint.tex cf:universal-norms-lc (transport homeomorphism)
-- Transparent wrapper (`Equiv.homeomorph` of a known equivalence):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def tateProfiniteHomeomorphProfiniteGrpLC (C : Rep k G)
    (hlc : IsLevelCompact C) (n : ℤ) (hn : n ≤ 0) :
    @Homeomorph ↥(tateProfinite C n) (Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn))
      (tateProfiniteTopologyLC C hlc n hn) _ :=
  (tateProfiniteEquivProfiniteGrpLC C hlc n hn).homeomorph

omit [TotallyDisconnectedSpace G] in
/-- The transport homeomorphism acts as the inverse of the transport equivalence
`tateProfiniteAddEquivLC` (junction lemma: Mathlib's `Equiv.homeomorph` carries no
`@[simps]` lemma, so consumers rewrite with this instead of unfolding it). -/
theorem tateProfiniteHomeomorphProfiniteGrpLC_apply (C : Rep k G)
    (hlc : IsLevelCompact C) (n : ℤ) (hn : n ≤ 0) (x : ↥(tateProfinite C n)) :
    tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn x
      = (tateProfiniteAddEquivLC C hlc n hn).symm x :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The inverse of the transport homeomorphism acts as the transport equivalence
`tateProfiniteAddEquivLC` (junction lemma, twin of
`tateProfiniteHomeomorphProfiniteGrpLC_apply`). -/
theorem tateProfiniteHomeomorphProfiniteGrpLC_symm_apply (C : Rep k G)
    (hlc : IsLevelCompact C) (n : ℤ) (hn : n ≤ 0)
    (x : Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn)) :
    letI := tateProfiniteTopologyLC C hlc n hn
    (tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn).symm x
      = tateProfiniteAddEquivLC C hlc n hn x :=
  rfl

/-- **The transport as a `ContinuousAddEquiv`**: with the topology
`tateProfiniteTopologyLC`, `Ĥⁿ(G, C)` is a topological-group-isomorphic to the
additive profinite group `Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn)`
(`cf:universal-norms-lc`).  This is the bridge that reduces continuity of maps
into/out of `tateProfinite C n` to continuity of the corresponding maps on the
`ProfiniteGrp` limit. -/
-- blueprint.tex cf:universal-norms-lc (transport as continuous additive equivalence)
noncomputable def tateProfiniteContinuousAddEquivLC (C : Rep k G)
    (hlc : IsLevelCompact C) (n : ℤ) (hn : n ≤ 0) :
    letI := tateProfiniteTopologyLC C hlc n hn
    ContinuousAddEquiv ↥(tateProfinite C n)
      (Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn)) :=
  letI := tateProfiniteTopologyLC C hlc n hn
  ContinuousAddEquiv.mk' (tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn)
    (map_add (tateProfiniteAddEquivLC C hlc n hn).symm)

omit [TotallyDisconnectedSpace G] in
/-- With the transported topology, `Ĥⁿ(G, C)` (level-compact `C`, `n ≤ 0`) is
**compact** (`cf:universal-norms-lc`, blueprint.tex 7268–7302). -/
-- blueprint.tex cf:universal-norms-lc (`Ĥⁿ(G,C)` compact, level-compact `C`)
theorem compactSpace_tateProfiniteLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) :
    @CompactSpace ↥(tateProfinite C n) (tateProfiniteTopologyLC C hlc n hn) :=
  letI := tateProfiniteTopologyLC C hlc n hn
  (tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn).symm.compactSpace

omit [TotallyDisconnectedSpace G] in
/-- With the transported topology, `Ĥⁿ(G, C)` (level-compact `C`, `n ≤ 0`) is
**Hausdorff** (`cf:universal-norms-lc`, blueprint.tex 7268–7302). -/
-- blueprint.tex cf:universal-norms-lc (`Ĥⁿ(G,C)` Hausdorff, level-compact `C`)
theorem t2Space_tateProfiniteLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) :
    @T2Space ↥(tateProfinite C n) (tateProfiniteTopologyLC C hlc n hn) :=
  letI := tateProfiniteTopologyLC C hlc n hn
  (tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn).symm.t2Space

omit [TotallyDisconnectedSpace G] in
/-- With the transported topology, `Ĥⁿ(G, C)` (level-compact `C`, `n ≤ 0`) is
**totally disconnected** (`cf:universal-norms-lc`, blueprint.tex 7268–7302). -/
-- blueprint.tex cf:universal-norms-lc (`Ĥⁿ(G,C)` totally disconnected, level-compact `C`)
theorem totallyDisconnectedSpace_tateProfiniteLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) :
    @TotallyDisconnectedSpace ↥(tateProfinite C n) (tateProfiniteTopologyLC C hlc n hn) :=
  letI := tateProfiniteTopologyLC C hlc n hn
  (tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn).symm.totallyDisconnectedSpace

omit [TotallyDisconnectedSpace G] in
/-- With the transported topology, `Ĥⁿ(G, C)` (level-compact `C`, `n ≤ 0`) is a
**topological additive group** (`cf:universal-norms-lc`, blueprint.tex 7268–7302). -/
-- blueprint.tex cf:universal-norms-lc (`Ĥⁿ(G,C)` topological additive group, level-compact `C`)
theorem isTopologicalAddGroup_tateProfiniteLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) :
    @IsTopologicalAddGroup ↥(tateProfinite C n) (tateProfiniteTopologyLC C hlc n hn) _ :=
  letI := tateProfiniteTopologyLC C hlc n hn
  (tateProfiniteContinuousAddEquivLC C hlc n hn).isTopologicalAddGroup

omit [TotallyDisconnectedSpace G] in
/-- **Layerwise formula for the transported layer projection** (`cf:universal-norms-lc`).

For `v : Ĥⁿ(G,C)`, the layer projection `tateProfiniteπ C n hn U v` is the
`U`-component of the `ProfiniteGrp` limit thread obtained by transporting `v`
across `tateProfiniteAddEquivLC`.  This is the pointwise consequence of the
projection-compatibility datum `π_apply`, and is the bridge used by
`tateProfiniteπ_continuous_LC`. -/
-- blueprint.tex cf:universal-norms-lc (transported layer projection = limit projection)
theorem tateProfiniteπ_eq_limitπ_LC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) (U : OpenNormalSubgroup G) (v : ↥(tateProfinite C n)) :
    (tateProfiniteπ C n hn U) v
      = limit.π (tateProfiniteDiagramLC C hlc n hn) U
          (Additive.toMul ((tateProfiniteAddEquivLC C hlc n hn).symm v)) := by
  have h := (tateProfiniteTransportLC C hlc n hn).π_apply U
    (Additive.toMul ((tateProfiniteAddEquivLC C hlc n hn).symm v))
  -- `addEquiv (ofMul (toMul (addEquiv.symm v))) = v`
  have harg : ((tateProfiniteTransportLC C hlc n hn).addEquiv)
      (Additive.ofMul (Additive.toMul ((tateProfiniteAddEquivLC C hlc n hn).symm v))) = v := by
    change (tateProfiniteAddEquivLC C hlc n hn) ((tateProfiniteAddEquivLC C hlc n hn).symm v) = v
    exact (tateProfiniteAddEquivLC C hlc n hn).apply_symm_apply v
  rw [harg] at h
  exact h

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of each layer projection for the transported topology**
(`cf:universal-norms-lc`, blueprint.tex 7268–7302).

For the transported profinite topology `tateProfiniteTopologyLC` on `Ĥⁿ(G,C)`
(level-compact `C`, `n ≤ 0`), each layer projection
`tateProfiniteπ C n hn U : Ĥⁿ(G,C) → Ĥⁿ(G/U, Cᵁ)` is continuous (target: the
layer topology `wholeLayerTopology hlc U n`).  Via the projection-compatible
transport (`tateProfiniteπ_eq_limitπ_LC`) it factors through the continuous
`ProfiniteGrp` limit projection `limit.π (tateProfiniteDiagramLC …) U`. -/
-- blueprint.tex cf:universal-norms-lc (layer projections continuous, level-compact `C`)
theorem tateProfiniteπ_continuous_LC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) (U : OpenNormalSubgroup G) :
    @Continuous _ _ (tateProfiniteTopologyLC C hlc n hn) (wholeLayerTopology hlc U n)
      (tateProfiniteπ C n hn U) := by
  let := tateProfiniteTopologyLC C hlc n hn
  -- rewrite the projection as `limit.π ∘ toMul ∘ homeomorph`
  have hfun : ⇑(tateProfiniteπ C n hn U)
      = (fun w : Additive ↥(tateProfiniteProfiniteGrpLC C hlc n hn) =>
          limit.π (tateProfiniteDiagramLC C hlc n hn) U (Additive.toMul w))
        ∘ (tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn) := by
    funext v
    simp only [Function.comp_apply]
    exact tateProfiniteπ_eq_limitπ_LC C hlc n hn U v
  rw [hfun]
  -- continuity of the `ProfiniteGrp` limit projection (a `ProfiniteGrp` morphism)
  have hcont : Continuous
      (⇑(limit.π (tateProfiniteDiagramLC C hlc n hn) U)) :=
    (ProfiniteGrp.Hom.hom (limit.π (tateProfiniteDiagramLC C hlc n hn) U)).continuous
  exact hcont.comp (tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn).continuous

omit [TotallyDisconnectedSpace G] in
/-- **Universal property of the transported topology: continuity into `Ĥⁿ(G,C)`
reduces to layerwise continuity** (`cf:universal-norms-lc`, blueprint.tex
7268–7302).

For a map `f : X → Ĥⁿ(G,C)`, if for every open normal `U` the composite layer
projection `tateProfiniteπ C n hn U ∘ f` is continuous (target: the layer topology
`wholeLayerTopology hlc U n`), then `f` is continuous for the transported
profinite topology `tateProfiniteTopologyLC`.  This is the cofiltered-limit /
initial-topology universal property transported across the homeomorphism
`tateProfiniteHomeomorphProfiniteGrpLC` and the `ProfiniteGrp` limit. -/
-- blueprint.tex cf:universal-norms-lc (continuity into `Ĥⁿ(G,C)` ⇐ layerwise continuity)
-- Length (~45 lines): necessary. The steps are the generic "continuity into a `ProfiniteGrp`
-- limit is coordinatewise" argument (via `ProfiniteGrp.limitCone`) plus the transport across
-- `tateProfiniteHomeomorphProfiniteGrpLC`; the generic half is a Mathlib-shaped lemma
-- (`ProfiniteGrp`'s analogue of `continuous_pi_iff` for limits) with no second consumer here,
-- so it stays inline. Strategy direct, not circular.
theorem continuous_into_tateProfiniteLC (C : Rep k G) (hlc : IsLevelCompact C)
    (n : ℤ) (hn : n ≤ 0) {X : Type*} [TopologicalSpace X]
    (f : X → ↥(tateProfinite C n))
    (hf : ∀ U : OpenNormalSubgroup G,
      @Continuous _ _ _ (wholeLayerTopology hlc U n)
        (fun x => (tateProfiniteπ C n hn U) (f x))) :
    @Continuous _ _ _ (tateProfiniteTopologyLC C hlc n hn) f := by
  classical
  let := tateProfiniteTopologyLC C hlc n hn
  set F := tateProfiniteDiagramLC C hlc n hn with hF
  -- Reduce across the transport homeomorphism `Ĥⁿ(G,C) ≃ₜ Additive ↥(limit F)`.
  refine (tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn).comp_continuous_iff.mp ?_
  -- The composite lands in `Additive ↥(limit F)`; reduce to its multiplicative carrier.
  -- `tateProfiniteProfiniteGrpLC` is by definition `limit F`; land `g` in `limit F`.
  set g : X → ↥(limit F) :=
    fun x => Additive.toMul ((tateProfiniteHomeomorphProfiniteGrpLC C hlc n hn) (f x)) with hg
  change Continuous (fun x => Additive.ofMul (g x))
  refine continuous_ofMul.comp ?_
  -- Now the goal is `Continuous g` into the `ProfiniteGrp` categorical limit `limit F`.
  -- Identify `limit F` with the explicit limit cone (a subgroup of the product).
  let t : Limits.LimitCone F := ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  let iso := limit.isoLimitCone t
  -- Continuity of `g` follows from continuity of `iso.hom ∘ g` since `iso.inv` is continuous.
  have hback : Continuous (⇑(ProfiniteGrp.Hom.hom iso.inv)) :=
    (ProfiniteGrp.Hom.hom iso.inv).continuous
  suffices hcomp : Continuous (fun x => iso.hom (g x)) by
    refine (hback.comp hcomp).congr ?_
    intro x
    have hx := ProfiniteGrp.comp_apply iso.hom iso.inv (g x)
    rw [iso.hom_inv_id, ProfiniteGrp.id_apply] at hx
    exact hx.symm
  -- Continuity into the explicit cone point (subtype of `Π j, F.obj j`): per-coordinate.
  -- The `U`-coordinate of `iso.hom (g x)` is `limit.π F U (g x) = tateProfiniteπ U (f x)`.
  have hcoord : ∀ U : OpenNormalSubgroup G,
      (fun x => (iso.hom (g x)).val U) = (fun x => (tateProfiniteπ C n hn U) (f x)) := by
    intro U
    funext x
    have hπ := congrFun (congrArg (fun m : (limit F ⟶ F.obj U) => ⇑(ProfiniteGrp.Hom.hom m))
      (limit.isoLimitCone_hom_π t U)) (g x)
    -- `hπ : (t.cone.π.app U) (iso.hom (g x)) = limit.π F U (g x)`
    simp only [ProfiniteGrp.comp_apply] at hπ
    -- The `U`-coordinate is the explicit cone projection, `= limit.π F U (g x)`.
    have e1 : (iso.hom (g x)).val U = (ProfiniteGrp.Hom.hom (limit.π F U)) (g x) := by
      rw [← hπ]; rfl
    rw [e1]
    exact (tateProfiniteπ_eq_limitπ_LC C hlc n hn U (f x)).symm
  -- Continuity of the `Π`-valued underlying coordinates, then reflect through `Subtype.val`.
  have hval : Continuous (fun x => (iso.hom (g x)).val) := by
    refine continuous_pi_iff.mpr (fun U => ?_)
    rw [hcoord U]
    exact hf U
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr hval

end ClassFieldTheory
