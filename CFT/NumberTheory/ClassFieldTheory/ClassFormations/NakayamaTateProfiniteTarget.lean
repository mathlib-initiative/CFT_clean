/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerProfiniteFinite

public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteGrpTransport

public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Topology packaging for `cf:nakayama-tate-profinite`

Final packaging so that the profinite Nakayama–Tate duality
`cf:nakayama-tate-profinite` — for a profinite group `G`, a discrete `G`-module
`A` finitely generated and `ℤ`-free, and coefficients `C` with a
`FormationModule` structure —
```
  Ĥⁱ(G, Hom(A,C)) ≅ Ĥ^{2-i}(G, A)^∨
```
can be *stated* as a genuine topological isomorphism (a `ContinuousAddEquiv`)
onto the Pontryagin dual of `Ĥ^{2-i}(G, A)`.

## What is assembled here

Both cohomology groups carry the blueprint-convention topology of
`profinite-cohom:topology`(i): the cofiltered-limit *profinite* topology in
degrees `≤ 0`, and the *discrete* topology in degrees `≥ 1`.

* **Internal-hom side `Ĥⁱ(G, Hom(A,C))`.** The coefficient module
  `Hom(A,C) = (Rep.ihom A).obj C` is *not* finitely generated over `ℤ`, so
  `[Module.Finite ℤ (Hom A C)]` fails and the `Module.Finite` profinite structure
  of `Tate.lean` does not apply.  Instead the finite-layer finiteness comes from
  `tateProfiniteLayersFinite_homRep` (`HomLayerProfiniteFinite.lean`, finite
  Nakayama–Tate duality); we feed it to the abstract profinite-structure
  assembly `tateProfiniteProfiniteGrpOfFinite`
  (`TopologyFiniteLayers.lean`) and transport the resulting profinite topology
  onto `Ĥⁱ(G, Hom(A,C))` (`i ≤ 0`) via `tateProfiniteTopologyOfGrp`
  (`TateProfiniteGrpTransport.lean`).  For `i ≥ 1` the topology is discrete
  (`tateProfinitePosTopology`).

* **Module side `Ĥ^{2-i}(G, A)`.** Here `[Module.Finite ℤ A]` *does* hold, so for
  `2-i ≤ 0` the profinite structure is the `Module.Finite` limit
  `tateProfiniteProfiniteGrp`; for `2-i ≥ 1` it is discrete.  We package a single
  degree-split topology `aSideTopology A j` valid for every degree `j`.

* **Pontryagin dual target.** With the module-side topology in scope,
  `nakayamaTateProfiniteTarget A i` is
  `PontryaginDual (Multiplicative ↥(Ĥ^{2-i}(G, A)))` — Mathlib's group of
  continuous characters into `Circle` with its compact-open topology — so
  `cf:nakayama-tate-profinite` can be phrased as a `ContinuousAddEquiv` onto
  `Additive (nakayamaTateProfiniteTarget A i)`.

No proxy/`⊥` topology is used in the degree-`≤ 0` branches; the finite-layer
convention is carried exactly.  This module imports only `ContinuousCohomology`
and `ClassFieldTheory.HomLayerProfiniteFinite` (no `TateCohomology`), avoiding the
import cycle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### Internal-hom side `Ĥⁱ(G, Hom(A,C))` (`i ≤ 0`) -/

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
  {C : Rep ℤ G} (fm : FormationModule C)

/-- **The profinite group `Ĥⁱ(G, Hom(A,C))`** (`i ≤ 0`, `cf:nakayama-tate-profinite`).
Built from the abstract finite-layer profinite assembly
`tateProfiniteProfiniteGrpOfFinite`, whose finiteness hypothesis is supplied by
finite Nakayama–Tate duality (`tateProfiniteLayersFinite_homRep`). -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side profinite group, `i ≤ 0`)
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper,
-- `tateProfiniteProfiniteGrpOfFinite` at `(Rep.ihom A).obj C`.
@[implicit_reducible]
noncomputable def homTateProfiniteGrp (i : ℤ) (hi : i ≤ 0) : ProfiniteGrp.{0} :=
  tateProfiniteProfiniteGrpOfFinite ((Rep.ihom A).obj C) i hi
    (tateProfiniteLayersFinite_homRep A hA fm i hi)

/-- The chosen faithfulness equivalence identifying the underlying additive group
of `homTateProfiniteGrp` with `Ĥⁱ(G, Hom(A,C)) = tateProfinite (Hom A C) i`
(`i ≤ 0`, `cf:nakayama-tate-profinite`). -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side faithfulness `≃+`)
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper,
-- field projection `(tateProfiniteTransportGrpOfFinite …).addEquiv`.
@[implicit_reducible]
noncomputable def homTateAddEquiv (i : ℤ) (hi : i ≤ 0) :
    Additive ↥(homTateProfiniteGrp A hA fm i hi) ≃+
      ↥(tateProfinite ((Rep.ihom A).obj C) i) :=
  -- Use the **projection-compatible** transport instead of a bare `Classical.choice`,
  -- so the Hom-side faithfulness transport `homTateContinuousAddEquiv` intertwines the
  -- layer projection `tateProfiniteπ` with the `ProfiniteGrp` limit projection
  -- (`homTateAddEquiv_symm_π`), as needed by the `cf:nakayama-tate-profinite` layer
  -- restriction (`class-formations-10-1-2-1`).
  (tateProfiniteTransportGrpOfFinite ((Rep.ihom A).obj C) i hi
      (tateProfiniteLayersFinite_homRep A hA fm i hi)).addEquiv

/-- **The profinite topology on `Ĥⁱ(G, Hom(A,C))`** (`i ≤ 0`,
`cf:nakayama-tate-profinite`): transported from `homTateProfiniteGrp` along the
faithfulness equivalence `homTateAddEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side profinite topology, `i ≤ 0`)
@[reducible] noncomputable def homTateTopology (i : ℤ) (hi : i ≤ 0) :
    TopologicalSpace ↥(tateProfinite ((Rep.ihom A).obj C) i) :=
  tateProfiniteTopologyOfGrp (homTateAddEquiv A hA fm i hi)

/-- The Hom-side profinite topology as a `ContinuousAddEquiv` to the additive
profinite group `Additive ↥(homTateProfiniteGrp …)` (`cf:nakayama-tate-profinite`). -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side transport as `≃ₜ+`)
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper,
-- `tateProfiniteContinuousAddEquivOfGrp` of `homTateAddEquiv`.
@[implicit_reducible]
noncomputable def homTateContinuousAddEquiv (i : ℤ) (hi : i ≤ 0) :
    letI := homTateTopology A hA fm i hi
    ContinuousAddEquiv ↥(tateProfinite ((Rep.ihom A).obj C) i)
      (Additive ↥(homTateProfiniteGrp A hA fm i hi)) :=
  tateProfiniteContinuousAddEquivOfGrp (homTateAddEquiv A hA fm i hi)

/-- **Cone-leg law for the Hom-side faithfulness transport `e1`** (`i ≤ 0`,
`cf:nakayama-tate-profinite`, STEP A of `class-formations-10-1-2-1`).

The `U`-projection of the `ProfiniteGrp` cofiltered limit `homTateProfiniteGrp`,
read on the additive image of `v` under the faithfulness transport
`homTateContinuousAddEquiv` (`e1`), recovers the `ModuleCat` layer projection
`tateProfiniteπ ((Rep.ihom A).obj C) i hi U`. This holds because
`homTateAddEquiv` is now the projection-compatible transport
`tateProfiniteTransportGrpOfFinite` (not a bare `Classical.choice`), so its
cone-leg law `tateProfiniteπ_eq_limitπ_GrpOfFinite` applies. It is the domain-side
cone leg of the degree-`0` Nakayama–Tate iso `nakayamaTateProfiniteNonpos`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side cone-leg law `e1`, `i ≤ 0`)
theorem limitπ_homTateContinuousAddEquiv (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G) (v : ↥(tateProfinite ((Rep.ihom A).obj C) i)) :
    letI := homTateTopology A hA fm i hi
    limit.π (tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi
        (tateProfiniteLayersFinite_homRep A hA fm i hi) ⋙
          forget₂ FiniteGrp ProfiniteGrp) U
        (Additive.toMul ((homTateContinuousAddEquiv A hA fm i hi) v))
      = tateProfiniteπ ((Rep.ihom A).obj C) i hi U v := by
  let := homTateTopology A hA fm i hi
  have hcoe : (homTateContinuousAddEquiv A hA fm i hi) v
      = (homTateAddEquiv A hA fm i hi).symm v := rfl
  rw [hcoe,
    tateProfiniteπ_eq_limitπ_GrpOfFinite ((Rep.ihom A).obj C) i hi
      (tateProfiniteLayersFinite_homRep A hA fm i hi) U v]
  rfl

/-- `Ĥⁱ(G, Hom(A,C))` (`i ≤ 0`) is **compact** for the profinite topology. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side compact, `i ≤ 0`)
theorem compactSpace_homTate (i : ℤ) (hi : i ≤ 0) :
    @CompactSpace ↥(tateProfinite ((Rep.ihom A).obj C) i) (homTateTopology A hA fm i hi) :=
  compactSpace_tateProfiniteOfGrp (homTateAddEquiv A hA fm i hi)

/-- `Ĥⁱ(G, Hom(A,C))` (`i ≤ 0`) is **Hausdorff** for the profinite topology. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side Hausdorff, `i ≤ 0`)
theorem t2Space_homTate (i : ℤ) (hi : i ≤ 0) :
    @T2Space ↥(tateProfinite ((Rep.ihom A).obj C) i) (homTateTopology A hA fm i hi) :=
  t2Space_tateProfiniteOfGrp (homTateAddEquiv A hA fm i hi)

/-- `Ĥⁱ(G, Hom(A,C))` (`i ≤ 0`) is **totally disconnected** for the profinite
topology. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side totally disconnected, `i ≤ 0`)
theorem totallyDisconnectedSpace_homTate (i : ℤ) (hi : i ≤ 0) :
    @TotallyDisconnectedSpace ↥(tateProfinite ((Rep.ihom A).obj C) i)
      (homTateTopology A hA fm i hi) :=
  totallyDisconnectedSpace_tateProfiniteOfGrp (homTateAddEquiv A hA fm i hi)

/-- `Ĥⁱ(G, Hom(A,C))` (`i ≤ 0`) is a **topological additive group** for the
profinite topology. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side topological group, `i ≤ 0`)
theorem isTopologicalAddGroup_homTate (i : ℤ) (hi : i ≤ 0) :
    @IsTopologicalAddGroup ↥(tateProfinite ((Rep.ihom A).obj C) i)
      (homTateTopology A hA fm i hi) _ :=
  isTopologicalAddGroup_tateProfiniteOfGrp (homTateAddEquiv A hA fm i hi)

/-- **Discrete topology on `Ĥⁱ(G, Hom(A,C))`** in positive degrees (`i ≥ 1`,
`cf:nakayama-tate-profinite` / `profinite-cohom:topology`(i)): the generic
positive-degree discrete topology `tateProfinitePosTopology`, needing no
finiteness. It is discrete (`discreteTopology_tateProfinitePos`) and a topological
additive group (`isTopologicalAddGroup_tateProfinitePos`). -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side discrete topology, `i ≥ 1`)
@[reducible] noncomputable def homTatePosTopology (i : ℤ) (hi : 1 ≤ i) :
    TopologicalSpace ↥(tateProfinite ((Rep.ihom A).obj C) i) :=
  tateProfinitePosTopology (A := (Rep.ihom A).obj C) (i := i) hi

/-! ### Module side `Ĥʲ(G, A)` (all degrees `j`, via `[Module.Finite ℤ A]`) -/

-- The module side and Pontryagin-dual target need only `[Module.Finite ℤ A]`
-- (`ℤ`-freeness of `A` is a hypothesis of the internal-hom finiteness above).
omit [Module.Free ℤ A]

/-- The **projection-compatible** faithfulness equivalence for the module side in
degree `j ≤ 0` (`cf:nakayama-tate-profinite`): `A` is finitely generated over `ℤ`,
so the profinite structure is the `Module.Finite` limit `tateProfiniteProfiniteGrp`.

Unlike a bare `Classical.choice` of `tateProfinite_addEquiv_profiniteGrp`, this is
the `addEquiv` field of the projection-compatible transport
`tateProfiniteTransportGrp` (`CFT/ProfiniteCohomology/Tate.lean`), so it
intertwines `tateProfiniteπ` with the `ProfiniteGrp` limit projection
(`tateProfiniteπ_eq_limitπ_Grp`).  That projection compatibility is what makes
the layer projections continuous for `aSideTopology` below. -/
-- blueprint.tex cf:nakayama-tate-profinite (projection-compatible transport, j ≤ 0)
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper,
-- field projection `(tateProfiniteTransportGrp A j hj).addEquiv`.
@[implicit_reducible]
noncomputable def aSideAddEquiv (j : ℤ) (hj : j ≤ 0) :
    Additive ↥(tateProfiniteProfiniteGrp A j hj) ≃+ ↥(tateProfinite A j) :=
  (tateProfiniteTransportGrp A j hj).addEquiv

/-- The module-side profinite topology in degree `j ≤ 0`
(`cf:nakayama-tate-profinite`). -/
-- blueprint.tex cf:nakayama-tate-profinite (module-side profinite topology, `j ≤ 0`)
@[reducible] noncomputable def aSideTopologyNonpos (j : ℤ) (hj : j ≤ 0) :
    TopologicalSpace ↥(tateProfinite A j) :=
  tateProfiniteTopologyOfGrp (aSideAddEquiv A j hj)

omit [TotallyDisconnectedSpace G] in
/-- `Ĥʲ(G, A)` (`j ≤ 0`) is **compact** for the profinite topology. -/
-- blueprint.tex cf:nakayama-tate-profinite (module-side compact, `j ≤ 0`)
theorem compactSpace_aSide (j : ℤ) (hj : j ≤ 0) :
    @CompactSpace ↥(tateProfinite A j) (aSideTopologyNonpos A j hj) :=
  compactSpace_tateProfiniteOfGrp (aSideAddEquiv A j hj)

omit [TotallyDisconnectedSpace G] in
/-- `Ĥʲ(G, A)` (`j ≤ 0`) is **Hausdorff** for the profinite topology. -/
-- blueprint.tex cf:nakayama-tate-profinite (module-side Hausdorff, `j ≤ 0`)
theorem t2Space_aSide (j : ℤ) (hj : j ≤ 0) :
    @T2Space ↥(tateProfinite A j) (aSideTopologyNonpos A j hj) :=
  t2Space_tateProfiniteOfGrp (aSideAddEquiv A j hj)

omit [TotallyDisconnectedSpace G] in
/-- `Ĥʲ(G, A)` (`j ≤ 0`) is a **topological additive group** for the profinite
topology. -/
-- blueprint.tex cf:nakayama-tate-profinite (module-side topological group, `j ≤ 0`)
theorem isTopologicalAddGroup_aSide (j : ℤ) (hj : j ≤ 0) :
    @IsTopologicalAddGroup ↥(tateProfinite A j) (aSideTopologyNonpos A j hj) _ :=
  isTopologicalAddGroup_tateProfiniteOfGrp (aSideAddEquiv A j hj)

/-- **The module-side topology in every degree** (`cf:nakayama-tate-profinite`):
the profinite topology for `j ≤ 0`, the discrete topology for `j ≥ 1`. This is the
degree-split convention `profinite-cohom:topology`(i) as a single
`TopologicalSpace` on `Ĥʲ(G, A)`. -/
-- blueprint.tex cf:nakayama-tate-profinite (module-side topology, all degrees)
@[reducible] noncomputable def aSideTopology (j : ℤ) :
    TopologicalSpace ↥(tateProfinite A j) :=
  if hj : j ≤ 0 then aSideTopologyNonpos A j hj else ⊥

omit [TotallyDisconnectedSpace G] in
/-- `Ĥʲ(G, A)` is a **topological additive group** for the degree-split topology
`aSideTopology`, in *every* degree `j` (`cf:nakayama-tate-profinite`): the
profinite case for `j ≤ 0` and the discrete case for `j ≥ 1`. This is what makes
`Multiplicative ↥(tateProfinite A j)` a topological group, hence its Pontryagin
dual well-behaved. -/
-- blueprint.tex cf:nakayama-tate-profinite (module-side topological group, all degrees)
theorem isTopologicalAddGroup_aSideTopology (j : ℤ) :
    @IsTopologicalAddGroup ↥(tateProfinite A j) (aSideTopology A j) _ := by
  by_cases hj : j ≤ 0
  · rw [show aSideTopology A j = aSideTopologyNonpos A j hj from dite_eq_left hj]
    exact isTopologicalAddGroup_aSide A j hj
  · rw [show aSideTopology A j = (⊥ : TopologicalSpace ↥(tateProfinite A j)) from dite_eq_right hj]
    let : TopologicalSpace ↥(tateProfinite A j) := ⊥
    have : DiscreteTopology ↥(tateProfinite A j) := ⟨rfl⟩
    infer_instance

/-! ### Continuity of the layer projections for `aSideTopology` (`j ≤ 0`) -/

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of each layer projection for the module-side profinite topology**
(`cf:nakayama-tate-profinite`, projection-compatible transport, `j ≤ 0`).

For the transported profinite topology `aSideTopologyNonpos A j hj` on `Ĥʲ(G,A)`
(`Module.Finite ℤ A`, `j ≤ 0`), each layer projection
`tateProfiniteπ A j hj U : Ĥʲ(G,A) → Ĥʲ(G/U, Aᵁ)` is continuous into the discrete
layer topology.  Via the projection-compatible transport
(`tateProfiniteπ_eq_limitπ_Grp`) it factors through the continuous `ProfiniteGrp`
limit projection `limit.π (tateProfiniteFiniteDiagram … ⋙ forget₂ FiniteGrp ProfiniteGrp) U`,
whose finite (hence discrete) codomain has the bottom topology. -/
-- blueprint.tex cf:nakayama-tate-profinite (projection-compatible transport, j ≤ 0)
theorem tateProfiniteπ_continuous_aSide (j : ℤ) (hj : j ≤ 0) (U : OpenNormalSubgroup G) :
    @Continuous _ _ (aSideTopologyNonpos A j hj)
      (⊥ : TopologicalSpace ↥((tateProfiniteDiagram A j hj).obj U))
      (tateProfiniteπ A j hj U) := by
  let := aSideTopologyNonpos A j hj
  set F := tateProfiniteFiniteDiagram A j hj ⋙ forget₂ FiniteGrp ProfiniteGrp with hF
  have hfin : Finite ↥(F.obj U) :=
    (finite_tateProfiniteLayer A U j : Finite ↥((tateProfiniteDiagram A j hj).obj U))
  have hdisc : DiscreteTopology ↥(F.obj U) := Finite.instDiscreteTopology
  have hcont : Continuous (⇑(limit.π F U)) := (ProfiniteGrp.Hom.hom (limit.π F U)).continuous
  have hcont' : @Continuous _ _ _ (⊥ : TopologicalSpace ↥(F.obj U)) (⇑(limit.π F U)) := by
    rw [← DiscreteTopology.eq_bot (α := ↥(F.obj U))]; exact hcont
  have hfun : (⇑(tateProfiniteπ A j hj U))
      = (fun w : Additive ↥(tateProfiniteProfiniteGrp A j hj) => limit.π F U (Additive.toMul w))
        ∘ ⇑(tateProfiniteHomeomorphOfGrp (aSideAddEquiv A j hj)) := by
    funext v; simp only [Function.comp_apply]; exact tateProfiniteπ_eq_limitπ_Grp A j hj U v
  rw [show (⇑(tateProfiniteπ A j hj U)) = _ from hfun]
  exact hcont'.comp (tateProfiniteHomeomorphOfGrp (aSideAddEquiv A j hj)).continuous

omit [TotallyDisconnectedSpace G] in
/-- **Universal property of the module-side profinite topology: continuity into
`Ĥʲ(G,A)` reduces to layerwise continuity** (`cf:nakayama-tate-profinite`,
projection-compatible transport, `j ≤ 0`).

For a map `f : X → Ĥʲ(G,A)`, if for every open normal `U` the composite layer
projection `tateProfiniteπ A j hj U ∘ f` is continuous into the discrete layer
topology, then `f` is continuous for the transported profinite topology
`aSideTopologyNonpos A j hj`.  This is the cofiltered-limit / initial-topology
universal property transported across the homeomorphism
`tateProfiniteHomeomorphOfGrp` and the `ProfiniteGrp` limit. -/
-- blueprint.tex cf:nakayama-tate-profinite (projection-compatible transport, j ≤ 0)
theorem continuous_into_aSide (j : ℤ) (hj : j ≤ 0) {X : Type*} [TopologicalSpace X]
    (f : X → ↥(tateProfinite A j))
    (hf : ∀ U : OpenNormalSubgroup G,
      @Continuous _ _ _ (⊥ : TopologicalSpace ↥((tateProfiniteDiagram A j hj).obj U))
        (fun x => (tateProfiniteπ A j hj U) (f x))) :
    @Continuous _ _ _ (aSideTopologyNonpos A j hj) f := by
  classical
  let := aSideTopologyNonpos A j hj
  set F := tateProfiniteFiniteDiagram A j hj ⋙ forget₂ FiniteGrp ProfiniteGrp with hF
  have : ∀ U : OpenNormalSubgroup G, Finite ↥(F.obj U) := fun U =>
    (finite_tateProfiniteLayer A U j : Finite ↥((tateProfiniteDiagram A j hj).obj U))
  have : ∀ U : OpenNormalSubgroup G, DiscreteTopology ↥(F.obj U) := fun _ =>
    Finite.instDiscreteTopology
  refine (tateProfiniteHomeomorphOfGrp (aSideAddEquiv A j hj)).comp_continuous_iff.mp ?_
  set g : X → ↥(limit F) :=
    fun x => Additive.toMul ((tateProfiniteHomeomorphOfGrp (aSideAddEquiv A j hj)) (f x)) with hg
  change Continuous (fun x => Additive.ofMul (g x))
  refine continuous_ofMul.comp ?_
  let t : Limits.LimitCone F := ⟨ProfiniteGrp.limitCone F, ProfiniteGrp.limitConeIsLimit F⟩
  let iso := limit.isoLimitCone t
  have hback : Continuous (⇑(ProfiniteGrp.Hom.hom iso.inv)) :=
    (ProfiniteGrp.Hom.hom iso.inv).continuous
  suffices hcomp : Continuous (fun x => iso.hom (g x)) by
    refine (hback.comp hcomp).congr ?_
    intro x
    have hx := ProfiniteGrp.comp_apply iso.hom iso.inv (g x)
    rw [iso.hom_inv_id, ProfiniteGrp.id_apply] at hx
    exact hx.symm
  have hcoord : ∀ U : OpenNormalSubgroup G,
      (fun x => (iso.hom (g x)).val U) = (fun x => (tateProfiniteπ A j hj U) (f x)) := by
    intro U
    funext x
    have hπ := congrFun (congrArg (fun m : (limit F ⟶ F.obj U) => ⇑(ProfiniteGrp.Hom.hom m))
      (limit.isoLimitCone_hom_π t U)) (g x)
    simp only [ProfiniteGrp.comp_apply] at hπ
    have e1 : (iso.hom (g x)).val U = (ProfiniteGrp.Hom.hom (limit.π F U)) (g x) := by
      rw [← hπ]; rfl
    rw [e1]
    exact (tateProfiniteπ_eq_limitπ_Grp A j hj U (f x)).symm
  have hval : Continuous (fun x => (iso.hom (g x)).val) := by
    refine continuous_pi_iff.mpr (fun U => ?_)
    rw [hcoord U]
    exact hf U
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr hval

/-! ### The Pontryagin dual target -/

/-- **The Pontryagin dual target of `cf:nakayama-tate-profinite`** for degree `i`:
`Ĥ^{2-i}(G, A)^∨`, the additive form of Mathlib's `PontryaginDual` (continuous
characters into `Circle` with the compact-open topology) of the module-side group
`Ĥ^{2-i}(G, A)`, taken with the degree-split topology `aSideTopology` and viewed
multiplicatively.

`cf:nakayama-tate-profinite` is then the statement that `Ĥⁱ(G, Hom(A,C))` is
topologically isomorphic (a `ContinuousAddEquiv`) to
`nakayamaTateProfiniteTarget A i`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Pontryagin-dual target `Ĥ^{2-i}(G,A)^∨`)
noncomputable def nakayamaTateProfiniteTarget (i : ℤ) : Type :=
  letI := aSideTopology A (2 - i)
  Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))

omit [TotallyDisconnectedSpace G] in
/-- **The Pontryagin-dual target is an additive topological group.** With the
degree-split module-side topology in scope, the codomain
`Additive (PontryaginDual (Multiplicative ↥(Ĥ^{2-i}(G,A))))` of
`cf:nakayama-tate-profinite` is a genuine topological additive group (T2 and,
since the character dual of a topological group, `IsTopologicalGroup`). This
certifies that the final duality can be phrased as a `ContinuousAddEquiv` onto
this target. -/
-- blueprint.tex cf:nakayama-tate-profinite (Pontryagin-dual target is a topological add group)
theorem isTopologicalAddGroup_nakayamaTateProfiniteTarget (i : ℤ) :
    letI := aSideTopology A (2 - i)
    IsTopologicalAddGroup
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))) := by
  let := aSideTopology A (2 - i)
  infer_instance

end ClassFieldTheory
