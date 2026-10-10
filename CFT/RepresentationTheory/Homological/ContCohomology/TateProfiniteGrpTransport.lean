/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import Mathlib.Topology.Homeomorph.TransferInstance
public import Mathlib.Topology.Algebra.Module.TransferInstance

/-!
# Transporting a `ProfiniteGrp` structure onto `Ĥⁱ(G, A)` (`i ≤ 0`)

The negative-degree profinite Tate cohomology `Ĥⁱ(G, A)` (`tateProfinite A i`,
`i ≤ 0`) is the underlying additive group of a profinite group `P : ProfiniteGrp`
whenever every finite layer is finite — the cofiltered limit
`tateProfiniteProfiniteGrp` (`[Module.Finite ℤ A]`) or, more generally,
`tateProfiniteProfiniteGrpOfFinite` (`TopologyFiniteLayers.lean`).  In both cases
the identification is packaged as a `Nonempty` additive equivalence
`Additive ↥P ≃+ ↥(tateProfinite A i)`.

This module transports the profinite topology of `P` onto `↥(tateProfinite A i)`
across *any* such additive equivalence `e`, exposing:

* `tateProfiniteTopologyOfGrp e` — the transported topology;
* `tateProfiniteHomeomorphOfGrp e` / `tateProfiniteContinuousAddEquivOfGrp e` —
  the transport as a `Homeomorph` / `ContinuousAddEquiv` to `Additive ↥P`;
* the four profinite-group facts for this topology
  (`CompactSpace`, `T2Space`, `TotallyDisconnectedSpace`, `IsTopologicalAddGroup`).

It is the degree-`≤ 0` half of the topology packaging demanded by
`profinite-cohom:topology`(i) and the target-side setup of
`cf:nakayama-tate-profinite`.  It is a straightforward abstraction of the
level-compact transport `ClassFieldTheory.tateProfiniteTopologyLC`
(`TateProfiniteTopologyLC.lean`), keyed only on the abstract additive equivalence
and hence reusable by both the `Module.Finite` and the finite-Tate–Nakayama
callers, and imports nothing from the `Duality` part (avoiding the import cycle).
-/

@[expose] public section

open CategoryTheory Rep

namespace ContinuousCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A : Rep ℤ G} {i : ℤ} {P : ProfiniteGrp.{0}}

/-- The carrier `Equiv` from `Ĥⁱ(G, A)` to the (additive) underlying set of the
profinite group `P`, used to transport the profinite topology. -/
-- blueprint.tex profinite-cohom:topology (i) (transport carrier equiv)
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper,
-- `e.symm.toEquiv`, the underlying equivalence of a known `AddEquiv`.
@[implicit_reducible]
noncomputable def tateProfiniteEquivOfGrp
    (e : Additive ↥P ≃+ ↥(tateProfinite A i)) : ↥(tateProfinite A i) ≃ Additive ↥P :=
  e.symm.toEquiv

/-- **The transported profinite topology on `Ĥⁱ(G, A)`** (`i ≤ 0`,
`profinite-cohom:topology`(i)): the topology induced from the profinite topology
of `P` along the chosen faithfulness equivalence `e`. Exposed as a `def`, not a
global `instance`, since it depends on a (classical) choice of `e`. -/
-- blueprint.tex profinite-cohom:topology (i) (transported profinite topology)
@[reducible] noncomputable def tateProfiniteTopologyOfGrp
    (e : Additive ↥P ≃+ ↥(tateProfinite A i)) : TopologicalSpace ↥(tateProfinite A i) :=
  (tateProfiniteEquivOfGrp e).topologicalSpace

/-- **The transport homeomorphism**: with the topology `tateProfiniteTopologyOfGrp e`,
`Ĥⁱ(G, A)` is homeomorphic to the underlying additive space of the profinite group
`P` (`profinite-cohom:topology`(i)). -/
-- blueprint.tex profinite-cohom:topology (i) (transport homeomorphism)
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper,
-- `(tateProfiniteEquivOfGrp e).homeomorph`, Mathlib's transfer homeomorphism.
@[implicit_reducible]
noncomputable def tateProfiniteHomeomorphOfGrp
    (e : Additive ↥P ≃+ ↥(tateProfinite A i)) :
    @Homeomorph ↥(tateProfinite A i) (Additive ↥P) (tateProfiniteTopologyOfGrp e) _ :=
  (tateProfiniteEquivOfGrp e).homeomorph

/-- **The transport as a `ContinuousAddEquiv`**: with the transported topology,
`Ĥⁱ(G, A)` is topological-group-isomorphic to the additive profinite group
`Additive ↥P` (`profinite-cohom:topology`(i)). -/
-- blueprint.tex profinite-cohom:topology (i) (transport as continuous additive equivalence)
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]` — a transparent wrapper,
-- `ContinuousAddEquiv.mk'` of the known homeomorphism.
@[implicit_reducible]
noncomputable def tateProfiniteContinuousAddEquivOfGrp
    (e : Additive ↥P ≃+ ↥(tateProfinite A i)) :
    letI := tateProfiniteTopologyOfGrp e
    ContinuousAddEquiv ↥(tateProfinite A i) (Additive ↥P) :=
  letI := tateProfiniteTopologyOfGrp e
  ContinuousAddEquiv.mk' (tateProfiniteHomeomorphOfGrp e) (map_add e.symm)

omit [TotallyDisconnectedSpace G] in
/-- With the transported topology, `Ĥⁱ(G, A)` (`i ≤ 0`) is **compact**
(`profinite-cohom:topology`(i)). -/
-- blueprint.tex profinite-cohom:topology (i) (`Ĥⁱ(G,A)` compact, `i ≤ 0`)
theorem compactSpace_tateProfiniteOfGrp
    (e : Additive ↥P ≃+ ↥(tateProfinite A i)) :
    @CompactSpace ↥(tateProfinite A i) (tateProfiniteTopologyOfGrp e) :=
  letI := tateProfiniteTopologyOfGrp e
  (tateProfiniteHomeomorphOfGrp e).symm.compactSpace

omit [TotallyDisconnectedSpace G] in
/-- With the transported topology, `Ĥⁱ(G, A)` (`i ≤ 0`) is **Hausdorff**
(`profinite-cohom:topology`(i)). -/
-- blueprint.tex profinite-cohom:topology (i) (`Ĥⁱ(G,A)` Hausdorff, `i ≤ 0`)
theorem t2Space_tateProfiniteOfGrp
    (e : Additive ↥P ≃+ ↥(tateProfinite A i)) :
    @T2Space ↥(tateProfinite A i) (tateProfiniteTopologyOfGrp e) :=
  letI := tateProfiniteTopologyOfGrp e
  (tateProfiniteHomeomorphOfGrp e).symm.t2Space

omit [TotallyDisconnectedSpace G] in
/-- With the transported topology, `Ĥⁱ(G, A)` (`i ≤ 0`) is **totally
disconnected** (`profinite-cohom:topology`(i)). -/
-- blueprint.tex profinite-cohom:topology (i) (`Ĥⁱ(G,A)` totally disconnected, `i ≤ 0`)
theorem totallyDisconnectedSpace_tateProfiniteOfGrp
    (e : Additive ↥P ≃+ ↥(tateProfinite A i)) :
    @TotallyDisconnectedSpace ↥(tateProfinite A i) (tateProfiniteTopologyOfGrp e) :=
  letI := tateProfiniteTopologyOfGrp e
  (tateProfiniteHomeomorphOfGrp e).symm.totallyDisconnectedSpace

omit [TotallyDisconnectedSpace G] in
/-- With the transported topology, `Ĥⁱ(G, A)` (`i ≤ 0`) is a **topological
additive group** (`profinite-cohom:topology`(i)). -/
-- blueprint.tex profinite-cohom:topology (i) (`Ĥⁱ(G,A)` topological additive group, `i ≤ 0`)
theorem isTopologicalAddGroup_tateProfiniteOfGrp
    (e : Additive ↥P ≃+ ↥(tateProfinite A i)) :
    @IsTopologicalAddGroup ↥(tateProfinite A i) (tateProfiniteTopologyOfGrp e) _ :=
  letI := tateProfiniteTopologyOfGrp e
  (tateProfiniteContinuousAddEquivOfGrp e).isTopologicalAddGroup

end ContinuousCohomology
