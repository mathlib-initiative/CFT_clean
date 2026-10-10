/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate


/-!
# Profinite topology on `Ĥⁱ(G,A)` from an abstract finite-layer hypothesis

The module `ContinuousCohomology.Tate` builds the profinite (`ProfiniteGrp`)
topology on the negative-degree profinite Tate cohomology `Ĥⁱ(G, A)` (`i ≤ 0`)
under the hypothesis `[Module.Finite ℤ A]`, which is what guarantees (via
`finite_tateProfiniteLayer`) that every finite layer `Ĥⁱ(G/U, A^U)` is a *finite*
group, hence the cofiltered limit is profinite.

The blueprint convention for the topology (`profinite-cohom:topology`(i)) is
"directly from the finite layers": the load-bearing input is only that each
finite-layer group `Ĥⁱ(G/U, A^U)` is finite, however that finiteness is
established. For the coefficient module `Hom(A,C) = (Rep.ihom A).obj C` arising in
`cf:nakayama-tate-profinite` the module is *not* finitely generated, so
`[Module.Finite ℤ A]` fails; the finite-layer finiteness there is instead
supplied by the finite Tate–Nakayama duality (`tn:nakayama-tate`) with the finite
layer `Θ^{2-i}(G/U, A^U)`.

This module therefore factors the `Tate.lean` construction through an **abstract
finiteness hypothesis** on the layers, so that both callers — the `Module.Finite`
one and the TN-duality one — reuse a single profinite-structure assembly:

* `tateProfiniteFiniteDiagramOfFinite` — the finite-layer deflation diagram in
  `FiniteGrp`, taking the layer finiteness as a hypothesis;
* `tateProfiniteProfiniteGrpOfFinite` — the cofiltered `ProfiniteGrp` limit;
* `tateProfinite_addEquiv_profiniteGrpOfFinite` — its underlying additive group is
  `tateProfinite A i`.

These are exact generalisations of `tateProfiniteFiniteDiagram`,
`tateProfiniteProfiniteGrp`, `tateProfinite_addEquiv_profiniteGrp`: replacing the
`[Module.Finite ℤ A]`-derived `finite_tateProfiniteLayer` with an explicit
per-layer `Finite` hypothesis. It lives in the `profinite-cohom` part and imports
only `ContinuousCohomology.Tate`, so it is importable from `ClassFormations`
(and elsewhere) without any dependency on the downstream `Duality` part — avoiding
the import cycle that would arise from reusing `CFT/Duality/TopologicalPairing.lean`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- An abstract per-layer finiteness hypothesis for the profinite Tate inverse
system `tateProfiniteDiagram A i` (`i ≤ 0`): every finite layer `Ĥⁱ(G/U, A^U)` is
finite. This is the *only* input the profinite-structure assembly below needs; it
holds when `[Module.Finite ℤ A]` (`finite_tateProfiniteLayer`), and also for
`Hom(A,C)` layers via finite Tate–Nakayama duality (`tn:nakayama-tate`). -/
-- blueprint.tex profinite-cohom:topology (i) (finiteness of finite layers, abstracted)
def TateProfiniteLayersFinite (A : Rep ℤ G) (i : ℤ) (hi : i ≤ 0) : Prop :=
  ∀ U : OpenNormalSubgroup G, Finite ↥((tateProfiniteDiagram A i hi).obj U)

omit [TotallyDisconnectedSpace G] in
/-- `[Module.Finite ℤ A]` supplies the abstract layer-finiteness hypothesis, via
`finite_tateProfiniteLayer`. -/
theorem tateProfiniteLayersFinite_of_moduleFinite (A : Rep ℤ G) [Module.Finite ℤ A]
    (i : ℤ) (hi : i ≤ 0) : TateProfiniteLayersFinite A i hi :=
  fun U => finite_tateProfiniteLayer A U i

open scoped Multiplicative in
-- The category-theoretic `FiniteGrp` functoriality proofs (`map_id`/`map_comp`
-- through `AddMonoidHom.toMultiplicative` of the `ModuleCat ℤ` deflations) need a
/-- **The finite-group deflation inverse system** (`profinite-cohom:topology`(i),
profinite conclusion). For `A` finitely generated over `ℤ` and `i ≤ 0`, the
deflation inverse system `tateProfiniteDiagram A i` of finite layers
`Ĥⁱ(G/U, A^U)`, viewed as a functor into the category `FiniteGrp` of *finite
discrete groups*: each layer is finite by `finite_tateProfiniteLayer`, its
abelian group is taken multiplicatively (`Multiplicative`) so it lands in
`FiniteGrp`, and the deflation transitions are the multiplicative reinterpretation
(`AddMonoidHom.toMultiplicative`) of the additive `ModuleCat ℤ` transition maps.

This is the lift of the `ModuleCat ℤ` diagram to finite discrete groups demanded
by the Lean-facing note `profinite-cohom:topology-mathlib`; composing with
`forget₂ FiniteGrp ProfiniteGrp` and taking the cofiltered `limit` exhibits
`Ĥⁱ(G, A)` (`i ≤ 0`) as a profinite group. -/
-- blueprint.tex profinite-cohom:topology (i) (finite-layer diagram in `FiniteGrp`)
@[implicit_reducible]
noncomputable def tateProfiniteFiniteDiagramOfFinite (A : Rep ℤ G)
    (i : ℤ) (hi : i ≤ 0) (hfin : TateProfiniteLayersFinite A i hi) :
    OpenNormalSubgroup G ⥤ FiniteGrp.{0} where
  obj U :=
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj U) := hfin U
    FiniteGrp.of (Multiplicative ↥((tateProfiniteDiagram A i hi).obj U))
  map {V U} f :=
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj V) := hfin V
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj U) := hfin U
    FiniteGrp.ofHom
      (((tateProfiniteDiagram A i hi).map f).hom.toAddMonoidHom.toMultiplicative)
  map_id U := by
    have : Finite ↥((tateProfiniteDiagram A i hi).obj U) := hfin U
    ext x
    simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    rfl
  map_comp {V U W} f g := by
    have : Finite ↥((tateProfiniteDiagram A i hi).obj V) := hfin V
    have : Finite ↥((tateProfiniteDiagram A i hi).obj U) := hfin U
    have : Finite ↥((tateProfiniteDiagram A i hi).obj W) := hfin W
    ext x
    simp only [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
    rfl

/-- **Profinite structure on `Ĥⁱ(G, A)` for `i ≤ 0`** (`profinite-cohom:topology`(i),
profinite conclusion). For `A` finitely generated over `ℤ` and `i ≤ 0`, the
`ProfiniteGrp` obtained as the cofiltered `limit` of the finite discrete layers
`Ĥⁱ(G/U, A^U)` (`tateProfiniteFiniteDiagram`, pushed into `ProfiniteGrp` by
`forget₂ FiniteGrp ProfiniteGrp`). By `profinite-cohom:tate-profinite` this is the
topological incarnation of `tateProfinite A i` — the profinite group `Ĥⁱ(G, A)`. -/
-- blueprint.tex profinite-cohom:topology (i) (`Ĥⁱ(G,A)` (i≤0) as a ProfiniteGrp)
@[implicit_reducible]
noncomputable def tateProfiniteProfiniteGrpOfFinite (A : Rep ℤ G)
    (i : ℤ) (hi : i ≤ 0) (hfin : TateProfiniteLayersFinite A i hi) : ProfiniteGrp.{0} :=
  limit (tateProfiniteFiniteDiagramOfFinite A i hi hfin ⋙ forget₂ FiniteGrp ProfiniteGrp)

/-- **Projection-compatible transport datum** for the finite-layer profinite
structure `tateProfiniteProfiniteGrpOfFinite` on `Ĥⁱ(G, A)` (`i ≤ 0`,
`profinite-cohom:topology`(i)).

This is the abstract-finiteness mirror of
`ContinuousCohomology.TateProfiniteTransportGrp` (`Tate.lean`, the
`[Module.Finite ℤ A]` version): unlike the bare `Nonempty` faithfulness
equivalence of `tateProfinite_addEquiv_profiniteGrpOfFinite`, it bundles a
*concrete* additive equivalence together with the record that it commutes with the
cofiltered-limit projections, so that composing with the `ModuleCat` layer
projection `tateProfiniteπ A i hi U` recovers the underlying function of the
`ProfiniteGrp` limit projection. It is the datum discarded by the
`Classical.choice` of the `Nonempty` form, and is what makes the Hom-side layer
projections of `cf:nakayama-tate-profinite` computable through the faithfulness
transport `homTateContinuousAddEquiv`. -/
-- blueprint.tex profinite-cohom:topology (i)
-- (projection-compatible transport, `i ≤ 0`, abstracted)
structure TateProfiniteTransportGrpOfFinite (A : Rep ℤ G) (i : ℤ) (hi : i ≤ 0)
    (hfin : TateProfiniteLayersFinite A i hi) where
  /-- The transport additive equivalence `Additive ↥(Ĥⁱ_prof) ≃+ Ĥⁱ(G,A)`. -/
  addEquiv : Additive ↥(tateProfiniteProfiniteGrpOfFinite A i hi hfin) ≃+
    ↥(tateProfinite A i)
  /-- Projection compatibility: `addEquiv` intertwines the `ModuleCat` layer
  projection `tateProfiniteπ` with the `ProfiniteGrp` limit projection. -/
  π_apply : ∀ (U : OpenNormalSubgroup G)
    (a : ↥(tateProfiniteProfiniteGrpOfFinite A i hi hfin)),
    (tateProfiniteπ A i hi U) (addEquiv (Additive.ofMul a))
      = limit.π (tateProfiniteFiniteDiagramOfFinite A i hi hfin ⋙
          forget₂ FiniteGrp ProfiniteGrp) U a

/-- **Construction of the projection-compatible transport** for the finite-layer
profinite structure (`profinite-cohom:topology`(i), `i ≤ 0`, abstracted).

`tateProfiniteLimitAddEquiv` (`Tate.lean`) for the finite-layer diagram
`tateProfiniteFiniteDiagramOfFinite`, whose underlying types are the layers
`Multiplicative Ĥⁱ(G/U, A^U)` (`Multiplicative.toAdd` componentwise) — the same construction
as `tateProfiniteTransportGrp`, applied to the abstract-finiteness diagram. -/
-- blueprint.tex profinite-cohom:topology (i)
-- (projection-compatible transport, `i ≤ 0`, abstracted)
noncomputable def tateProfiniteTransportGrpOfFinite (A : Rep ℤ G) (i : ℤ) (hi : i ≤ 0)
    (hfin : TateProfiniteLayersFinite A i hi) :
    TateProfiniteTransportGrpOfFinite A i hi hfin :=
  let h : (tateProfiniteFiniteDiagramOfFinite A i hi hfin ⋙ forget₂ FiniteGrp ProfiniteGrp) ⋙
      forget ProfiniteGrp ≅ tateProfiniteDiagram A i hi ⋙ forget (ModuleCat ℤ) :=
    NatIso.ofComponents (fun U =>
      (Multiplicative.toAdd : Multiplicative ↥((tateProfiniteDiagram A i hi).obj U) ≃ _).toIso)
      (fun _ => rfl)
  have hmul : ∀ (U : OpenNormalSubgroup G) (x y : ↥((tateProfiniteFiniteDiagramOfFinite A i hi
      hfin ⋙ forget₂ FiniteGrp ProfiniteGrp).obj U)),
      h.hom.app U (x * y) = h.hom.app U x + h.hom.app U y :=
    fun _ _ _ => rfl
  { addEquiv := tateProfiniteLimitAddEquiv A i hi
      (tateProfiniteFiniteDiagramOfFinite A i hi hfin ⋙ forget₂ FiniteGrp ProfiniteGrp) h hmul
    π_apply := fun U a => tateProfiniteπ_tateProfiniteLimitAddEquiv A i hi
      (tateProfiniteFiniteDiagramOfFinite A i hi hfin ⋙ forget₂ FiniteGrp ProfiniteGrp) h hmul
      U a }

omit [TotallyDisconnectedSpace G] in
/-- **Faithfulness of the profinite structure** (`profinite-cohom:topology`(i)):
the underlying additive group of the profinite group `tateProfiniteProfiniteGrp A i`
is (additively) `Ĥⁱ(G, A) = tateProfinite A i`. Both are the cofiltered limit of
the same finite layers `Ĥⁱ(G/U, A^U)` — one in `ProfiniteGrp`, one in
`ModuleCat ℤ` — so the underlying abelian groups agree; this is what makes
`tateProfiniteProfiniteGrp` *the* profinite topology on `Ĥⁱ(G, A)`.

Proof: the additive equivalence of the projection-compatible transport datum
`tateProfiniteTransportGrpOfFinite` (both sides are limits of the *same* finite-layer
diagram, multiplicative vs. additive; the forgetful functors to `Type` create the
limits). -/
-- blueprint.tex profinite-cohom:topology (i) (profinite group is `Ĥⁱ(G,A)`)
theorem tateProfinite_addEquiv_profiniteGrpOfFinite (A : Rep ℤ G)
    (i : ℤ) (hi : i ≤ 0) (hfin : TateProfiniteLayersFinite A i hi) :
    Nonempty (Additive ↥(tateProfiniteProfiniteGrpOfFinite A i hi hfin) ≃+
      ↥(tateProfinite A i)) :=
  ⟨(tateProfiniteTransportGrpOfFinite A i hi hfin).addEquiv⟩

omit [TotallyDisconnectedSpace G] in
/-- **Layerwise formula for the transported layer projection** for the
finite-layer profinite structure (`profinite-cohom:topology`(i), `i ≤ 0`,
abstracted). Pointwise consequence of `π_apply`; the abstract-finiteness mirror
of `tateProfiniteπ_eq_limitπ_Grp`. -/
-- blueprint.tex profinite-cohom:topology (i)
-- (transported layer projection = limit projection, abstracted)
theorem tateProfiniteπ_eq_limitπ_GrpOfFinite (A : Rep ℤ G) (i : ℤ) (hi : i ≤ 0)
    (hfin : TateProfiniteLayersFinite A i hi) (U : OpenNormalSubgroup G)
    (v : ↥(tateProfinite A i)) :
    (tateProfiniteπ A i hi U) v
      = limit.π (tateProfiniteFiniteDiagramOfFinite A i hi hfin ⋙
          forget₂ FiniteGrp ProfiniteGrp) U
          (Additive.toMul
            ((tateProfiniteTransportGrpOfFinite A i hi hfin).addEquiv.symm v)) := by
  have h := (tateProfiniteTransportGrpOfFinite A i hi hfin).π_apply U
    (Additive.toMul ((tateProfiniteTransportGrpOfFinite A i hi hfin).addEquiv.symm v))
  have harg : ((tateProfiniteTransportGrpOfFinite A i hi hfin).addEquiv)
      (Additive.ofMul (Additive.toMul
        ((tateProfiniteTransportGrpOfFinite A i hi hfin).addEquiv.symm v))) = v := by
    change (tateProfiniteTransportGrpOfFinite A i hi hfin).addEquiv
      ((tateProfiniteTransportGrpOfFinite A i hi hfin).addEquiv.symm v) = v
    exact (tateProfiniteTransportGrpOfFinite A i hi hfin).addEquiv.apply_symm_apply v
  rw [harg] at h
  exact h

end ContinuousCohomology
