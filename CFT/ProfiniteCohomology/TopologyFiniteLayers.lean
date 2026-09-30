/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Tate

/-!
# Profinite topology on `Ĥⁱ(G,A)` from an abstract finite-layer hypothesis

The module `CFT.ProfiniteCohomology.Tate` builds the profinite (`ProfiniteGrp`)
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
only `CFT.ProfiniteCohomology.Tate`, so it is importable from `ClassFormations`
(and elsewhere) without any dependency on the downstream `Duality` part — avoiding
the import cycle that would arise from reusing `CFT/Duality/TopologicalPairing.lean`.
-/

open CategoryTheory CategoryTheory.Limits Rep CFT.Foundations

namespace CFT.ProfiniteCohomology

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
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj U) := hfin U
    ext x
    simp only [CategoryTheory.Functor.map_id, FiniteGrp.ofHom_apply,
      AddMonoidHom.coe_toMultiplicative, Function.comp_apply, ModuleCat.hom_id,
      LinearMap.toAddMonoidHom_coe, LinearMap.id_coe, id_eq]
    rfl
  map_comp {V U W} f g := by
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj V) := hfin V
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj U) := hfin U
    haveI : Finite ↥((tateProfiniteDiagram A i hi).obj W) := hfin W
    ext x
    simp only [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
      FiniteGrp.ofHom_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp]
    rfl

/-- **Profinite structure on `Ĥⁱ(G, A)` for `i ≤ 0`** (`profinite-cohom:topology`(i),
profinite conclusion). For `A` finitely generated over `ℤ` and `i ≤ 0`, the
`ProfiniteGrp` obtained as the cofiltered `limit` of the finite discrete layers
`Ĥⁱ(G/U, A^U)` (`tateProfiniteFiniteDiagram`, pushed into `ProfiniteGrp` by
`forget₂ FiniteGrp ProfiniteGrp`). By `profinite-cohom:tate-profinite` this is the
topological incarnation of `tateProfinite A i` — the profinite group `Ĥⁱ(G, A)`. -/
-- blueprint.tex profinite-cohom:topology (i) (`Ĥⁱ(G,A)` (i≤0) as a ProfiniteGrp)
noncomputable def tateProfiniteProfiniteGrpOfFinite (A : Rep ℤ G)
    (i : ℤ) (hi : i ≤ 0) (hfin : TateProfiniteLayersFinite A i hi) : ProfiniteGrp.{0} :=
  limit (tateProfiniteFiniteDiagramOfFinite A i hi hfin ⋙ forget₂ FiniteGrp ProfiniteGrp)

/-- **Faithfulness of the profinite structure** (`profinite-cohom:topology`(i)):
the underlying additive group of the profinite group `tateProfiniteProfiniteGrp A i`
is (additively) `Ĥⁱ(G, A) = tateProfinite A i`. Both are the cofiltered limit of
the same finite layers `Ĥⁱ(G/U, A^U)` — one in `ProfiniteGrp`, one in
`ModuleCat ℤ` — so the underlying abelian groups agree; this is what makes
`tateProfiniteProfiniteGrp` *the* profinite topology on `Ĥⁱ(G, A)`.

Proof: both sides are limits of the *same* finite-layer diagram (multiplicative
vs. additive); the forgetful functors to `Type` create the limits, so both
underlying sets are the section subgroup, and the bijection transports the
group law from `Multiplicative` to `Additive` coordinatewise. -/
-- blueprint.tex profinite-cohom:topology (i) (profinite group is `Ĥⁱ(G,A)`)
theorem tateProfinite_addEquiv_profiniteGrpOfFinite (A : Rep ℤ G)
    (i : ℤ) (hi : i ≤ 0) (hfin : TateProfiniteLayersFinite A i hi) :
    Nonempty (Additive ↥(tateProfiniteProfiniteGrpOfFinite A i hi hfin) ≃+
      ↥(tateProfinite A i)) := by
  classical
  -- Both sides are limits of the *same* diagram of finite abelian layers
  -- `Ĥⁱ(G/U, A^U)`: on the ProfiniteGrp side taken multiplicatively (via
  -- `Multiplicative` + `forget₂ FiniteGrp ProfiniteGrp`), on the `ModuleCat ℤ`
  -- side additively. The forgetful functors to `Type` create these limits, so
  -- both underlying sets are the cone-point section subgroup; we transport the
  -- section descriptions across `Additive`/`Multiplicative`.
  rw [tateProfinite_of_nonpos A i hi]
  -- `forget ProfiniteGrp` preserves limits (it factors through `Profinite`).
  have hpres : ∀ (K : OpenNormalSubgroup G ⥤ ProfiniteGrp.{0}),
      PreservesLimit K (forget ProfiniteGrp) := by
    intro K
    have h1 : PreservesLimit K (forget₂ ProfiniteGrp Profinite ⋙ forget Profinite) :=
      inferInstance
    have e : forget₂ ProfiniteGrp Profinite ⋙ forget Profinite = forget ProfiniteGrp :=
      HasForget₂.forget_comp
    rwa [e] at h1
  set D := tateProfiniteDiagram A i hi with hDdef
  set F := tateProfiniteFiniteDiagramOfFinite A i hi hfin ⋙ forget₂ FiniteGrp ProfiniteGrp
    with hFdef
  haveI := hpres F
  let tP := isLimitOfPreserves (forget ProfiniteGrp) (limit.isLimit F)
  let tM := isLimitOfPreserves (forget (ModuleCat ℤ)) (limit.isLimit D)
  -- underlying-set ≃ sections, on each side
  let sP := Types.isLimitEquivSections tP
  let sM := Types.isLimitEquivSections tM
  -- a `D`-section built from a limit-`F` element (the section predicates coincide
  -- definitionally, since `F.map` is `AddMonoidHom.toMultiplicative` of `D.map`)
  let sec : ↥(limit F) → (D ⋙ forget (ModuleCat ℤ)).sections := fun a =>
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

/-- **Projection-compatible transport datum** for the finite-layer profinite
structure `tateProfiniteProfiniteGrpOfFinite` on `Ĥⁱ(G, A)` (`i ≤ 0`,
`profinite-cohom:topology`(i)).

This is the abstract-finiteness mirror of
`CFT.ProfiniteCohomology.TateProfiniteTransportGrp` (`Tate.lean`, the
`[Module.Finite ℤ A]` version): unlike the bare `Nonempty` faithfulness
equivalence of `tateProfinite_addEquiv_profiniteGrpOfFinite`, it bundles a
*concrete* additive equivalence together with the record that it commutes with the
cofiltered-limit projections, so that composing with the `ModuleCat` layer
projection `tateProfiniteπ A i hi U` recovers the underlying function of the
`ProfiniteGrp` limit projection. It is the datum discarded by the
`Classical.choice` of the `Nonempty` form, and is what makes the Hom-side layer
projections of `cf:nakayama-tate-profinite` computable through the faithfulness
transport `homTateContinuousAddEquiv`. -/
-- blueprint.tex profinite-cohom:topology (i) (projection-compatible transport, `i ≤ 0`, abstracted)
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

-- BUMP: A.1 — `ModuleCat.comp_apply` across the `tateProfinite A i ≡ limit (tateProfiniteDiagram A i hi)` `eqToHom` seam; Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Construction of the projection-compatible transport** for the finite-layer
profinite structure (`profinite-cohom:topology`(i), `i ≤ 0`, abstracted).

Re-derives the section-based bijection `e : ↥(limit F) ≃ ↥(limit D)` from the proof
of `tateProfinite_addEquiv_profiniteGrpOfFinite`, *keeping* the
projection-commutation fact `hchar : limit.π D U (e a) = limit.π F U a` that the
`Nonempty` statement discards, and composes with the `eqToHom` identification
`Ĥⁱ(G,A) = limit D`. Verbatim mirror of `tateProfiniteTransportGrp`. -/
-- blueprint.tex profinite-cohom:topology (i) (projection-compatible transport, `i ≤ 0`, abstracted)
noncomputable def tateProfiniteTransportGrpOfFinite (A : Rep ℤ G) (i : ℤ) (hi : i ≤ 0)
    (hfin : TateProfiniteLayersFinite A i hi) :
    TateProfiniteTransportGrpOfFinite A i hi hfin := by
  classical
  have hpres : ∀ (K : OpenNormalSubgroup G ⥤ ProfiniteGrp.{0}),
      PreservesLimit K (forget ProfiniteGrp) := by
    intro K
    have h1 : PreservesLimit K (forget₂ ProfiniteGrp Profinite ⋙ forget Profinite) :=
      inferInstance
    have e : forget₂ ProfiniteGrp Profinite ⋙ forget Profinite = forget ProfiniteGrp :=
      HasForget₂.forget_comp
    rwa [e] at h1
  set D := tateProfiniteDiagram A i hi with hDdef
  set F := tateProfiniteFiniteDiagramOfFinite A i hi hfin ⋙ forget₂ FiniteGrp ProfiniteGrp
    with hFdef
  haveI := hpres F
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
  let eqE : ↥(tateProfinite A i) ≃+ ↥(limit D) :=
    (eqToIso (tateProfinite_of_nonpos A i hi)).toLinearEquiv.toAddEquiv
  refine { addEquiv := addE.trans eqE.symm, π_apply := ?_ }
  intro U a
  -- BUMP (A.1, translation 3): state the pointwise composite directly; `rw [tateProfiniteπ,
  -- ModuleCat.comp_apply]` no longer matches across the `tateProfinite A i` / `limit D` seam.
  change (limit.π (tateProfiniteDiagram A i hi) U)
    ((eqToHom (tateProfinite_of_nonpos A i hi)) (eqE.symm (e a))) = limit.π F U a
  have hcancel : (eqToHom (tateProfinite_of_nonpos A i hi)) (eqE.symm (e a)) = e a := by
    change eqE (eqE.symm (e a)) = e a
    rw [eqE.apply_symm_apply]
  rw [hcancel]
  exact hchar a U

/-- **Layerwise formula for the transported layer projection** for the
finite-layer profinite structure (`profinite-cohom:topology`(i), `i ≤ 0`,
abstracted). Pointwise consequence of `π_apply`; the abstract-finiteness mirror
of `tateProfiniteπ_eq_limitπ_Grp`. -/
-- blueprint.tex profinite-cohom:topology (i) (transported layer projection = limit projection, abstracted)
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

end CFT.ProfiniteCohomology
