/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryFlex

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibleFamily

public import CFT.RepresentationTheory.Homological.ContCohomology.InvariantsLeftExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNDimShift

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.CriterionGeneral

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.TwoOutOfThreeGeneral


/-!
# Part 9: cross-group compatibility square of the faithful `\UN` boundary legs

Task `class-formations-2-flexfamily-hyp-3-3-2` (point 3 of the parent
`class-formations-2-flexfamily-hyp-3-3`).  This is the blueprint-faithful
(`\UN`-based) replacement for `surjColumnδFlex_naturality`
(`CFT/ClassFormations/SurjectivityColumnTransitionSquare.lean`), which is built on
the OBSOLETE whole-group `normImage` column `surjColumn` and the (trivial-action)
`univNormFamily`.

With the transported finite-layer boundary leg `unSurjColumnδFlex`
(`CFT/ClassFormations/UNSurjectivityColumnBoundaryFlex.lean`, hyp-3-3) and the
faithful `\UN` flexible families `unUnivNormFamily` / `unResidualFamily`
(`CFT/ClassFormations/UNFlexibleFamily.lean`, hyp-3-3-1), we state the
**cross-group compatibility square** making those legs a cone.

## Type-checking of the square

Both verticals are genuine `UNFlexibleFamily.transition` (modified deflation):
* **source vertical** = `(unUnivNormFamily A'').transition h n hn`, whose
  `residualRep U` is defeq to `unLayerRep A'' U = (unSurjColumn A A'' j U).X₃`
  (`unUnivNormFamily_residualRep`, `unSurjColumn_X₃`) — the source of
  `unSurjColumnδFlex`;
* **target vertical** = `(unResidualFamily A' A A'' i j hij).transition h (n+1) hn1`,
  whose `residualRep U` is defeq to `unResidualRepFaithful A' A A'' i j U`
  (`unResidualFamily_residualRep`) — the target of `unSurjColumnδFlex`.

So the four legs compose on the nose (`tateCohomology X n` is defeq to
`(tateCohomologyFunctor n).obj X`), exactly as in `surjColumnδFlex_naturality`.

## Faithfulness

The statement carries `hij`, `hexact`, `hmono` exactly, uses the faithful level
condition `UNNormImageSurjAt` at both layers, and both verticals are genuine
`UNFlexibleFamily.transition` (modified deflation), not proxies.  The large
cross-group deflation-compatibility proof is deferred to the child task
`class-formations-2-flexfamily-hyp-3-3-2-1`, exactly as the existing
`surjColumnδFlex_naturality` defers its analogous obligation.

## Reuse

`unSurjColumnδFlex`, `unUnivNormFamily`, `unResidualFamily`,
`UNFlexibleFamily.transition`, `TateCohomology.δ(_naturality)`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory
-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules.
noncomputable local instance instFintypeOfFiniteUNSurjectivityColumnTransitionSquare (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The intrinsic `X₁` change-of-group Tate deflation of the faithful `\UN` column

Mirror of the whole-group `surjColumnX₁Transition`
(`CFT/ClassFormations/SurjectivityColumnTransitionSquare.lean`) for the LEFT term
`(unSurjColumn A A'' j U).X₁ = unResidualRep A A'' j U` (`unSurjColumn_X₁`), the
faithful residual `A'(U) = ker(N_U j)` seen *inside* `\UN_U(A)`.

Unlike the whole-group column (whose `X₁` carries the trivial `G/U`-action), the
faithful `X₁` carries the genuinely nontrivial residual `G/U`-action, so its
change-of-group transition is the honest modified deflation
`restrictedDeflationTransition` — NOT `trivialLayerTateTransition`.

The residual `A'(U) = unResidualA' A A'' j U` is a nested submodule
`Submodule k (layerUniversalNorms A U)`; to feed it to
`restrictedDeflationTransition` (which consumes a `Submodule k (Rep.quotientToInvariants A U)`) we
flatten it into `unResidualFixed A A'' j U ⊆ A^U`
(`UNFlexibleFamilyResidual.lean`, already equipped with `unResidualFixed_invt`),
then conjugate by the packaging iso `unSurjColumnX₁PkgIso`. -/

/-- The `le_comap` (`∀ g`) form of the residual `G/U`-invariance of the flattened
faithful residual `A'(U) ⊆ A^U`, extracted from `unResidualFixed_invt`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ A^U` is a `G/U`-submodule)
theorem unResidualFixed_le_comap (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    ∀ g, unResidualFixed A A'' j U ≤
      (unResidualFixed A A'' j U).comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g) :=
  (Rep.quotientToInvariants A U.toSubgroup).ρ.mem_invtSubmodule.mp (unResidualFixed_invt A A'' j U)

/-- **`Norm_{U/V}(A'(V)) ⊆ A'(U)`** for `V ≤ U`, on the flattened faithful
residual `A'(U) ⊆ A^U` (the A-side of `unResidualSub_transition_le`).  The norm
transition `N_{U/V}` carries `A'(V)` into `A'(U)`: an element of `A'(V)` is a
per-layer universal norm (`layerUniversalNorms_transition_le`) killed by `j`, and
its `N_{U/V}`-image `∑_σ σ·(-)` is again killed by `j` because `j` is
equivariant. -/
-- blueprint.tex cf:flexibility (`Norm_{U/V}(A'(V)) ⊆ A'(U)` on `A^U`)
theorem unResidualFixed_transition_le (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (unResidualFixed A A'' j V).map (layerNormTransition (A := A) h)
      ≤ unResidualFixed A A'' j U := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  rw [Submodule.mem_comap]
  obtain ⟨hvN, hvj⟩ := mem_unResidualFixed.mp hv
  refine mem_unResidualFixed.mpr ⟨?_, ?_⟩
  · exact layerUniversalNorms_transition_le h (Submodule.mem_map_of_mem hvN)
  · rw [layerNormTransition_coe_sum, map_sum]
    apply Finset.sum_eq_zero
    intro s _
    rw [Rep.hom_comm_apply, hvj, map_zero]

/-- **The residual `A'(U) ⊆ A^U` as a `G/U`-subrepresentation** (on the flattened
faithful residual).  The submodule `unResidualFixed A A'' j U ⊆ A^U` carrying the
restricted residual `G/U`-action; the ambient home on which
`restrictedDeflationTransition` acts. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ A^U` as a `G/U`-module)
@[reducible] noncomputable def unResidualAmbientRep (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (unResidualFixed A A'' j U)
    (unResidualFixed_le_comap A A'' j U)

/-- **Packaging iso** on the faithful `X₁` layer: the nested residual
`unResidualRep A A'' j U = A'(U) ⊆ \UN_U(A)` is identified, as a
`G/U`-representation, with its ambient flattening
`unResidualAmbientRep A A'' j U = A'(U) ⊆ A^U`, via the carrier equivalence
`Submodule.equivMapOfInjective (layerUniversalNorms A U).subtype`.  Both actions
are the restriction of the residual `G/U`-action on `A^U`, so on underlying
`A^U`-values the map is the identity and equivariance is immediate. -/
-- blueprint.tex cf:tate-les-lc(i) (`X₁` layer repackaging iso, nontrivial action)
@[implicit_reducible]
noncomputable def unSurjColumnX₁PkgIso (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    unResidualRep A A'' j U ≅ unResidualAmbientRep A A'' j U :=
  Rep.mkIso <| Representation.Equiv.mk
    (Submodule.equivMapOfInjective (layerUniversalNorms A U).subtype
      (Submodule.injective_subtype _) (unResidualA' A A'' j U)) <| by
    intro g
    refine LinearMap.ext fun x => ?_
    apply Subtype.ext
    rfl

/-- **The intrinsic `X₁` change-of-group Tate deflation of the faithful `\UN`
column** (`\label{cf:tate-les-lc}`(i)).  Completely analogous to the whole-group
`surjColumnX₁Transition`, but on the LEFT term
`(unSurjColumn A A'' j U).X₁ = unResidualRep A A'' j U` carrying the *nontrivial*
residual `G/U`-action:

  `Θᵐ((unSurjColumn A A'' j V).X₁) ⟶ Θᵐ((unSurjColumn A A'' j U).X₁)`,  `m ≤ -1`.

This is the *genuine* modified-deflation `restrictedDeflationTransition` on the
ambient residual submodule `A'(V) ⊆ A'(U) ⊆ A^U` (`unResidualFixed`, invariance
`unResidualFixed_le_comap`, norm-transition compatibility
`unResidualFixed_transition_le`), conjugated by the packaging isos
`unSurjColumnX₁PkgIso`.  It is the honest intrinsic deflation, NOT a transport of
`unResidualFamily.transition` (which would make the target square a wrapper). -/
-- blueprint.tex cf:tate-les-lc(i) (intrinsic `X₁` change-of-group Tate deflation, faithful)
@[implicit_reducible]
noncomputable def unSurjColumnX₁Transition (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (m : ℤ) (hm : m ≤ -1) :
    (tateCohomologyFunctor m).obj ((unSurjColumn A A'' j V).X₁) ⟶
      (tateCohomologyFunctor m).obj ((unSurjColumn A A'' j U).X₁) :=
  (tateCohomologyFunctor m).map (unSurjColumnX₁PkgIso A A'' j V).hom
    ≫ restrictedDeflationTransition h (unResidualFixed A A'' j V) (unResidualFixed A A'' j U)
        (unResidualFixed_le_comap A A'' j V) (unResidualFixed_le_comap A A'' j U)
        (unResidualFixed_transition_le A A'' j h) m hm
    ≫ (tateCohomologyFunctor m).map (unSurjColumnX₁PkgIso A A'' j U).inv

/-- **Underlying value of the composite faithful→ambient iso**
`unSurjColumnResidualLayerRepIso ≪≫ unSurjColumnX₁PkgIso`.  For
`w ∈ unResidualRepFaithful`, the composite sends `w` (in `A'(U) ⊆ (A')^U`) to the
ambient residual element `i(w) ∈ A'(U) ⊆ A^U`, whose underlying `A^U`-value is
`(fixedRepMap i) w`.  The layer iso value is `unSurjColumnResidualLayerRepIso_hom_coe`;
the packaging iso `unSurjColumnX₁PkgIso` is the identity on underlying `A^U`-vectors
(`Submodule.coe_equivMapOfInjective_apply`). -/
-- blueprint.tex cf:tate-les-lc(i) (composite faithful→ambient iso is `fixedRepMap i` on values)
theorem unResidualLayerPkgIso_hom_coe (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G)
    (w : unResidualRepFaithful A' A A'' i j U) :
    (((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U ≪≫
        unSurjColumnX₁PkgIso A A'' j U).hom.hom w).1 : Rep.quotientToInvariants A U.toSubgroup)
      = (fixedRepMap A' A i U.toSubgroup).hom (w.1 : Rep.quotientToInvariants A' U.toSubgroup) := by
  rw [← unSurjColumnResidualLayerRepIso_hom_coe A' A A'' i j hij hexact hmono U w]
  rfl

/-- **Target square** (`\label{cf:tate-les-lc}`(i)), the faithful analogue of
`surjColumnResidualLayerIso_transition_square`.  For `V ≤ U` open normal and
degree `m ≤ -1`, the intrinsic `unSurjColumnX₁Transition` agrees, through the
target layer isos `unSurjColumnResidualLayerIso`, with the faithful
residual-family transition `(unResidualFamily …).transition`:

      Θᵐ(X₁_V) --unSurjColumnX₁Transition--> Θᵐ(X₁_U)
          |layerIso_V.hom                       |layerIso_U.hom
      Θᵐ(residualRep V) --residual.transition--> Θᵐ(residualRep U)

Both verticals are transports of a `restrictedDeflationTransition`; the engine is
`restrictedDeflationTransition_naturality` for the equivariant fixed-layer
residual iso underlying `unSurjColumnResidualLayerRepIso` (intertwining hypothesis
from `unSurjColumnResidualLayerRepIso_norm_transition`), followed by
functoriality of `tateCohomologyFunctor m` and the packaging-iso cancellations.
The proof is deferred to the child
`class-formations-2-flexfamily-hyp-3-3-2-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(i) (target square: X₁Transition vs unResidualFamily.transition)
-- Long proof (≈98 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  The mathematics is one application of the general law
--   `restrictedDeflationTransition_naturality` (the intertwining input `hφ` is three rewrites
--   with the value lemmas `unResidualLayerPkgIso_hom_coe`/`restrictedNormTransition_coe`),
--   followed by iso cancellation.  About half the lines restate the eight-argument
--   `restrictedDeflationTransition h S_V S_U …` terms and the typed `set`s that pin the
--   intermediate object `unResidualRep` (so the assembly `rw`s match syntactically).
-- * General lemma to extract, or a construction to fix?  The general law is already extracted
--   (`RestrictedDeflationTransition.lean`); what remains is specific to the two packaging
--   isos.  The verbosity is the cost of `restrictedDeflationTransition` taking its submodules
--   and their invariance/compatibility proofs as explicit arguments; bundling them (as
--   `UNFlexibleFamily.transition` does) would shorten the statements, not the argument.
-- * Suboptimal or circular?  Neither: the law it consumes lives in an earlier module and does
--   not mention this square.
theorem unSurjColumnResidualLayerIso_transition_square (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (m : ℤ) (hm : m ≤ -1) :
    unSurjColumnX₁Transition A A'' j h m hm
        ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U m).hom
      = (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono V m).hom
        ≫ (unResidualFamily A' A A'' i j hij).transition h m hm := by
  classical
  -- Shorthands for the layer isos (the Tate functor is *not* abstracted: it lives
  -- over the two distinct quotient groups `G/V` and `G/U`).
  set RV := unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V with hRV
  -- Ascribe `RU`'s codomain as `unResidualRep` (defeq to `(unSurjColumn …).X₁` by
  -- `unSurjColumn_X₁`, `rfl`) so the composite `PU.inv ≫ RU.inv` shares the
  -- intermediate object `unResidualRep` syntactically with `eU` below, letting the
  -- assembly `rw`s fire without the `X₁`/`unResidualRep` motive mismatch.
  set RU : unResidualRepFaithful A' A A'' i j U ≅ unResidualRep A A'' j U :=
    unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U with hRU
  set PV := unSurjColumnX₁PkgIso A A'' j V with hPV
  set PU := unSurjColumnX₁PkgIso A A'' j U with hPU
  -- The composite faithful→ambient isos `ψ = RepIso ≪≫ PkgIso` (explicitly typed so the
  -- `X₁ = unResidualRep` defeq is discharged once, up front).
  set psiV : Rep.subrepresentation (A'.quotientToInvariants V.toSubgroup)
        (unResidualSub A' A A'' i j V)
        (unResidualSub_le_comap A' A A'' i j V)
      ≅ Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (unResidualFixed A A'' j V)
        (unResidualFixed_le_comap A A'' j V) :=
    RV ≪≫ PV with hpsiV
  set psiU : Rep.subrepresentation (A'.quotientToInvariants U.toSubgroup)
        (unResidualSub A' A A'' i j U)
        (unResidualSub_le_comap A' A A'' i j U)
      ≅ Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (unResidualFixed A A'' j U)
        (unResidualFixed_le_comap A A'' j U) :=
    RU ≪≫ PU with hpsiU
  -- The coefficient intertwining hypothesis for `restrictedDeflationTransition_naturality`:
  -- on underlying `Rep.quotientToInvariants` values `ψ` acts by `fixedRepMap i`, so it commutes
  -- with the two restricted norm transitions.
  have hφ : ∀ x, psiU.hom.hom
        (restrictedNormTransition h (unResidualSub A' A A'' i j V)
          (unResidualSub A' A A'' i j U) (unResidualSub_le_comap A' A A'' i j V)
          (unResidualSub_le_comap A' A A'' i j U) (unResidualSub_transition_le A' A A'' i j h) x)
      = restrictedNormTransition h (unResidualFixed A A'' j V) (unResidualFixed A A'' j U)
          (unResidualFixed_le_comap A A'' j V) (unResidualFixed_le_comap A A'' j U)
          (unResidualFixed_transition_le A A'' j h) (psiV.hom.hom x) := by
    intro x
    apply Subtype.ext
    rw [hpsiU, hpsiV, hRU, hPU, hRV, hPV, unResidualLayerPkgIso_hom_coe,
      restrictedNormTransition_coe, restrictedNormTransition_coe, unResidualLayerPkgIso_hom_coe]
    apply Subtype.ext
    exact fixedRepMap_layerNormTransition A' A i h (x.1 : Rep.quotientToInvariants A' V.toSubgroup)
  -- Naturality of `restrictedDeflationTransition` under the equivariant iso `ψ`, with
  -- source the A'-side residual (`unResidualSub`) and target the A-side flattening
  -- (`unResidualFixed`).
  have nat := restrictedDeflationTransition_naturality (A := A') (A' := A) h
    (unResidualSub_le_comap A' A A'' i j V) (unResidualSub_le_comap A' A A'' i j U)
    (unResidualFixed_le_comap A A'' j V) (unResidualFixed_le_comap A A'' j U)
    (unResidualSub_transition_le A' A A'' i j h) (unResidualFixed_transition_le A A'' j h)
    psiV psiU hφ m hm
  -- Split the two composite isos into their `Tate.map`-factors (over `G/U`, `G/V`).
  have eU : (tateCohomologyFunctor m).map PU.inv
        ≫ (tateCohomologyFunctor m).map RU.inv
      = (tateCohomologyFunctor m).map psiU.inv := by
    rw [hpsiU, Iso.trans_inv, Functor.map_comp]
  have eVinv : (tateCohomologyFunctor m).map psiV.inv
      = (tateCohomologyFunctor m).map PV.inv
        ≫ (tateCohomologyFunctor m).map RV.inv := by
    rw [hpsiV, Iso.trans_inv, Functor.map_comp]
  -- The central square, obtained from `nat` by iso cancellation on the composite isos.
  have tail : (restrictedDeflationTransition h (unResidualFixed A A'' j V)
        (unResidualFixed A A'' j U) (unResidualFixed_le_comap A A'' j V)
        (unResidualFixed_le_comap A A'' j U) (unResidualFixed_transition_le A A'' j h) m hm)
        ≫ (tateCohomologyFunctor m).map psiU.inv
      = (tateCohomologyFunctor m).map psiV.inv
        ≫ restrictedDeflationTransition h (unResidualSub A' A A'' i j V)
            (unResidualSub A' A A'' i j U) (unResidualSub_le_comap A' A A'' i j V)
            (unResidualSub_le_comap A' A A'' i j U) (unResidualSub_transition_le A' A A'' i j h)
            m hm := by
    have h2 := nat
    rw [← Functor.mapIso_hom, ← Functor.mapIso_hom] at h2
    rw [← Functor.mapIso_inv, ← Functor.mapIso_inv, Iso.comp_inv_eq, Category.assoc, ← h2,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- Mechanical assembly, stated with the intermediate object written freshly as
  -- `unResidualRep` (via the ascribed `RU`), so the `rw`s below match without
  -- tripping the `X₁ = unResidualRep` motive quirk.  Fold `Θ(PkgU).inv ≫
  -- Θ(RepIsoU).inv` into `Θ(ψU).inv` (`eU`); apply the central square `tail`;
  -- split `Θ(ψV).inv` via `eVinv`; cancel `Θ(PkgV).hom ≫ Θ(PkgV).inv = 𝟙`.
  have main : (tateCohomologyFunctor m).map PV.hom
        ≫ restrictedDeflationTransition h (unResidualFixed A A'' j V)
            (unResidualFixed A A'' j U) (unResidualFixed_le_comap A A'' j V)
            (unResidualFixed_le_comap A A'' j U) (unResidualFixed_transition_le A A'' j h) m hm
        ≫ (tateCohomologyFunctor m).map PU.inv
        ≫ (tateCohomologyFunctor m).map RU.inv
      = (tateCohomologyFunctor m).map RV.inv
        ≫ restrictedDeflationTransition h (unResidualSub A' A A'' i j V)
            (unResidualSub A' A A'' i j U) (unResidualSub_le_comap A' A A'' i j V)
            (unResidualSub_le_comap A' A A'' i j U) (unResidualSub_transition_le A' A A'' i j h)
            m hm := by
    rw [eU, tail, eVinv, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  -- Discharge the goal: after unfolding the transition/layer-iso definitions and
  -- right-associating, it is `main` up to the `X₁ = unResidualRep` /
  -- `unResidualFamily.sub = unResidualSub` definitional equalities.
  rw [unSurjColumnX₁Transition, unSurjColumnResidualLayerIso, unSurjColumnResidualLayerIso,
    UNFlexibleFamily.transition, Functor.mapIso_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.symm_hom, ← hRV, ← hRU, ← hPV, ← hPU, Category.assoc, Category.assoc]
  exact main

/-! ## The faithful `\UN`-surjectivity SES as a per-position `CompatibleRestrictedSES'`

We package the faithful `\UN`-surjectivity SES
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` (`unSurjColumn_shortExact`) as a
`ClassFieldTheory.CompatibleRestrictedSES'` (`RestrictedDeflationTransition.lean`,
per-position ambient reps), so that the reusable law
`restrictedTateδ_comp_deflationTransition'` produces the change-of-group
δ-naturality middle square.  The three positions live over

* position 1 (sub) over `A`: `unResidualFixed A A'' j ·` (the *flattened* faithful
  residual `A'(·) ⊆ A^·`), with the SES leg transported through the packaging
  isos `unSurjColumnX₁PkgIso`, so its restricted-deflation leg is the intrinsic
  `unSurjColumnX₁Transition`;
* position 2 (middle) over `A`: `layerUniversalNorms A ·` (`= \UN_·(A)`);
* position 3 (quotient) over `A''`: `layerUniversalNorms A'' ·` (`= \UN_·(A'')`),
  matching `(unUnivNormFamily A'').sub`, so its restricted-deflation leg is
  `(unUnivNormFamily A'').transition`.

This is the resolution recorded in the task `notes`: the *single*-ambient
`CompatibleRestrictedSES` cannot host this SES because its quotient term lives
over `A''`, not `A`; the per-position generalization `CompatibleRestrictedSES'`
(prerequisite `class-formations-2-flexfamily-restricted-ses-multiambient`) does. -/

/-- **Underlying `A^V`-value of the packaged position-1 SES leg** `fV/fU`.  The
leg `unSurjColumnX₁PkgIso.inv ≫ unSurjColumn.f` sends `w ∈ A'(U) ⊆ A^U`
(`unResidualFixed`) to the same underlying `A^U`-vector inside `\UN_U(A)`: the
packaging iso `unSurjColumnX₁PkgIso` is the identity on underlying `A^U`-vectors
(`Submodule.coe_equivMapOfInjective_apply`, applied to its inverse) and the
subtype `unSurjColumn.f` is the inclusion. -/
-- blueprint.tex cf:tate-les-lc(i) (position-1 SES leg is the `A^U` inclusion on values)
theorem unSurjColumnPkgF_coe (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G)
    (w : Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (unResidualFixed A A'' j U)
      (unResidualFixed_le_comap A A'' j U)) :
    ((((unSurjColumn A A'' j U).f : unResidualRep A A'' j U ⟶ unLayerRep A U).hom
        ((unSurjColumnX₁PkgIso A A'' j U).inv.hom w)).1
        : Rep.quotientToInvariants A U.toSubgroup)
      = (w.1 : Rep.quotientToInvariants A U.toSubgroup) := by
  -- `pkgIso.inv w` has the same underlying `\UN_U(A)`-value as `w` (inverse of
  -- `equivMapOfInjective`, which is the identity on values), and `Rep.subtype`
  -- is the inclusion into `\UN_U(A) ⊆ A^U`.
  have key : (unSurjColumnX₁PkgIso A A'' j U).hom.hom
      ((unSurjColumnX₁PkgIso A A'' j U).inv.hom w) = w :=
    congrFun (congrArg (fun f : _ ⟶ _ => ((Rep.Hom.hom f) : _ → _))
      (unSurjColumnX₁PkgIso A A'' j U).inv_hom_id) w
  conv_rhs => rw [← key]
  rfl

/-- **`Q`-cohomological triviality of a `G/V`-layer** over the finite subquotient
`Q := quotOfQuot V U = U/V`: `Hⁿ(H, X) = 0` for every subgroup `H ≤ Q` and every
degree `n ≥ 1`.

This is the faithful cohomological-triviality datum that the `\UN`-surjectivity
/ `Q`-invariants right-exactness route genuinely requires.  It is **not** free:
the hypothesis-free right-exactness claim is refuted by a concrete counterexample
(`k = ℤ`, `G = ℤ/2`, `V = ⊥`, `A = ℤ_sign`, `A'' = 0`, giving
`H¹(ℤ/2, ℤ_sign) = ℤ/2 ≠ 0`; see the task
`class-formations-un-residual-source-layer-cohtrivial-reformulate`).  In the
duality application `\label{dual:abstract}` this triviality is supplied for the
universal-norm layers `\UN_V(A) = layerUniversalNorms A V` by divisibility ⇒
`ℤ`-injectivity of the universal norms (blueprint `\label{cf:tate-les-lc-surj}`),
so `Hom_ℤ(-, \UN_V(C))` is exact. -/
-- blueprint.tex cf:tate-les-lc-surj (Q-cohomological triviality of the `\UN` layers, dual:abstract)
def LayerQCohomologicallyTrivial {V U : OpenNormalSubgroup G} (_h : V ≤ U)
    (X : Rep k (G ⧸ V.toSubgroup)) : Prop :=
  ∀ (H : Subgroup (G ⧸ V.toSubgroup)),
      H ≤ TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup →
    ∀ n : ℕ, 0 < n →
      Limits.IsZero (groupCohomology (Rep.res H.subtype X) n)

/-- **Change-of-group transport for a subgroup `H'` of a subgroup `Q ≤ Γ`.**
The restriction of `X` to `H'` seen inside `↥Q` (`Rep.res H'.subtype ∘ Rep.res
Q.subtype`) has the same group cohomology as its restriction to the pushed-down
subgroup `H'.map Q.subtype ≤ Γ`, via the group isomorphism `↥H' ≃* ↥(H'.map
Q.subtype)` (the inclusion `Q.subtype` is injective) and the identity coefficient
iso.  Stated over a fresh finite-free group `Γ` so the compatible-pair defeq is
owned once here (hand-built equiv keeps the `Iso.refl` reduction cheap). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — change-of-group along `↥H' ≃ ↥(H'.map ι)`
noncomputable def groupCohomologyResResMapIso {Γ : Type u} [Group Γ]
    (Q : Subgroup Γ) (X : Rep k Γ) (H' : Subgroup Q) (n : ℕ) :
    groupCohomology (Rep.res H'.subtype (Rep.res Q.subtype X)) n ≅
      groupCohomology (Rep.res (H'.map Q.subtype).subtype X) n :=
  let e : ↥H' ≃* ↥(H'.map Q.subtype) :=
    { toFun := fun g => ⟨(g.1 : Γ), Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩
      invFun := fun y => ⟨⟨y.1, Subgroup.map_subtype_le H' y.2⟩, by
        obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
        have hx' : x = ⟨y.1, Subgroup.map_subtype_le H' y.2⟩ := Subtype.ext hxy
        rwa [hx'] at hx⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => rfl }
  TateCohomology.groupCohomologyIsoOfCompatiblePair e
    (Iso.refl (Rep.res H'.subtype (Rep.res Q.subtype X))) n

/-- **Smallness of the `\UN`-layer carrier** `\UN_V(A).V`: it is an iterated
submodule-subtype of `A.V`, so `[Small.{0} A.V]` descends through
`small_of_injective`.  Extracted so the `(unLayerRep A V).V` unfolding defeq is
owned once here (its own elaboration budget). -/
-- blueprint.tex cf:universal-norms (layer carrier is a submodule-subtype of `A^V ⊆ A`)
lemma small_unLayerRep_V (A : Rep k G) (V : OpenNormalSubgroup G) [Small.{0} A.V] :
    Small.{0} (unLayerRep A V).V :=
  small_of_injective (f := fun x : (unLayerRep A V).V => (x.1.1 : A.V))
    (fun _ _ hab => Subtype.ext (Subtype.ext hab))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **Full (Tate) triviality of a `Q`-cohomologically trivial `G/V`-layer** `X`
restricted to the finite subquotient `↥Q` (`Q := quotOfQuot V U = U/V`).  The
positive-degree ordinary vanishing over every subgroup `H' ≤ ↥Q` — obtained by
pushing `H'` down to `H'.map Q.subtype ≤ Q` (`groupCohomologyResResMapIso`) and
applying the layer hypothesis — upgrades to Tate triviality by the general
two-degree criterion `groupCohomology.tateTrivial_of_groupCohomology_vanishing`. -/
-- blueprint.tex triviality:two-degree (Prop. 4.4) — positive vanishing ⇒ Tate triviality over `↥Q`
lemma tateTrivial_res_quotOfQuot_of_layerQCoh {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (X : Rep k (G ⧸ V.toSubgroup)) [Small.{0} X.V]
    [Finite ↥(TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)]
    (hX : LayerQCohomologicallyTrivial h X) :
    groupCohomology.TateTrivial
      (Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype X) := by
  have : Small.{0}
      (Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype X).V :=
    ‹Small.{0} X.V›
  rw [LayerQCohomologicallyTrivial] at hX
  refine groupCohomology.tateTrivial_of_groupCohomology_vanishing _ (fun H' n hn => ?_)
  exact (hX (H'.map _) (Subgroup.map_subtype_le H') n hn).of_iso
    (groupCohomologyResResMapIso _ X H' n)

/- **RETIRED: full-`Γ` `LayerCohomologicallyTrivial` (source-layer triviality).**
The full-`Γ` cohomological-triviality predicate `LayerCohomologicallyTrivial`
(`Hⁿ(H, X) = 0` for *every* `H ≤ Γ = G/V`, `n ≥ 1`) and its two consumers
(`layerQCohomologicallyTrivial_of_layerCohomologicallyTrivial`,
`tateTrivial_of_layerCohomologicallyTrivial`) previously lived here to supply the
source-layer `hTate : groupCohomology.TateTrivial (subrep A₁ V)` datum to the norm-cycle-lift
/ `factor''` chain.  That datum was verified **UN-unsuppliable** (task
`dual-abstract-htate-un-layer-cohtrivial-suppliability`, Outcome 2: divisibility
of the universal norms gives level-compact *surjectivity* but not `Hⁿ(H, ·) = 0`;
concretely `H¹(ℤ/2, ℚ/ℤ) = ℤ/2 ≠ 0` for a divisible module — see blueprint ~6070,
which routes torsion `Hom`-layers through the flexibility lemma, not layer
triviality).

Per the `hTate` flexibility re-route (`dual-abstract-htate-flexibility-reroute`)
these consumers were **retired**: `factor''` no longer routes through the
source-layer norm-cycle lift (it uses the transport-naturality square
`restrictedNormKerLegTransport_normSESδ_square'`, see
`RestrictedDeflationTateZeroCore.lean`), and the norm-cycle lift itself now
consumes the honest degree-`0` (`Θ⁰`) endpoint `NormSurjOnInvariants` supplied by
level-compact *surjectivity* (`restrictedNormCycle_lift_of_normSurj`,
`RestrictedNormCycleLiftSurj.lean`).  The negative-degree source-layer legs go
through the flexibility isomorphism (`unUnivNormFlexibility`,
`UNFlexibilityIso.lean`).  No live declaration carries the full-`Γ`
source-layer-triviality hypothesis any longer.

The genuinely-dischargeable `Q`-scoped `LayerQCohomologicallyTrivial` (on the
`\UN` *layers* `unLayerRep A V`, supplied by divisibility) is retained above, as
are the reusable class-formation two-out-of-three lemmas
(`unResidualRep_cohomologicallyTrivial_of_layers` and its degree-`1` child
below), which remain facts *about* coh-trivial layers rather than the mechanism
by which `dual:abstract` supplies `hTate`. -/

-- blueprint.tex foundations:tate-degree0 (Ĥ¹ ≅ H¹) + inf-res change-of-group to `H ≤ Q`
-- p15-finite-refactor-4: `TateTrivial` now carries `[Finite ↥Q]` (proof-irrelevant),
-- so `Finite ↥Q` may resolve via `[CompactSpace G]` (through `Finite (G⧸V)`) rather
-- than only the `[Fintype ↥Q]` param — hence `[CompactSpace G]` is now referenced
-- by the statement and can no longer be `omit`ted.  The former diamond it caused is
-- gone: `Fintype.ofFinite ↥K` is built off a `Finite ↥K` `Prop`, so proof
-- irrelevance makes the two enumerations defeq regardless of the derivation route.
omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **From full (Tate) triviality of `Y` over `↥Q` back to `H¹(H, Y) = 0` for
`H ≤ Q := quotOfQuot V U`.**  Specialise Tate-triviality to `K := H.subgroupOf
Q`, pass `Ĥ¹(K, ·) ≅ H¹(K, ·)` (`tateCohomologyIsoGroupCohomology`, `NeZero 1`),
and transport along the hand-built `↥H ≃* ↥K` (`H ≤ Q`, so `K = H.subgroupOf Q`
re-presents `H` inside `↥Q`).  `Y` is kept abstract so the compatible-pair defeq
never unfolds the `\UN` source layer. -/
lemma isZero_gc_res_one_of_tateTrivial_res_quotOfQuot
    {V U : OpenNormalSubgroup G} (Y : Rep k (G ⧸ V.toSubgroup))
    [Finite ↥(TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)]
    (H : Subgroup (G ⧸ V.toSubgroup))
    (hHQ : H ≤ TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)
    (hT : groupCohomology.TateTrivial
      (Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype Y)) :
    Limits.IsZero (groupCohomology (Rep.res H.subtype Y) 1) := by
  set Q := TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup with hQdef
  set K := H.subgroupOf Q with hKdef
  -- `letI` (not `haveI`): the `Fintype ↥K` value must stay transparent so it is
  -- defeq to `TateTrivial`'s internal `Fintype.ofFinite ↥K` (an opaque `haveI`
  -- would print as `this` and fail the `of_iso` defeq).
  let : Fintype ↥K := Fintype.ofFinite _
  have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  have hzT := hT K ((1 : ℕ) : ℤ)
  have hzGK : Limits.IsZero
      (groupCohomology (Rep.res K.subtype (Rep.res Q.subtype Y)) 1) :=
    hzT.of_iso (TateCohomology.tateCohomologyIsoGroupCohomology _ 1).symm
  let e : ↥H ≃* ↥K :=
    { toFun := fun hh => ⟨⟨hh.1, hHQ hh.2⟩, hh.2⟩
      invFun := fun kk => ⟨kk.1.1, kk.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let φ : Rep.res e.toMonoidHom (Rep.res K.subtype (Rep.res Q.subtype Y))
      ≅ Rep.res H.subtype Y := Iso.refl _
  exact hzGK.of_iso (TateCohomology.groupCohomologyIsoOfCompatiblePair e φ 1)

/-- **Tate-triviality of the faithful `\UN` source residual layer over `↥Q`.**
Restrict the faithful source SES `0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`
(`unSurjColumn_shortExact`) to `↥Q` (`Rep.resFunctor` is exact) and apply the
general-`k` Tate two-out-of-three `tateTrivial_of_shortExact_mid_right_general`:
from Tate-triviality of the two non-residual layers `\UN_V(A) = .X₂`,
`\UN_V(A'') = .X₃` follows that of `A'(V) = .X₁ = unResidualRep A A'' j V`. -/
-- blueprint.tex cf:tate-les-lc(i) (source SES) + triviality:hom-tensor (Tate 2-of-3)
-- No explicit `[Fintype ↥Q]` binder: `Fintype ↥(quotOfQuot V U)` resolves to the
-- single canonical global instance `instFintypeQuotOfQuotOpenNormal`, so `hT₂`,
-- `hT₃`, the goal, and the two-out-of-three all share one `Fintype`.  An explicit
-- binder would sit beside the global instance and diamond `TateTrivial S.X₂`
-- against `hT₂`, looping `isDefEq` on `Fintype.ofFinite ↥Q` (ELABORATION.md anti-C).
lemma tateTrivial_res_quotOfQuot_unResidual (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (hV : UNNormImageSurjAt A A'' j V)
    (hT₂ : groupCohomology.TateTrivial
      (Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype
        (unLayerRep A V)))
    (hT₃ : groupCohomology.TateTrivial
      (Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype
        (unLayerRep A'' V))) :
    groupCohomology.TateTrivial
      (Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype
        (unResidualRep A A'' j V)) := by
  have hSQ : ((unSurjColumn A A'' j V).map
      (Rep.resFunctor
        (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype)).ShortExact :=
    (unSurjColumn_shortExact A A'' j V hV).map_of_exact
      (Rep.resFunctor (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype)
  -- Own the `X₁/X₂/X₃` object identifications *syntactically* (`@[simps]` `map_X_`
  -- + the `rfl` `unSurjColumn_X_`): feeding the two-out-of-three via unification
  -- would `whnf` `unSurjColumn` (its big zero-condition proof) and loop `isDefEq`.
  have hX₁ : ((unSurjColumn A A'' j V).map
        (Rep.resFunctor (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype)).X₁
      = Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype
        (unResidualRep A A'' j V) := by
    rw [ShortComplex.map_X₁, unSurjColumn_X₁]
  have hX₂ : ((unSurjColumn A A'' j V).map
        (Rep.resFunctor (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype)).X₂
      = Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype
        (unLayerRep A V) := by
    rw [ShortComplex.map_X₂, unSurjColumn_X₂]
  have hX₃ : ((unSurjColumn A A'' j V).map
        (Rep.resFunctor (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype)).X₃
      = Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype
        (unLayerRep A'' V) := by
    rw [ShortComplex.map_X₃, unSurjColumn_X₃]
  have hres : groupCohomology.TateTrivial ((unSurjColumn A A'' j V).map
      (Rep.resFunctor
        (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype)).X₁ := by
    refine groupCohomology.tateTrivial_of_shortExact_mid_right_general hSQ ?_ ?_
    · rw [hX₂]; exact hT₂
    · rw [hX₃]; exact hT₃
  rw [← hX₁]; exact hres

/-- **Degree-`1` slice of the two-out-of-three triviality of the `\UN` source
layer** `A'(V) = ker(N_V j)` over a subgroup `H ≤ Q := quotOfQuot V U`.

This is the genuinely-harder degree-`1` obligation extracted from
`unResidualRep_cohomologicallyTrivial_of_layers`.  Unlike the degrees `n ≥ 2`
(which the two-out-of-three lemma discharges directly from the ordinary
group-cohomology long exact sequence, since *both* neighbouring terms
`Hⁿ⁻¹(H, \UN_V(A''))` and `Hⁿ(H, \UN_V(A))` vanish by the layer hypotheses),
the degree-`1` term `H¹(H, A'(V))` sits between `H⁰(H, \UN_V(A''))` — which is
*not* forced to vanish — and `H¹(H, \UN_V(A)) = 0`.  Its vanishing is deduced
from the full (Tate) cohomological triviality of the two non-residual source
layers via the Tate two-out-of-three over the finite subquotient `↥Q`
(`tateTrivial_of_shortExact_mid_right_general`), then descended back to `H¹`. -/
-- blueprint.tex cf:tate-les-lc-surj (degree-1 slice: H⁰-invariants right-exactness,
-- from dual:abstract divisibility)
lemma unResidualRep_isZero_groupCohomology_one_of_layers (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hV : UNNormImageSurjAt A A'' j V)
    (hA : LayerQCohomologicallyTrivial h (unLayerRep A V))
    (hA'' : LayerQCohomologicallyTrivial h (unLayerRep A'' V))
    (H : Subgroup (G ⧸ V.toSubgroup))
    (hHQ : H ≤ TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)
    [Small.{0} A.V] [Small.{0} A''.V] :
    Limits.IsZero (groupCohomology
      (Rep.res H.subtype (unResidualRep A A'' j V)) 1) := by
  classical
  -- The two non-residual layer carriers are `Small.{0}` (from `[Small.{0} A.V]` /
  -- `[Small.{0} A''.V]`; threaded as `A.V` because the boundary-cone consumers
  -- quantify over `V`, so a `V`-indexed layer-smallness binder is impossible —
  -- see the task notes).  `Fintype ↥(quotOfQuot V U)` resolves to the canonical
  -- global instance `instFintypeQuotOfQuotOpenNormal` (do NOT `set`/`ofFinite` it
  -- — that diamond loops the compatible-pair `whnf`; see ELABORATION.md anti-C).
  have := small_unLayerRep_V A V
  have := small_unLayerRep_V A'' V
  -- Tate-triviality of the two non-residual source layers over `↥Q`.
  have hTate₂ := tateTrivial_res_quotOfQuot_of_layerQCoh h (unLayerRep A V) hA
  have hTate₃ := tateTrivial_res_quotOfQuot_of_layerQCoh h (unLayerRep A'' V) hA''
  -- Two-out-of-three: `A'(V)` is Tate-trivial over `↥Q`; descend to `H¹(H, A'(V)) = 0`.
  have hTateRes := tateTrivial_res_quotOfQuot_unResidual A A'' j hV hTate₂ hTate₃
  exact isZero_gc_res_one_of_tateTrivial_res_quotOfQuot
    (unResidualRep A A'' j V) H hHQ hTateRes

/-- **Two-out-of-three `Q`-cohomological triviality of the faithful `\UN`
source layer** `A'(V) = ker(N_V j) = unResidualRep A A'' j V = (unSurjColumn A A''
j V).X₁`.  Over every subgroup `H ≤ Q := quotOfQuot V U` and every degree
`n ≥ 1`, `Hⁿ(H, A'(V)) = 0`, **deduced** from the `Q`-cohomological triviality
of the two non-residual terms `\UN_V(A) = unLayerRep A V` (`= .X₂`) and
`\UN_V(A'') = unLayerRep A'' V` (`= .X₃`) of the source short exact sequence
`0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0` (`unSurjColumn_shortExact A A'' j V hV`).

**Corrected formulation (Option A).**  The hypothesis-free claim is FALSE (see
`LayerQCohomologicallyTrivial` and the counterexample in the task
`class-formations-un-residual-source-layer-cohtrivial-reformulate`); the layer
triviality hypotheses `hA`, `hA''` are the genuine class-formation input, in the
`dual:abstract` application supplied by divisibility of the universal norms
(blueprint `\label{cf:tate-les-lc-surj}`).

**Proof.**  Restrict the source SES to `H` (`ShortExact.map_of_exact` for the
exact functor `Rep.resFunctor H.subtype`) and run the ordinary group-cohomology
long exact sequence.  For `n = m + 1`:
* `m ≥ 1` (i.e. `n ≥ 2`): `Hⁿ(H, A'(V))` sits between `Hᵐ(H, \UN_V(A'')) = 0`
  (`hA''`, `m ≥ 1`) and `Hⁿ(H, \UN_V(A)) = 0` (`hA`), so it vanishes by
  exactness (`mapShortComplex₁_exact`).
* `m = 0` (i.e. `n = 1`): deferred to
  `unResidualRep_isZero_groupCohomology_one_of_layers` (the `H⁰`-invariants
  right-exactness slice). -/
-- blueprint.tex cf:tate-les-lc(i) (reusable two-out-of-three triviality of `A'(V)`,
-- via dual:abstract)
lemma unResidualRep_cohomologicallyTrivial_of_layers (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hV : UNNormImageSurjAt A A'' j V)
    (hA : LayerQCohomologicallyTrivial h (unLayerRep A V))
    (hA'' : LayerQCohomologicallyTrivial h (unLayerRep A'' V))
    (H : Subgroup (G ⧸ V.toSubgroup))
    (hHQ : H ≤ TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)
    (n : ℕ) (hn : 0 < n) [Small.{0} A.V] [Small.{0} A''.V] :
    Limits.IsZero (groupCohomology
      (Rep.res H.subtype (unResidualRep A A'' j V)) n) := by
  -- Restrict the faithful source SES `0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`
  -- to the subgroup `H` (`Rep.resFunctor H.subtype` is exact).
  have hSH : ((unSurjColumn A A'' j V).map (Rep.resFunctor H.subtype)).ShortExact :=
    (unSurjColumn_shortExact A A'' j V hV).map_of_exact (Rep.resFunctor H.subtype)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · -- `n = 1`: the `H⁰`-invariants right-exactness slice (deferred).
    subst hm0
    exact unResidualRep_isZero_groupCohomology_one_of_layers A A'' j h hV hA hA'' H hHQ
  · -- `n = m + 1 ≥ 2`: LES sandwich, both neighbours vanish.
    -- `mapShortComplex₁ hSH` is `Hᵐ(res X₃) →δ Hᵐ⁺¹(res X₁) → Hᵐ⁺¹(res X₂)`,
    -- exact at its `.X₂ = Hᵐ⁺¹(res X₁) = Hⁿ(H, A'(V))`.
    have hex := groupCohomology.mapShortComplex₁_exact hSH (i := m) (j := m + 1) rfl
    rw [LayerQCohomologicallyTrivial] at hA hA''
    refine hex.isZero_X₂ ?_ ?_
    · -- incoming δ from `Hᵐ(H, \UN_V(A'')) = 0` (`hA''`, `m ≥ 1`).
      exact (hA'' H hHQ m hmpos).eq_zero_of_src _
    · -- outgoing map into `Hᵐ⁺¹(H, \UN_V(A)) = 0` (`hA`).
      exact (hA H hHQ (m + 1) (Nat.succ_pos m)).eq_zero_of_tgt _

/-- **`H¹(Q, A'(V))`-vanishing of the faithful `\UN`-surjectivity source layer**
(`Q := quotOfQuot V U = U/V`).  The source layer `A'(V) = ker(N_V j) ⊆ \UN_V(A)`
(`(unSurjColumn A A'' j V).X₁ = unResidualRep A A'' j V`) restricted to the finite
subquotient `Q` has vanishing first group cohomology.

**Corrected formulation (Option A).**  The hypothesis-free claim is FALSE (see
`LayerQCohomologicallyTrivial` and the counterexample recorded in the task
`class-formations-un-residual-source-layer-cohtrivial-reformulate`).  We
therefore CARRY the genuine `Q`-cohomological-triviality of the two non-residual
layers `\UN_V(A) = unLayerRep A V` (`= (unSurjColumn A A'' j V).X₂`) and
`\UN_V(A'') = unLayerRep A'' V` (`= .X₃`) of the source SES
`0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`.  From these the residual source layer
`A'(V)` is `Q`-cohomologically trivial by the two-out-of-three property of the
group-cohomology long exact sequence (the reusable lemma
`class-formations-un-residual-source-layer-cohtrivial`), so `H¹(Q, A'(V)) = 0`.
The proof is deferred to `class-formations-2-flexfamily-hyp-...-1-1-1-1`, which
specialises that two-out-of-three lemma to `H := Q`, `n := 1`. -/
-- blueprint.tex cf:tate-les-lc(i) (`H¹(Q, A'(V)) = 0`, class-formation triviality via
-- dual:abstract)
lemma unResidualQ_h1_isZero (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hV : UNNormImageSurjAt A A'' j V)
    (hA : LayerQCohomologicallyTrivial h (unLayerRep A V))
    (hA'' : LayerQCohomologicallyTrivial h (unLayerRep A'' V))
    [Small.{0} A.V] [Small.{0} A''.V] :
    Limits.IsZero (groupCohomology
      (Rep.res (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup).subtype
        (unSurjColumn A A'' j V).X₁) 1) :=
  -- `(unSurjColumn A A'' j V).X₁ = unResidualRep A A'' j V` (`unSurjColumn_X₁`, rfl),
  -- so specialise the reusable two-out-of-three triviality lemma to
  -- `H := Q := quotOfQuot V U` (`H ≤ Q` by `le_refl`) and `n := 1`, feeding the
  -- carried `Q`-cohomological-triviality hypotheses `hA`, `hA''` of the two
  -- non-residual source layers.
  unResidualRep_cohomologicallyTrivial_of_layers A A'' j h hV hA hA''
    (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup) le_rfl 1 one_pos

/-- **`Q`-invariants short-exactness of the faithful `\UN`-surjectivity source SES**
(`Q := quotOfQuot V U = U/V`), the class-formation cohomological-triviality input
recorded as the `shortExactVQ` datum of `unSurjColumnCompatibleRestrictedSES`.
`Rep.quotientToInvariantsFunctor Q` is only LEFT exact over a general `CommRing`,
so surjectivity of `(gV)^Q` is an `H¹(Q, A'(V))`-type obstruction; in the faithful
`\UN` application the source layer `A'(V) = ker(N_V j)` is `Q`-cohomologically
trivial (the class-formation axioms force `H¹(Q, ·) = 0` on the source layers), so
the `Q`-invariants sequence *is* short exact.

**Machine-checked reduction.**  Two of the three `ShortExact` components are
discharged here from the general left-exactness of `A ↦ A^Q`
(`quotientToInvariantsFunctor_map_exact` for middle exactness and
`quotientToInvariantsFunctor_map_mono_f` for mono of `(fV)^Q`), applied to the
faithful source SES `unSurjColumn_shortExact A A'' j V hV`.  The only remaining
obligation is the genuine right-exactness input `epi ((·)^Q).g`, i.e. surjectivity
of `(gV)^Q`, which is the `H¹(Q, A'(V))`-vanishing content; it is isolated as
`unSurjColumn_shortExactQ_epi_g` and deferred to the follow-up child
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-3-1-1-1`. -/
-- blueprint.tex cf:tate-les-lc(i) (right-exactness `epi (gV)^Q`, the `H¹(Q,A'(V))` input)
-- Machine-checked reduction available: right-exactness of the `Q`-invariants
-- sequence is `epi_invariantsMidMap_of_h1_isZero`
-- (`RelativeTNDimShift.lean`, landed this session) applied to the source SES
-- `unSurjColumn_shortExact` and the `H¹(Q, A'(V))`-vanishing input
-- `unResidualQ_h1_isZero`.  Concretely the cokernel of the `Q`-invariants middle
-- map injects into `H¹(Q, A'(V))` (`invariantsCokernelToH1`); with the latter
-- zero the cokernel is a subsingleton, so `(gV)^Q` is surjective, i.e. epi.
--
-- BLOCKED (universe): `groupCohomology` forces the module universe of its
-- coefficient rep to equal the ring universe, but this statement is
-- universe-polymorphic in the module universe of `A A''`
-- (`unSurjColumn_shortExactQ_epi_g.{u₁, u₂}`, module universe `u₂` free), while
-- `unResidualQ_h1_isZero.{u₁}` is monouniverse.  Feeding it would require
-- `u₂ = u₁`, which the polymorphic statement does not provide, so the reduction
-- `exact` does not type-check (it either universe-mismatches or loops in
-- `isDefEq` trying to solve `u₂ := u₁` through the huge layer terms).  The fix is
-- to monomorphize the statement to `Rep.{u₁}` (module = ring universe, the actual
-- convention of the whole development): task
-- `class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-3-1-1-1-2`.  Once
-- monomorphized, discharge via `epi_invariantsMidMap_of_h1_isZero … hSE
-- (unResidualQ_h1_isZero …)`.
-- Module universe monomorphized to the ring/group universe `u` (`A A'' : Rep.{u} k G`),
-- the convention of the whole class-field-theory development: `groupCohomology`
-- forces its coefficient rep's module universe to equal the ring universe, so the
-- `H¹(Q, A'(V))`-vanishing input `unResidualQ_h1_isZero` (monouniverse) can only be
-- fed when the module universe here is `u`.  Mathematically vacuous (same claim,
-- restricted to the used universe).  Task
-- `class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-3-1-1-1-2`.
lemma unSurjColumn_shortExactQ_epi_g (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hV : UNNormImageSurjAt A A'' j V)
    (hA : LayerQCohomologicallyTrivial h (unLayerRep A V))
    (hA'' : LayerQCohomologicallyTrivial h (unLayerRep A'' V))
    [Small.{0} A.V] [Small.{0} A''.V] :
    Epi ((unSurjColumn A A'' j V).map
      (Rep.quotientToInvariantsFunctor (k := k)
        (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup))).g :=
  -- Machine-checked reduction: the `Q`-invariants right-exactness is the honest
  -- invariants-cohomology input `epi_invariantsMidMap_of_h1_isZero`
  -- (`RelativeTNDimShift.lean`) applied to the faithful source SES
  -- `unSurjColumn_shortExact` and the (now hypothesis-carrying)
  -- `H¹(Q, A'(V))`-vanishing input `unResidualQ_h1_isZero`.
  epi_invariantsMidMap_of_h1_isZero
    (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)
    (unSurjColumn_shortExact A A'' j V hV)
    (unResidualQ_h1_isZero A A'' j h hV hA hA'')

/-- **`Q`-invariants short-exactness of the faithful `\UN`-surjectivity source SES**
(`Q := quotOfQuot V U = U/V`), the class-formation cohomological-triviality input
recorded as the `shortExactVQ` datum of `unSurjColumnCompatibleRestrictedSES`.
Assembled by the machine-checked reduction: left-exactness of `A ↦ A^Q` supplies
mono of `(fV)^Q` and middle exactness, and `unSurjColumn_shortExactQ_epi_g`
supplies right-exactness. -/
-- blueprint.tex cf:tate-les-lc(i) (Q-invariants short-exactness of the `\UN` source SES)
lemma unSurjColumn_shortExactQ (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hV : UNNormImageSurjAt A A'' j V)
    (hA : LayerQCohomologicallyTrivial h (unLayerRep A V))
    (hA'' : LayerQCohomologicallyTrivial h (unLayerRep A'' V))
    [Small.{0} A.V] [Small.{0} A''.V] :
    ((unSurjColumn A A'' j V).map
      (Rep.quotientToInvariantsFunctor (k := k)
        (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup))).ShortExact := by
  have hS := unSurjColumn_shortExact A A'' j V hV
  exact
    { exact := quotientToInvariantsFunctor_map_exact hS
        (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)
      mono_f := quotientToInvariantsFunctor_map_mono_f hS
        (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)
      epi_g := unSurjColumn_shortExactQ_epi_g A A'' j h hV hA hA'' }

/-- **The faithful `\UN`-surjectivity SES packaged as a `CompatibleRestrictedSES'`**
(`\label{cf:tate-les-lc}`(i)).  For `V ≤ U` open normal with `UNNormImageSurjAt`
at both layers, the faithful SES `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`
(`unSurjColumn_shortExact`) becomes a per-position compatible restricted SES with
ambient reps `A₁ = A₂ = A`, `A₃ = A''`:

* position 1 over `A`: `unResidualFixed A A'' j ·` (flattened residual `A'(·) ⊆ A^·`);
* position 2 over `A`: `layerUniversalNorms A ·` (`= \UN_·(A)`);
* position 3 over `A''`: `layerUniversalNorms A'' ·` (`= \UN_·(A'')`).

The SES legs `fV/gV`, `fU/gU` are `unSurjColumn_shortExact` at each layer, with the
position-1 term transported through `unSurjColumnX₁PkgIso` (flattening the nested
residual so the term is literally the `A^·`-subrepresentation).  The
restricted-deflation legs are then the intrinsic transitions consumed by the
middle square: `unSurjColumnX₁Transition` on position 1 and
`(unUnivNormFamily A'').transition` on position 3.  Every field is the genuine
faithful SES — no proxy or stub. -/
-- blueprint.tex cf:tate-les-lc(i) (packaging of the faithful `\UN` SES as CompatibleRestrictedSES')
@[implicit_reducible]
noncomputable def unSurjColumnCompatibleRestrictedSES (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    [Finite ↥(TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)]
    (hV : UNNormImageSurjAt A A'' j V) (hU : UNNormImageSurjAt A A'' j U) :
    CompatibleRestrictedSES' (A₁ := A) (A₂ := A) (A₃ := A'') h where
  SV₁ := unResidualFixed A A'' j V
  SV₂ := layerUniversalNorms A V
  SV₃ := layerUniversalNorms A'' V
  SU₁ := unResidualFixed A A'' j U
  SU₂ := layerUniversalNorms A U
  SU₃ := layerUniversalNorms A'' U
  hV₁ := unResidualFixed_le_comap A A'' j V
  hV₂ := layerUniversalNorms_le_comap A V
  hV₃ := layerUniversalNorms_le_comap A'' V
  hU₁ := unResidualFixed_le_comap A A'' j U
  hU₂ := layerUniversalNorms_le_comap A U
  hU₃ := layerUniversalNorms_le_comap A'' U
  hcompat₁ := unResidualFixed_transition_le A A'' j h
  hcompat₂ := layerUniversalNorms_transition_le h
  hcompat₃ := layerUniversalNorms_transition_le h
  fV := (unSurjColumnX₁PkgIso A A'' j V).inv
    ≫ ((unSurjColumn A A'' j V).f : unResidualRep A A'' j V ⟶ unLayerRep A V)
  gV := (unSurjColumn A A'' j V).g
  zeroV :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => (unSurjColumnX₁PkgIso A A'' j V).inv ≫ m)
          (unSurjColumn A A'' j V).zero).trans (Limits.comp_zero))
  shortExactV := by
    refine ShortComplex.shortExact_of_iso ?_ (unSurjColumn_shortExact A A'' j V hV)
    exact ShortComplex.isoMk (unSurjColumnX₁PkgIso A A'' j V) (Iso.refl _) (Iso.refl _)
  -- NOTE (Option A): the former `shortExactVQ` field has been removed from
  -- `CompatibleRestrictedSES'` (see `RestrictedDeflationTransition.lean`); the
  -- `Q`-invariants short-exactness is now supplied only at the degree-0 seam,
  -- where the coh-triviality hypothesis is in force.  The transport that used to
  -- fill this field is available as `unSurjColumnShortExactVQ` below (carrying the
  -- `LayerQCohomologicallyTrivial` hypotheses), to be fed to the seam machinery
  -- (`restrictedNormSnakeHomQ''`) as its explicit `hSEQ : D.QShortExact` argument.
  fU := (unSurjColumnX₁PkgIso A A'' j U).inv
    ≫ ((unSurjColumn A A'' j U).f : unResidualRep A A'' j U ⟶ unLayerRep A U)
  gU := (unSurjColumn A A'' j U).g
  zeroU :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => (unSurjColumnX₁PkgIso A A'' j U).inv ≫ m)
          (unSurjColumn A A'' j U).zero).trans (Limits.comp_zero))
  shortExactU := by
    refine ShortComplex.shortExact_of_iso ?_ (unSurjColumn_shortExact A A'' j U hU)
    exact ShortComplex.isoMk (unSurjColumnX₁PkgIso A A'' j U) (Iso.refl _) (Iso.refl _)
  natf := by
    -- On underlying `A^·`-values both legs are `layerNormTransition`: the SES leg
    -- (position 1 → 2) is the `A^·`-inclusion (`unSurjColumnPkgF_coe`) and the
    -- restricted norm transitions are `layerNormTransition` (`restrictedNormTransition_coe`).
    refine LinearMap.ext fun w => ?_
    apply Subtype.ext
    change ((restrictedNormTransition h (layerUniversalNorms A V) (layerUniversalNorms A U)
          (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
          (layerUniversalNorms_transition_le h)
          (((unSurjColumn A A'' j V).f : unResidualRep A A'' j V ⟶ unLayerRep A V).hom
            ((unSurjColumnX₁PkgIso A A'' j V).inv.hom w))).1
        : Rep.quotientToInvariants A U.toSubgroup) = _
    rw [restrictedNormTransition_coe, unSurjColumnPkgF_coe]
    change layerNormTransition (A := A) h (w.1 : Rep.quotientToInvariants A V.toSubgroup)
      = (((unSurjColumn A A'' j U).f : unResidualRep A A'' j U ⟶ unLayerRep A U).hom
          ((unSurjColumnX₁PkgIso A A'' j U).inv.hom
          (restrictedNormTransition h (unResidualFixed A A'' j V) (unResidualFixed A A'' j U)
            (unResidualFixed_le_comap A A'' j V) (unResidualFixed_le_comap A A'' j U)
            (unResidualFixed_transition_le A A'' j h) w))).1
    rw [unSurjColumnPkgF_coe, restrictedNormTransition_coe]
  natg := by
    -- On underlying `A''^·`-values the SES leg (position 2 → 3) is `N_·(j) = fixedRepMap j`
    -- and it commutes with `layerNormTransition` by naturality of `j`
    -- (`fixedRepMap_layerNormTransition`).
    refine LinearMap.ext fun w => ?_
    apply Subtype.ext
    change ((restrictedNormTransition h (layerUniversalNorms A'' V) (layerUniversalNorms A'' U)
          (layerUniversalNorms_le_comap A'' V) (layerUniversalNorms_le_comap A'' U)
          (layerUniversalNorms_transition_le h)
          ((unSurjColumn A A'' j V).g.hom w)).1 : Rep.quotientToInvariants A'' U.toSubgroup) = _
    rw [restrictedNormTransition_coe]
    change layerNormTransition (A := A'') h
        ((fixedRepMap A A'' j V.toSubgroup).hom (w.1 : Rep.quotientToInvariants A V.toSubgroup))
      = (((unSurjColumn A A'' j U).g.hom
          (restrictedNormTransition h (layerUniversalNorms A V) (layerUniversalNorms A U)
            (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
            (layerUniversalNorms_transition_le h) w)).1 : Rep.quotientToInvariants A'' U.toSubgroup)
    rw [show ((unSurjColumn A A'' j U).g.hom
          (restrictedNormTransition h (layerUniversalNorms A V) (layerUniversalNorms A U)
            (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
            (layerUniversalNorms_transition_le h) w)).1
        = (fixedRepMap A A'' j U.toSubgroup).hom
            ((restrictedNormTransition h (layerUniversalNorms A V) (layerUniversalNorms A U)
              (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
              (layerUniversalNorms_transition_le h) w).1 : A.quotientToInvariants U.toSubgroup)
        from rfl,
      restrictedNormTransition_coe]
    exact Subtype.ext
      (fixedRepMap_layerNormTransition A A'' j h (w.1 : A.quotientToInvariants V.toSubgroup)).symm

-- Kept suppression (TechDebt.md Part I §12): `linter.defProp` asks for `theorem`, which changes
-- the `port-source` signature the textual sigdiff compares (precedent: `port-cup-l16-1`,
-- `RestrictedNormSnake.lean`); the proof-valued `def` is kept verbatim.
set_option linter.defProp false in
/-- **The `Q`-invariants short-exactness datum of the faithful `\UN`-surjectivity
SES**, carrying the genuine `Q`-cohomological-triviality hypotheses on the
universal-norm layers (`dual:abstract`).  This is the term that used to fill the
(now removed) `shortExactVQ` field of `CompatibleRestrictedSES'`; it is supplied
as the explicit `hSEQ : D.QShortExact` argument of the degree-0 `Q`-seam
machinery (`restrictedNormSnakeHomQ''` etc.), which is the ONLY place the
coh-triviality hypothesis needs to enter.  Its content is the transport of
`unSurjColumn_shortExactQ` through the packaging iso, exactly as the old field
did, but now hypothesis-carrying rather than derived from the refuted
hypothesis-free claim. -/
-- blueprint.tex cf:tate-les-lc(i) (Q-invariants short-exactness datum, hypothesis-carrying)
noncomputable def unSurjColumnShortExactVQ (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    [Finite ↥(TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)]
    (hV : UNNormImageSurjAt A A'' j V) (hU : UNNormImageSurjAt A A'' j U)
    (hA : LayerQCohomologicallyTrivial h (unLayerRep A V))
    (hA'' : LayerQCohomologicallyTrivial h (unLayerRep A'' V))
    [Small.{0} A.V] [Small.{0} A''.V] :
    (unSurjColumnCompatibleRestrictedSES A A'' j h hV hU).QShortExact := by
  change ((ShortComplex.mk
      (unSurjColumnCompatibleRestrictedSES A A'' j h hV hU).fV
      (unSurjColumnCompatibleRestrictedSES A A'' j h hV hU).gV
      (unSurjColumnCompatibleRestrictedSES A A'' j h hV hU).zeroV).map
    (Rep.quotientToInvariantsFunctor (k := k)
      (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup))).ShortExact
  refine ShortComplex.shortExact_of_iso ?_ (unSurjColumn_shortExactQ A A'' j h hV hA hA'')
  refine (Rep.quotientToInvariantsFunctor (k := k)
      (TateCohomology.quotOfQuot V.toSubgroup U.toSubgroup)).mapShortComplex.mapIso
    (ShortComplex.isoMk (unSurjColumnX₁PkgIso A A'' j V) (Iso.refl _) (Iso.refl _) ?_ ?_)
  · change (unSurjColumnX₁PkgIso A A'' j V).hom
        ≫ ((unSurjColumnX₁PkgIso A A'' j V).inv
          ≫ ((unSurjColumn A A'' j V).f : unResidualRep A A'' j V ⟶ unLayerRep A V))
      = (unSurjColumn A A'' j V).f ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · change 𝟙 _ ≫ (unSurjColumn A A'' j V).g = (unSurjColumn A A'' j V).g ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]

/-! ## The change-of-group δ-naturality middle square of the faithful `\UN` column

The crux of `unSurjColumnδFlex_naturality` (hyp-3-3-2-1): the finite-group Tate
connecting map `unSurjColumnδ = tateδ(unSurjColumn_shortExact)` of the faithful
`\UN`-surjectivity SES `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` commutes with the
cross-group modified-deflation transports on its outer terms:

* on the quotient term `X₃ = \UN_U(A'')` the transport is the source vertical
  `(unUnivNormFamily A'').transition` (the intrinsic Tate deflation, defeq to
  `restrictedDeflationTransition` on `layerUniversalNorms A''`, since
  `(unSurjColumn A A'' j U).X₃ = unLayerRep A'' U = (unUnivNormFamily A'').residualRep U`);
* on the sub-object term `X₁ = A'(U)` the transport is the intrinsic
  `unSurjColumnX₁Transition` (genuine `restrictedDeflationTransition` on the
  flattened residual `unResidualFixed`, conjugated by `unSurjColumnX₁PkgIso`).

This is a genuine **change-of-group** naturality: the SESs at `V` and `U` live in
the DIFFERENT categories `Rep k (G/V)` and `Rep k (G/U)`, so the same-group
`TateCohomology.δ_naturality` does not apply.  The reusable general law
`ClassFieldTheory.restrictedTateδ_comp_deflationTransition`
(`RestrictedDeflationTransition.lean`) discharges exactly this shape once the
`\UN`-surjectivity SES is packaged (through the flattening packaging isos) as a
`ClassFieldTheory.CompatibleRestrictedSES` whose restricted-deflation legs are
`(unUnivNormFamily A'').transition` and `unSurjColumnX₁Transition`; the
construction of that structure and the leg identifications are the (large)
deferred work.  Mirrors the still-open whole-group assembly
`class-formations-2-1-3-1-2-2-1-2-1-3-2`. -/

/-- **The column boundary through the packaging iso.**  At a single layer `W`, the
connecting map `unSurjColumnδ` of the faithful `\UN` column, followed by the Tate image of the
packaging iso `unSurjColumnX₁PkgIso`, is the connecting map of the packaged short exact sequence
`A'(W) ⊆ A^W → \UN_W(A) → \UN_W(A'')` (the position-1 term flattened through the packaging
iso).  This is `TateCohomology.δ_naturality` for the morphism of short complexes
`(pkgIso.hom, 𝟙, 𝟙)`; it is the per-layer input of `unSurjColumnδ_naturality_middle`, stated
for an arbitrary short-exactness proof `hS` so that it applies to the fields
`shortExactV`/`shortExactU` of `unSurjColumnCompatibleRestrictedSES`. -/
-- blueprint.tex cf:tate-les-lc(i) (per-layer δ through the packaging iso)
theorem unSurjColumnδ_comp_pkgIso_hom (A A'' : Rep k G) (j : A ⟶ A'')
    (W : OpenNormalSubgroup G) (hW : UNNormImageSurjAt A A'' j W) (n : ℤ)
    (hS : (ShortComplex.mk ((unSurjColumnX₁PkgIso A A'' j W).inv
        ≫ ((unSurjColumn A A'' j W).f : unResidualRep A A'' j W ⟶ unLayerRep A W))
      (unSurjColumn A A'' j W).g
      ((Category.assoc _ _ _).trans
        ((congrArg (fun m => (unSurjColumnX₁PkgIso A A'' j W).inv ≫ m)
          (unSurjColumn A A'' j W).zero).trans (Limits.comp_zero)))).ShortExact) :
    unSurjColumnδ A A'' j W hW n
        ≫ (tateCohomologyFunctor (n + 1)).map (unSurjColumnX₁PkgIso A A'' j W).hom
      = TateCohomology.δ hS n := by
  let F : unSurjColumn A A'' j W ⟶ ShortComplex.mk ((unSurjColumnX₁PkgIso A A'' j W).inv
        ≫ ((unSurjColumn A A'' j W).f : unResidualRep A A'' j W ⟶ unLayerRep A W))
      (unSurjColumn A A'' j W).g (by rw [Category.assoc, (unSurjColumn A A'' j W).zero,
        Limits.comp_zero]) :=
    { τ₁ := (unSurjColumnX₁PkgIso A A'' j W).hom
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change (unSurjColumnX₁PkgIso A A'' j W).hom
            ≫ ((unSurjColumnX₁PkgIso A A'' j W).inv
              ≫ ((unSurjColumn A A'' j W).f : unResidualRep A A'' j W ⟶ unLayerRep A W))
          = (unSurjColumn A A'' j W).f ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      comm₂₃ := by
        change 𝟙 _ ≫ (unSurjColumn A A'' j W).g = (unSurjColumn A A'' j W).g ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp] }
  have nat := TateCohomology.δ_naturality (unSurjColumn_shortExact A A'' j W hW) hS F n
  rw [show F.τ₃ = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.id_comp] at nat
  exact nat

/-- **Change-of-group δ-naturality middle square of the faithful `\UN` column**
(`\label{cf:tate-les-lc}`(i)).  For `V ≤ U` open normal, `UNNormImageSurjAt` at
both layers, and degrees `n, n+1 ≤ -1`, the finite-layer Tate connecting map
`unSurjColumnδ` commutes with the source modified-deflation transition
`(unUnivNormFamily A'').transition` on `X₃ = \UN_U(A'')` and the intrinsic X₁
transition `unSurjColumnX₁Transition` on `X₁ = A'(U)`:

      Θⁿ(\UN_V A'') --unSurjColumnδ_V--> Θⁿ⁺¹(A'(V))
            |                                 |
   unUnivNormFamily.transition        unSurjColumnX₁Transition
            v                                 v
      Θⁿ(\UN_U A'') --unSurjColumnδ_U--> Θⁿ⁺¹(A'(U))

This is the change-of-group naturality of the finite-group Tate connecting
homomorphism `TateCohomology.δ` with respect to the restricted-deflation
transports across the two DIFFERENT layer categories `Rep k (G/V)`, `Rep k (G/U)`;
it is discharged by the reusable general law
`restrictedTateδ_comp_deflationTransition` applied to the
`CompatibleRestrictedSES` packaging of the faithful `\UN`-surjectivity SES.  The
proof is deferred to the child
`class-formations-2-flexfamily-hyp-3-3-2-1-2-2` (the packaging structure it
consumes is built by `class-formations-2-flexfamily-hyp-3-3-2-1-2-1`). -/
-- blueprint.tex cf:tate-les-lc(i) (change-of-group δ middle square, faithful `\UN` column)
-- Long proof (≈68 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  It was 102 lines; the two per-layer identifications
--   `unSurjColumnδ ≫ Θ(pkgIso.hom) = δ(packaged SES)` were near-identical 22-line blocks and are
--   now the extracted lemma `unSurjColumnδ_comp_pkgIso_hom`.  What remains is the general law
--   `restrictedTateδ_comp_deflationTransition'`, the unfolding `hX1` of
--   `unSurjColumnX₁Transition`, one iso cancellation, and a term-mode reassociation.
-- * General lemma to extract, or a construction to fix?  The reassociation is written in term
--   mode because `rw`-based reassociation trips the `catToReflQuiver`/`moduleCategory`
--   instance mismatch between `unSurjColumnδ` and the `Θ(pkgIso)` legs (see the comment in
--   the proof); a `@[reassoc]` form of the general law would remove most of it.
-- * Suboptimal or circular?  Not circular: the general law lives in
--   `RestrictedDeflationTransition.lean` and the extracted lemma is proved from
--   `TateCohomology.δ_naturality` alone.
theorem unSurjColumnδ_naturality_middle (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hV : UNNormImageSurjAt A A'' j V) (hU : UNNormImageSurjAt A A'' j U)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    (unUnivNormFamily A'').transition h n hn
        ≫ unSurjColumnδ A A'' j U hU n
      = unSurjColumnδ A A'' j V hV n
        ≫ unSurjColumnX₁Transition A A'' j h (n + 1) hn1 := by
  classical
  -- Package the faithful `\UN`-surjectivity SES (hyp-3-3-2-1-2-1) and feed it to the
  -- reusable per-position law.
  let D := unSurjColumnCompatibleRestrictedSES A A'' j h hV hU
  -- The general per-position law, stated directly in the column's own vocabulary (the
  -- position-3 leg is defeq to `(unUnivNormFamily A'').transition`, and the position-1
  -- leg is the middle factor of `unSurjColumnX₁Transition`), so no `restrictedDeflation`
  -- transitions in `D.SV₃`/`D.SV₁` form ever enter the goal.
  have sq : TateCohomology.δ D.shortExactV n
        ≫ restrictedDeflationTransition h (unResidualFixed A A'' j V) (unResidualFixed A A'' j U)
            (unResidualFixed_le_comap A A'' j V) (unResidualFixed_le_comap A A'' j U)
            (unResidualFixed_transition_le A A'' j h) (n + 1) hn1
      = (unUnivNormFamily A'').transition h n hn ≫ TateCohomology.δ D.shortExactU n :=
    restrictedTateδ_comp_deflationTransition' h D n hn hn1
  -- `tateδ D.shortExact{U,V}` = `unSurjColumnδ … ≫ Θ(pkgIso.hom)`, by naturality of `tateδ`
  -- under the packaging-iso `ShortComplex` morphism baked into `D.shortExact{U,V}`.
  have hU_nat : unSurjColumnδ A A'' j U hU n
        ≫ (tateCohomologyFunctor (n + 1)).map
            (unSurjColumnX₁PkgIso A A'' j U).hom
      = TateCohomology.δ D.shortExactU n :=
    unSurjColumnδ_comp_pkgIso_hom A A'' j U hU n D.shortExactU
  have hV_nat : unSurjColumnδ A A'' j V hV n
        ≫ (tateCohomologyFunctor (n + 1)).map
            (unSurjColumnX₁PkgIso A A'' j V).hom
      = TateCohomology.δ D.shortExactV n :=
    unSurjColumnδ_comp_pkgIso_hom A A'' j V hV n D.shortExactV
  -- Unfold `unSurjColumnX₁Transition` (its middle factor is exactly the position-1 leg
  -- of `sq`); the position-3 leg of `sq` is already `(unUnivNormFamily A'').transition`.
  have hX1 : unSurjColumnX₁Transition A A'' j h (n + 1) hn1
      = (tateCohomologyFunctor (n + 1)).map (unSurjColumnX₁PkgIso A A'' j V).hom
        ≫ restrictedDeflationTransition h (unResidualFixed A A'' j V) (unResidualFixed A A'' j U)
            (unResidualFixed_le_comap A A'' j V) (unResidualFixed_le_comap A A'' j U)
            (unResidualFixed_transition_le A A'' j h) (n + 1) hn1
        ≫ (tateCohomologyFunctor (n + 1)).map
            (unSurjColumnX₁PkgIso A A'' j U).inv := rfl
  -- `Θ(pkgIso_U.hom) ≫ Θ(pkgIso_U.inv) = 𝟙`.
  have hcancel :
      (tateCohomologyFunctor (n + 1)).map (unSurjColumnX₁PkgIso A A'' j U).hom
        ≫ (tateCohomologyFunctor (n + 1)).map (unSurjColumnX₁PkgIso A A'' j U).inv
      = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  -- Feed the naturality identifications into the general square, then assemble in term
  -- mode: rewrite-based reassociation trips the `catToReflQuiver`/`moduleCategory`
  -- instance seam between `unSurjColumnδ` (catToReflQuiver) and the `Θ(pkgIso)` legs.
  rw [← hV_nat, ← hU_nat] at sq
  rw [hX1]
  set PV := (tateCohomologyFunctor (n + 1)).map
    (unSurjColumnX₁PkgIso A A'' j V).hom
  set PU := (tateCohomologyFunctor (n + 1)).map
    (unSurjColumnX₁PkgIso A A'' j U).hom
  set PUi := (tateCohomologyFunctor (n + 1)).map
    (unSurjColumnX₁PkgIso A A'' j U).inv
  set R := restrictedDeflationTransition h (unResidualFixed A A'' j V) (unResidualFixed A A'' j U)
    (unResidualFixed_le_comap A A'' j V) (unResidualFixed_le_comap A A'' j U)
    (unResidualFixed_transition_le A A'' j h) (n + 1) hn1
  set T'' := (unUnivNormFamily A'').transition h n hn
  set dU := unSurjColumnδ A A'' j U hU n
  set dV := unSurjColumnδ A A'' j V hV n
  -- goal : T'' ≫ dU = dV ≫ (PV ≫ R) ≫ PUi ;  sq : (dV ≫ PV) ≫ R = T'' ≫ dU ≫ PU
  refine Eq.symm ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ PUi) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun m => m ≫ PUi) sq).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (fun m => T'' ≫ m) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun m => dU ≫ m) hcancel).trans ?_
  exact Category.comp_id _

/-- **Cross-group compatibility square of the faithful `\UN` boundary legs**
(blueprint `\label{cf:tate-les-lc}`(i)).  For `V ≤ U` open normal with
`UNNormImageSurjAt` at both layers and degrees `n, n+1 ≤ -1`, the transported
boundary legs `unSurjColumnδFlex` commute with the two modified-deflation
transitions of the faithful `\UN` flexible families:

      Θⁿ(\UN_V A'') --unSurjColumnδFlex_V--> Θⁿ⁺¹(A'(V))
            |                                       |
   unUnivNormFamily.transition          unResidualFamily.transition
            v                                       v
      Θⁿ(\UN_U A'') --unSurjColumnδFlex_U--> Θⁿ⁺¹(A'(U))

Both vertical legs are `UNFlexibleFamily.transition` (modified deflation): the
source is the faithful universal-norm family `unUnivNormFamily A''` of `A''`, the
target the faithful residual family `unResidualFamily A' A A'' i j hij` of `A'`.
This is the naturality of the finite-group Tate connecting homomorphism
`TateCohomology.δ` (`TateCohomology.δ_naturality`) with respect to the
cross-group deflation transports; it is the "family of squares" making the
`unSurjColumnδFlex` legs a cone, and the blueprint-faithful analogue of
`surjColumnδFlex_naturality`.  The load-bearing left-exact hypotheses `hij`,
`hexact`, `hmono` and the faithful surjectivity `UNNormImageSurjAt` are carried
exactly.  It is assembled from the target square
`unSurjColumnResidualLayerIso_transition_square` (hyp-3-3-2-1-1) and the
change-of-group δ middle square `unSurjColumnδ_naturality_middle`
(hyp-3-3-2-1-2). -/
-- blueprint.tex cf:tate-les-lc(i) (cross-group naturality of the faithful `δⁿ` cone legs)
theorem unSurjColumnδFlex_naturality (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hV : UNNormImageSurjAt A A'' j V) (hU : UNNormImageSurjAt A A'' j U)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    (unUnivNormFamily A'').transition h n hn
        ≫ unSurjColumnδFlex A' A A'' i j hij hexact hmono U hU n
      = unSurjColumnδFlex A' A A'' i j hij hexact hmono V hV n
        ≫ (unResidualFamily A' A A'' i j hij).transition h (n + 1) hn1 := by
  -- Unfold both flex legs: `unSurjColumnδFlex … = unSurjColumnδ … ≫ layerIso.hom`
  -- (source layer iso is `Iso.refl`, so no source-side transport appears).
  simp only [unSurjColumnδFlex]
  -- middle square (hyp-3-3-2-1-2): trans ≫ unSurjColumnδ_U = unSurjColumnδ_V ≫ X₁Transition
  have hmid := unSurjColumnδ_naturality_middle A A'' j h hV hU n hn hn1
  -- target square (hyp-3-3-2-1-1): X₁Transition ≫ layerIso_U.hom
  --   = layerIso_V.hom ≫ unResidualFamily.transition
  have htgt :=
    unSurjColumnResidualLayerIso_transition_square A' A A'' i j hij hexact hmono h (n + 1) hn1
  -- Assemble the two commuting squares.  Everything is done term-mode
  -- (`Category.assoc`, `congrArg`) so that the elaborator bridges the defeq
  -- `(unSurjColumn A A'' j U).X₃ = (unUnivNormFamily A'').residualRep U` interface
  -- between `unUnivNormFamily.transition` and `unSurjColumnδ` at semireducible
  -- transparency; a rewrite-based proof fails the instance-level motive check
  -- there.
  refine (Category.assoc _ _ _).symm.trans ?_
  -- middle square, post-composed with the target layer iso `layerIso_U.hom`
  refine (congrArg (fun m => m
    ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom) hmid).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  -- target square, pre-composed with `unSurjColumnδ_V`
  refine (congrArg (fun m => unSurjColumnδ A A'' j V hV n ≫ m) htgt).trans ?_
  exact (Category.assoc _ _ _).symm

end ClassFieldTheory
