/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnLayerIso


/-!
# Part 9: the faithful `\UN` flexible-family structure and the δ-cone verticals

Task `class-formations-2-flexfamily-hyp-3-3-1`.

The δ-cone verticals of the faithful `\UN`-column
(`unSurjColumnδFlex`, hyp-3-3) run
* on the universal-norm side (for `A''`): source layer
  `Θⁿ(unLayerRep A'' U)` with `unLayerRep A'' U =
  Rep.subrepresentation (Rep.quotientToInvariants A'' U) (layerUniversalNorms A'' U) …`;
* on the residual side (for `A'`): target layer
  `Θⁿ⁺¹(unResidualRepFaithful A' A A'' i j U)`.

To state the cross-group naturality square (hyp-3-3-2) and the boundary cone
(hyp-3-3-3), both verticals must be *modified-deflation transitions* of a flexible
family.  The existing `structure FlexibleFamily` (`TateLESDefs.lean`) carries the
*whole-group* flexibility field `normImage_le : range (layerNorm A U) ≤ sub U`,
which is **not** provable for `sub U = layerUniversalNorms A U`: the whole-group
norm image `range (layerNorm A U) = N_{G/U}C^U` and the per-layer universal norms
`\UN_U(A) = ⋂_{V ⊆ U} range (N_{U/V})` are the two "incomparable" objects flagged
in `UNSurjectivityColumn.lean` (an `N_{G/U}`-norm is not in general an
`N_{U/V}`-norm), so `range (layerNorm A U) ≤ layerUniversalNorms A U` fails.  This
is why the resolution taken here is **option (a)** of the task: a bespoke flexible
family whose flexibility field is the *blueprint-faithful* one

  `\UN_U(A) = layerUniversalNorms A U ⊆ A(U)`   (`univNorm_le`),

which the flexibility lemma (`\label{cf:flexibility}`, blueprint.tex ~7358–7368)
actually requires.  The construction is purely additive — it does not touch
`FlexibleFamily` or its consumers.

The modified-deflation transition machinery is *independent of the flexibility
field*: `restrictedDeflationTransition` and the identity/composition laws
(`RestrictedDeflationTransition.lean`) consume only `sub`, the `G/U`-invariance
`invt`, and the norm-transition compatibility `transition_le`.  So the verticals
built here are honest instances of exactly the same modified deflation as
`FlexibleFamily.transition`.

## Main definitions

* `ClassFieldTheory.UNFlexibleFamily A` — a flexible family of closed
  `G`-submodules `A(U) ⊆ A^U` carrying the *faithful* flexibility field
  `\UN_U(A) ⊆ A(U)`.
  -- blueprint.tex cf:flexibility (faithful flexible family, `\UN_U(A) ⊆ A(U)`)

* `UNFlexibleFamily.residualRep`, `.transition`, `.flexibilityDiagram`,
  `.flexibilityLimit` — the residual `G/U`-representation `A(U)` and the
  modified-deflation transition system, mirroring `FlexibleFamily`.

* `ClassFieldTheory.unUnivNormFamily A'' : UNFlexibleFamily A''` — the
  universal-norm family `A(U) = \UN_U(A'')`, whose `residualRep U` is defeq to
  `unLayerRep A'' U`.
  -- blueprint.tex cf:tate-les-lc(i) (the universal-norm family for `A''`)

* `ClassFieldTheory.unResidualFamily A' A A'' i j hij : UNFlexibleFamily A'` —
  the faithful residual family `A(U) = unResidualSub A' A A'' i j U`, whose
  `residualRep U` is defeq to `unResidualRepFaithful A' A A'' i j U`.
  -- blueprint.tex cf:tate-les-lc(i) (the faithful residual family for `A'`)

## Reuse

The residual-object field lemmas are reused verbatim:
`layerUniversalNorms_invt` / `_transition_le` for `unUnivNormFamily`, and
`unResidualSub_invt` / `_transition_le` for `unResidualFamily`.  The faithful
flexibility field is `le_refl` for the universal-norm family and, for the residual
family, `fhom_mem_layerUniversalNorms` (functoriality of `\UN`) together with the
sequence exactness `i ≫ j = 0`.  The transition machinery reuses
`restrictedDeflationTransition` and its `restrictedDeflationTransition_self` /
`_comp` laws.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- A **faithful flexible family** of closed `G`-submodules `A(U) ⊆ A^U`, as in
the flexibility lemma `\label{cf:flexibility}`, carrying the blueprint-faithful
flexibility field `\UN_U(A) ⊆ A(U)`.

This is the option-(a) replacement for `FlexibleFamily` when the family is built
on the per-layer universal norms `\UN_U(A) = layerUniversalNorms A U` (rather than
the whole-group norm image `range (layerNorm A U)`), for which the whole-group
field `normImage_le` of `FlexibleFamily` is not provable.  The four fields:
* `sub U` — the submodule `A(U) ⊆ A^U` (`A^U = Rep.quotientToInvariants A U`);
* `invt U` — `A(U)` is a closed `G`-submodule of `A^U` (residual `G/U`-invariant);
* `univNorm_le U` — the faithful flexibility field `\UN_U(A) ⊆ A(U)`;
* `transition_le h` — `Norm_{U/V}(A(V)) ⊆ A(U)` for `V ⊆ U`. -/
-- blueprint.tex cf:flexibility (faithful flexible family, `\UN_U(A) ⊆ A(U)`)
structure UNFlexibleFamily (A : Rep k G) where
  /-- The closed `G`-submodule `A(U) ⊆ A^U` at each open normal `U`. -/
  sub : ∀ U : OpenNormalSubgroup G, Submodule k (Rep.quotientToInvariants A U.toSubgroup)
  /-- `A(U)` is invariant under the residual `G/U`-action. -/
  invt : ∀ U : OpenNormalSubgroup G,
    sub U ∈ (Rep.quotientToInvariants A U.toSubgroup).ρ.invtSubmodule
  /-- The faithful flexibility field `\UN_U(A) ⊆ A(U)`. -/
  univNorm_le : ∀ U : OpenNormalSubgroup G, layerUniversalNorms A U ≤ sub U
  /-- `Norm_{U/V}(A(V)) ⊆ A(U)` for `V ⊆ U`. -/
  transition_le : ∀ {V U : OpenNormalSubgroup G} (h : V ≤ U),
    (sub V).map (layerNormTransition (A := A) h) ≤ sub U

namespace UNFlexibleFamily

variable {A : Rep k G} (F : UNFlexibleFamily A)

/-- The `le_comap` hypothesis for `A(U) ⊆ A^U`, extracted from `invt`. -/
theorem sub_le_comap (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup) :
    F.sub U ≤ (F.sub U).comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g) :=
  (Rep.quotientToInvariants A U.toSubgroup).ρ.mem_invtSubmodule.mp (F.invt U) g

/-- The submodule `A(U) ⊆ A^U` packaged as the residual `G/U`-representation,
restricting the `G/U`-action on `A^U` to `A(U)`.  Mirrors
`FlexibleFamily.residualRep`. -/
-- blueprint.tex cf:flexibility (`A(U)` as a `G/U`-module)
@[implicit_reducible]
noncomputable def residualRep (U : OpenNormalSubgroup G) : Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (F.sub U) (F.sub_le_comap U)

/-- The carrier of `residualRep` is (defeq to) the submodule `A(U)`. -/
@[simp]
theorem residualRep_V (U : OpenNormalSubgroup G) :
    (F.residualRep U).V = ModuleCat.of k (F.sub U) :=
  rfl

/-- **The modified-deflation transition map** `Θⁱ(G/V, A(V)) ⟶ Θⁱ(G/U, A(U))`
(`i ≤ -1`), for `V ≤ U`.  As with `FlexibleFamily.transition`, it is the generic
restricted (modified) deflation `restrictedDeflationTransition` instantiated at
`S_V := F.sub V`, `S_U := F.sub U`, with the norm-transition compatibility
`F.transition_le h`. -/
-- blueprint.tex cf:flexibility (modified-deflation transition on residualReps, i ≤ -1)
@[implicit_reducible]
noncomputable def transition {V U : OpenNormalSubgroup G} (h : V ≤ U) (i : ℤ)
    (hi : i ≤ -1) :
    (tateCohomologyFunctor i).obj (F.residualRep V) ⟶
      (tateCohomologyFunctor i).obj (F.residualRep U) :=
  restrictedDeflationTransition h (F.sub V) (F.sub U)
    (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le h) i hi

/-- **Identity/`map_id` law** for the modified-deflation transition: the transition
along `V ≤ V` is the identity. -/
-- blueprint.tex cf:flexibility (modified-deflation transition, identity/map_id)
theorem transition_self {U : OpenNormalSubgroup G} (i : ℤ) (hi : i ≤ -1) :
    F.transition (le_refl U) i hi
      = 𝟙 ((tateCohomologyFunctor i).obj (F.residualRep U)) :=
  restrictedDeflationTransition_self (A := A) (F.sub U) (F.sub_le_comap U)
    (F.transition_le (le_refl U)) i hi

/-- **Composition/`map_comp` law** for the modified-deflation transition:
deflating `G/V → G/U → G/W` equals the one-step deflation `G/V → G/W`. -/
-- blueprint.tex cf:flexibility (modified-deflation transition, composition/map_comp)
theorem transition_comp {V U W : OpenNormalSubgroup G} (h₁ : V ≤ U) (h₂ : U ≤ W)
    (i : ℤ) (hi : i ≤ -1) :
    F.transition h₁ i hi ≫ F.transition h₂ i hi
      = F.transition (h₁.trans h₂) i hi :=
  restrictedDeflationTransition_comp (A := A) h₁ h₂
    (F.sub V) (F.sub U) (F.sub W)
    (F.sub_le_comap V) (F.sub_le_comap U) (F.sub_le_comap W)
    (F.transition_le h₁) (F.transition_le h₂) (F.transition_le (h₁.trans h₂)) i hi

/-- **The flexibility inverse system** `U ↦ Θⁱ(G/U, A(U))` (`i ≤ -1`) with
transition maps the modified-deflation transition.  Mirrors
`FlexibleFamily.flexibilityDiagram`. -/
-- blueprint.tex cf:flexibility (the modified-deflation inverse system over `U`, i ≤ -1)
noncomputable def flexibilityDiagram (i : ℤ) (hi : i ≤ -1) :
    OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := (tateCohomologyFunctor i).obj (F.residualRep U)
  map {_V _U} f := F.transition (leOfHom f) i hi
  map_id _U := F.transition_self i hi
  map_comp _ _ := (F.transition_comp _ _ i hi).symm

/-- **The flexibility limit** `lim_{U, def} Θⁱ(G/U, A(U))` (`i ≤ -1`). -/
-- blueprint.tex cf:flexibility (the flexibility limit, i ≤ -1)
noncomputable def flexibilityLimit (i : ℤ) (hi : i ≤ -1) : ModuleCat.{u} k :=
  limit (F.flexibilityDiagram i hi)

/-- **Projection of the flexibility limit** onto the layer `Θⁱ(G/U, A(U))`. -/
-- blueprint.tex cf:flexibility (limit projection `Θⁱ(G,A(·)) → Θⁱ(G/U,A(U))`)
noncomputable def flexibilityLimitπ (i : ℤ) (hi : i ≤ -1) (U : OpenNormalSubgroup G) :
    F.flexibilityLimit i hi ⟶
      (tateCohomologyFunctor i).obj (F.residualRep U) :=
  limit.π (F.flexibilityDiagram i hi) U

attribute [implicit_reducible] flexibilityDiagram flexibilityLimit flexibilityLimitπ

/-- Compatibility of the flexibility-limit projections with the transitions
(the limit cone condition). -/
-- blueprint.tex cf:flexibility (limit cone compatibility)
theorem flexibilityLimitπ_comp_transition (i : ℤ) (hi : i ≤ -1)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    F.flexibilityLimitπ i hi V ≫ F.transition h i hi
      = F.flexibilityLimitπ i hi U :=
  limit.w (F.flexibilityDiagram i hi) (homOfLE h)

end UNFlexibleFamily

/-! ## The universal-norm family for `A''` -/

/-- **The universal-norm flexible family** `A(U) := \UN_U(A) = layerUniversalNorms
A U` for a level-compact `G`-module `A`.  The faithful flexibility field
`\UN_U(A) ⊆ A(U)` is `le_refl`; invariance and norm-transition stability are the
already-proved `layerUniversalNorms_invt` / `layerUniversalNorms_transition_le`.

Its `residualRep U` is defeq to `unLayerRep A U` (both are
`Rep.subrepresentation (Rep.quotientToInvariants A U) (layerUniversalNorms A U) …`, the residual
`G/U`-representation on `\UN_U(A)` — see `unUnivNormFamily_residualRep`). -/
-- blueprint.tex cf:tate-les-lc(i) (the universal-norm family for `A''`)
@[implicit_reducible]
noncomputable def unUnivNormFamily (A : Rep k G) : UNFlexibleFamily A where
  sub U := layerUniversalNorms A U
  invt U := layerUniversalNorms_invt A U
  univNorm_le _U := le_refl _
  transition_le h := layerUniversalNorms_transition_le h

@[simp]
theorem unUnivNormFamily_sub (A : Rep k G) (U : OpenNormalSubgroup G) :
    (unUnivNormFamily A).sub U = layerUniversalNorms A U :=
  rfl

/-- The residual `G/U`-representation of the universal-norm family is (defeq to)
`unLayerRep A U`, the faithful `\UN`-subrepresentation of `A^U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`\UN_U(A)` as a `G/U`-module)
theorem unUnivNormFamily_residualRep (A : Rep k G) (U : OpenNormalSubgroup G) :
    (unUnivNormFamily A).residualRep U = unLayerRep A U :=
  rfl

/-! ## The faithful residual family for `A'` -/

/-- **The faithful residual flexible family** `A(U) := unResidualSub A' A A'' i j U`
for a left-exact sequence `0 → A' →ⁱ A →ʲ A''` with `i ≫ j = 0`.

The faithful flexibility field `\UN_U(A') ⊆ A'(U)` holds because the layer map
`fixedRepMap i` carries `\UN_U(A')` into `\UN_U(A)` (`fhom_mem_layerUniversalNorms`)
and lands in the kernel of `N_U(j)` by the sequence exactness `i ≫ j = 0` (so
`j(i v) = 0`); invariance and norm-transition stability are the already-proved
`unResidualSub_invt` / `unResidualSub_transition_le`.

Its `residualRep U` is defeq to `unResidualRepFaithful A' A A'' i j U` (both are
`Rep.subrepresentation (Rep.quotientToInvariants A' U) (unResidualSub A' A A'' i j U) …` — see
`unResidualFamily_residualRep`). -/
-- blueprint.tex cf:tate-les-lc(i) (the faithful residual family for `A'`)
@[implicit_reducible]
noncomputable def unResidualFamily (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0) : UNFlexibleFamily A' where
  sub U := unResidualSub A' A A'' i j U
  invt U := unResidualSub_invt A' A A'' i j U
  univNorm_le U := by
    intro v hv
    -- `v ∈ \UN_U(A')`; show `v ∈ A'(U) = comap (fixedRepMap i) (unResidualFixed …)`.
    rw [unResidualSub, Submodule.mem_comap, mem_unResidualFixed]
    refine ⟨?_, ?_⟩
    · -- `i(v) ∈ \UN_U(A)` by functoriality of `\UN`.
      exact fhom_mem_layerUniversalNorms A' A i U hv
    · -- `j(i(v)) = 0` by exactness `i ≫ j = 0`.
      rw [show (((fixedRepMap A' A i U.toSubgroup).hom.toLinearMap v :
            Rep.quotientToInvariants A U.toSubgroup) : A) = i.hom (v : A') from
        fixedRepMap_val A' A i U v]
      have : (i ≫ j).hom (v : A') = (0 : A' ⟶ A'').hom (v : A') :=
        congrArg (fun f : A' ⟶ A'' => f.hom (v : A')) hij
      simpa using this
  transition_le h := unResidualSub_transition_le A' A A'' i j h

@[simp]
theorem unResidualFamily_sub (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0) (U : OpenNormalSubgroup G) :
    (unResidualFamily A' A A'' i j hij).sub U = unResidualSub A' A A'' i j U :=
  rfl

/-- The residual `G/U`-representation of the faithful residual family is (defeq to)
`unResidualRepFaithful A' A A'' i j U`, the faithful residual `A'(U) ⊆ (A')^U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ (A')^U` as a `G/U`-module)
theorem unResidualFamily_residualRep (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0) (U : OpenNormalSubgroup G) :
    (unResidualFamily A' A A'' i j hij).residualRep U
      = unResidualRepFaithful A' A A'' i j U :=
  rfl

/-! ## The residual flexible family for `A'` as a (whole-group) `FlexibleFamily` -/

/-- **The faithful residual flexible family for `A'` packaged as a
`FlexibleFamily A'`** (blueprint `cf:tate-les-lc`(i), proof at blueprint.tex
~7440).  This is the blueprint-faithful replacement of the former
`flexibleFamilyResidual` (previously built on the whole-group norm image): it
carries the residual submodule `A'(U) = unResidualSub A' A A'' i j U ⊆ (A')^U`
together with the faithful flexibility field `\UN_U(A') ⊆ A'(U)`, all inherited
from `unResidualFamily`.  Its `flexibilityDiagram`/`flexibilityLimit` are
definitionally the `unResidualFamily` ones (same `sub`, same modified-deflation
transition), so the faithful `\UN`-column boundary cone `unSurjColumnδCone`
feeds directly into `flexibility hA' (flexibleFamilyResidual …)`.

The left-exact hypothesis data `hexact`/`hmono` is carried explicitly (as before)
for consumer-signature compatibility; the three `Prop` fields depend only on
`hij` via `unResidualFamily`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U)` as a `FlexibleFamily A'`, faithful `\UN`)
noncomputable def flexibleFamilyResidual (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (_hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (_hmono : Function.Injective i.hom.toLinearMap) :
    FlexibleFamily A' where
  sub U := (unResidualFamily A' A A'' i j hij).sub U
  invt U := (unResidualFamily A' A A'' i j hij).invt U
  layerUniversalNorms_le U := (unResidualFamily A' A A'' i j hij).univNorm_le U
  transition_le h := (unResidualFamily A' A A'' i j hij).transition_le h

attribute [implicit_reducible] flexibleFamilyResidual

@[simp]
theorem flexibleFamilyResidual_sub (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    (flexibleFamilyResidual A' A A'' i j hij hexact hmono).sub U
      = unResidualSub A' A A'' i j U :=
  rfl

/-- The residual `G/U`-representation of `flexibleFamilyResidual` is defeq to that
of `unResidualFamily`, hence to `unResidualRepFaithful`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ (A')^U` as a `G/U`-module)
theorem flexibleFamilyResidual_residualRep (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    (flexibleFamilyResidual A' A A'' i j hij hexact hmono).residualRep U
      = (unResidualFamily A' A A'' i j hij).residualRep U :=
  rfl

end ClassFieldTheory
