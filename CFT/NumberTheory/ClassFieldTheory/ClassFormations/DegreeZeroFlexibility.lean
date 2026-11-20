/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuot


/-!
# Part 9: the degree-`0` flexibility target identification (`\label{cf:tate-les-lc}`)

The general flexibility lemma (`ClassFieldTheory.flexibility`,
blueprint `\label{cf:flexibility}`) and all of its supporting machinery
(`FlexibleFamily.transition`, `flexibilityDiagram`, `flexibilityLimit`,
`flexibilityComparison`) are built **only for `i ≤ -1`**.  The terminal
connecting map of the level-compact Tate long exact sequence
(`\label{cf:tate-les-lc}`, terminal segment ending at `Θ⁰`) lands in **degree
`0`**, so it needs the degree-`0` analogue of the flexibility identification.

This module supplies that degree-`0` analogue for a norm-compatible submodule
family (a `FlexibleFamily A`), carrying exactly the hypotheses of `cf:flexibility`
(level-compactness of `A`, `N_U A ⊆ A(U)`, `Norm_{U/V}(A(V)) ⊆ A(U)` for
`V ⊆ U`).  Concretely, following the degree-`0` column `cf:universal-norms-lc`,
the degree-`0` finite-layer Tate group of the submodule family `A(U)` is the
genuine finite-group degree-`0` Tate group of the residual `G/U`-representation
`A(U) = F.residualRep U`,

  `Θ⁰(G/U, A(U)) = (A(U))^{G/U} / Norm_{G/U}(A(U))`,

i.e. `(F.residualRep U).ρ.invariants ⧸ normSubmodule (F.residualRep U)`.

**Faithfulness fix (task class-formations-2-1-3-1-5-2-1-1-1).**  The numerator is
the *residual* invariants `(A(U))^{G/U} = A(U) ∩ A^G`, **not** the full `A^G`: for a
general `FlexibleFamily A` these differ (`(A(U))^{G/U} ⊊ A^G`), so the earlier
`A^G`-numerator model was unfaithful.  The degree-`0` modified-deflation
transition `Θ⁰(G/V,A(V)) → Θ⁰(G/U,A(U))` is the `Submodule.mapQ` induced by the
residual invariants norm transition `N_{U/V}` (`residualInvariantsTransition`) —
the genuine composite `deflationTateZero (residualRep V) (U/V)` (identity on
invariants) followed by the coefficient norm `N_{U/V} : (A(V))^{U/V} → A(U)`.

## Main definitions

* `ClassFieldTheory.FlexibleFamily.normSubImage F U : Submodule k A` — the
  degree-`0` submodule-family norm image `Norm_{G/U}(A(U)) ⊆ A^G`.
* `ClassFieldTheory.FlexibleFamily.layerTateZeroSub F U` — the finite-layer
  degree-`0` Tate group `Θ⁰(G/U, A(U)) = A^G / Norm_{G/U}(A(U))`.
* `ClassFieldTheory.FlexibleFamily.tateZeroSubTransition F h` — the degree-`0`
  modified-deflation transition `Θ⁰(G/V,A(V)) ⟶ Θ⁰(G/U,A(U))`.
* `ClassFieldTheory.FlexibleFamily.flexibilityDiagramZero F` — the degree-`0`
  finite-layer inverse system `U ↦ Θ⁰(G/U, A(U))`.
* `ClassFieldTheory.FlexibleFamily.flexibilityLimitZero F` — its inverse limit
  `varprojlim_U Θ⁰(G/U, A(U))`, with projections `flexibilityLimitZeroπ`.
* (The degree-`0` target identification `FlexibleFamily.flexibilityZero`, which
  would have read `tateProfinite A 0 ≅ flexibilityLimitZero F`, was **removed**:
  determination `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-1` proved the
  underlying `flexTateZeroLimit ≃+ A^G/N_G A` identification FALSE even for the
  maximal family `A(U)=A^U`.  The genuine degree-`0` boundary map is built via
  the `UNFlexibleFamily` route instead; see `TateLESBoundaryZero.lean`.)

## Reuse

We reuse `layerNorm`, `layerNormTransition`, `layerNorm_comp_normTransition`,
`normImage_mono` (`UniversalNorms` / `UniversalNormLimits`), the degree-`0`
column model `layerTateZero` / `tateZeroTransition` (`UniversalNormColumns` /
`UniversalNormLimits`), and `Submodule.mapQ` for the quotient transitions,
mirroring `tateZeroTransition` verbatim on the submodule family `A(U) ⊆ A^U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Norm transition on a `G`-invariant element is multiplication by the deck
index `[U:V]`.**  For `V ≤ U` open normal and `a ∈ A^V` whose underlying value is
`G`-invariant (`(a : A) ∈ invariants A.ρ`), each term of the deck-group sum
`N_{U/V}(a) = ∑_{s∈U/V} s·a` equals `a`, so `N_{U/V}(a) = [U:V]·a`. -/
-- blueprint.tex cf:universal-norms (`N_{U/V}` on invariants is `[U:V]·`)
theorem layerNormTransition_coe_of_invariant (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (a : Rep.quotientToInvariants A V.toSubgroup)
    (ha : (a : A) ∈ Representation.invariants A.ρ) :
    ((layerNormTransition (A := A) h a : Rep.quotientToInvariants A U.toSubgroup) : A)
      = (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)) • (a : A) := by
  rw [layerNormTransition_coe_sum]
  simp only [(Representation.mem_invariants A.ρ (a : A)).mp ha]
  rw [Finset.sum_const, Finset.card_univ]

namespace FlexibleFamily

variable {A : Rep k G} (F : FlexibleFamily A)

/-- The **degree-`0` submodule-family norm image** `Norm_{G/U}(A(U)) ⊆ A^G`: the
image of the flexible submodule `A(U) = F.sub U ⊆ A^U` under the finite-layer
norm `N_{G/U} = layerNorm A U`, viewed inside the ambient module `A` (it lands in
`A^G`).  This is the specialisation of `normImage A U = N_{G/U}A^U` to the
submodule `A(U)`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `Norm_{G/U}(A(U)) ⊆ A^G`)
noncomputable def normSubImage (U : OpenNormalSubgroup G) : Submodule k A :=
  ((F.sub U).map (layerNorm A U)).map
    (invariants (A.ρ.comp U.toSubgroup.subtype)).subtype

/-- **Monotonicity of the submodule-family norm images**: for `V ⊆ U` open
normal, `Norm_{G/V}(A(V)) ⊆ Norm_{G/U}(A(U))`, by norm transitivity
`N_{G/V}(a) = N_{G/U}(N_{U/V}(a))` (`layerNorm_comp_normTransition`) together with
`N_{U/V}(A(V)) ⊆ A(U)` (`F.transition_le`).  This is what makes the degree-`0`
modified-deflation transitions well defined (mirrors `normImage_mono`). -/
-- blueprint.tex cf:universal-norms-lc (`Norm_{G/V}(A(V)) ⊆ Norm_{G/U}(A(U))`)
theorem normSubImage_mono {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    F.normSubImage V ≤ F.normSubImage U := by
  rintro x hx
  rw [normSubImage] at hx
  rw [normSubImage]
  simp only [Submodule.mem_map, Submodule.subtype_apply] at hx ⊢
  obtain ⟨y, ⟨a, ha, rfl⟩, rfl⟩ := hx
  -- `N_{G/V}(a) = N_{G/U}(N_{U/V}(a))` with `N_{U/V}(a) ∈ A(U)` by `transition_le`.
  refine ⟨layerNorm A U (layerNormTransition (A := A) h a),
    ⟨layerNormTransition (A := A) h a, ?_, rfl⟩, ?_⟩
  · exact F.transition_le h ⟨a, ha, rfl⟩
  · exact layerNorm_comp_normTransition h a

/-- **Finite-layer degree-`0` Tate group of the submodule family**
`Θ⁰(G/U, A(U)) = (A(U))^{G/U} / N_{G/U}(A(U))`, the genuine finite-group
degree-`0` Tate group of the residual `G/U`-representation `A(U) = F.residualRep U`
(blueprint `\label{foundations:tate-def}`).

**Faithfulness (fix, task class-formations-2-1-3-1-5-2-1-1-1).**  The numerator is
the *residual* invariants `(A(U))^{G/U} = (F.residualRep U).ρ.invariants`, **not**
the full `A^G = invariants A.ρ`.  For a general `FlexibleFamily A`,
`(A(U))^{G/U} = A(U) ∩ A^G ⊊ A^G`, so the earlier `A^G`-numerator model was
unfaithful; this is exactly the object computed by the general degree-`0` Tate
identification `ContinuousCohomology.tateCohomologyZeroIso (F.residualRep U)`. -/
-- blueprint.tex foundations:tate-def (Ĥ⁰(G/U, A(U)) = (A(U))^{G/U}/N_{G/U}A(U))
-- blueprint.tex cf:tate-les-lc (degree-0 layer Θ⁰(G/U,A(U)))
noncomputable abbrev layerTateZeroSub (U : OpenNormalSubgroup G) : Type u :=
  (F.residualRep U).ρ.invariants ⧸ ContinuousCohomology.normSubmodule (F.residualRep U)

/-- **The residual invariants norm transition** `(A(V))^{G/V} → (A(U))^{G/U}` for
`V ≤ U`: the corestriction to the residual invariants of the layer norm
`N_{U/V} = layerNormTransition h` (via `restrictedNormTransition`).  It lands in
the residual invariants because `N_{U/V}` intertwines the `G/V`- and `G/U`-actions
(`layerNormTransition_ρ`): a `G/V`-fixed element of `A(V)` is carried to a
`G/U`-fixed element of `A(U)`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 modified deflation, invariants coefficient N_{U/V})
noncomputable def residualNormTransitionMap {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (F.residualRep V).V →ₗ[k] (F.residualRep U).V :=
  restrictedNormTransition h (F.sub V) (F.sub U) (F.sub_le_comap V) (F.sub_le_comap U)
    (F.transition_le h)

/-- **Underlying value of the residual norm transition** `N_{U/V} : A(V) -> A(U)`. -/
theorem residualNormTransitionMap_coe {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (x : (F.residualRep V).V) :
    ((F.residualNormTransitionMap h x).val : Rep.quotientToInvariants A U.toSubgroup)
      = layerNormTransition (A := A) h (x.val : Rep.quotientToInvariants A V.toSubgroup) :=
  restrictedNormTransition_coe h (F.sub V) (F.sub U) (F.sub_le_comap V) (F.sub_le_comap U)
    (F.transition_le h) x

/-- **Equivariance of the residual norm transition** through `G/V -> G/U`, from
`layerNormTransition_ρ`; hence `N_{U/V}` carries `G/V`-invariants into
`G/U`-invariants. -/
-- blueprint.tex cf:tate-les-lc (degree-0 modified deflation, N_{U/V} equivariant)
theorem residualNormTransitionMap_ρ {V U : OpenNormalSubgroup G} (h : V ≤ U) (g : G)
    (x : (F.residualRep V).V) :
    F.residualNormTransitionMap h ((F.residualRep V).ρ (QuotientGroup.mk g) x)
      = (F.residualRep U).ρ (QuotientGroup.mk g) (F.residualNormTransitionMap h x) := by
  apply Subtype.ext
  rw [F.residualNormTransitionMap_coe, F.residualRep_ρ_coe, F.residualRep_ρ_coe,
    F.residualNormTransitionMap_coe]
  exact layerNormTransition_ρ h g x.val

noncomputable def residualInvariantsTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (F.residualRep V).ρ.invariants →ₗ[k] (F.residualRep U).ρ.invariants :=
  (F.residualNormTransitionMap h).restrict (fun x hx => by
    -- `N_{U/V}` intertwines the `G/V`- and `G/U`-actions (`layerNormTransition_ρ`),
    -- so it carries `(A(V))^{G/V}` into `(A(U))^{G/U}`.
    rw [Representation.mem_invariants] at hx ⊢
    intro g
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
    conv_rhs => rw [← hx (QuotientGroup.mk g')]
    rw [F.residualNormTransitionMap_ρ]) -- proof: class-formations-2-1-3-1-5-2-1-1-1-1

/-- **Underlying value of the residual invariants norm transition.** -/
theorem residualInvariantsTransition_coe {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (x : (F.residualRep V).ρ.invariants) :
    (F.residualInvariantsTransition h x).val = F.residualNormTransitionMap h x.val :=
  rfl

/-- **Self law** for the residual invariants norm transition: `N_{U/U} = id`. -/
theorem residualInvariantsTransition_self (U : OpenNormalSubgroup G) :
    F.residualInvariantsTransition (le_refl U) = LinearMap.id := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [F.residualInvariantsTransition_coe, LinearMap.id_apply]
  apply Subtype.ext
  rw [F.residualNormTransitionMap_coe]
  exact layerNormTransition_self x.val.val

/-- **Composition law** for the residual invariants norm transition. -/
theorem residualInvariantsTransition_comp {V U W : OpenNormalSubgroup G}
    (h₁ : V ≤ U) (h₂ : U ≤ W) :
    (F.residualInvariantsTransition h₂).comp (F.residualInvariantsTransition h₁)
      = F.residualInvariantsTransition (h₁.trans h₂) := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [LinearMap.comp_apply, F.residualInvariantsTransition_coe,
    F.residualInvariantsTransition_coe, F.residualInvariantsTransition_coe]
  apply Subtype.ext
  rw [F.residualNormTransitionMap_coe, F.residualNormTransitionMap_coe,
    F.residualNormTransitionMap_coe]
  exact layerNormTransition_comp h₁ h₂ x.val.val

/-- **Underlying value of the residual norm** on `A(U)`: it is the ambient layer
norm `N_{G/U} = layerNorm A U` (`norm_subrepresentation_coe`). -/
theorem residualRep_norm_coe (U : OpenNormalSubgroup G) (y : (F.residualRep U).V) :
    ((Representation.norm (F.residualRep U).ρ y).val : Rep.quotientToInvariants A U.toSubgroup)
      = layerNorm A U y.val :=
  norm_subrepresentation_coe (Rep.quotientToInvariants A U.toSubgroup) (F.sub U)
    (F.sub_le_comap U) y

/-- **Underlying value of `tateNormToInvariants` on `A(U)`.** -/
theorem residualTateNormToInvariants_coe (U : OpenNormalSubgroup G) (y : (F.residualRep U).V) :
    (ContinuousCohomology.tateNormToInvariants (F.residualRep U) y).val
      = Representation.norm (F.residualRep U).ρ y :=
  rfl

/-- **Well-definedness of the degree-`0` modified deflation.**  `N_{U/V}` carries
the norm submodule `N_{G/V}(A(V))` into `N_{G/U}(A(U))`: on a norm generator
`z = N_{G/V}(w)` (which is `G`-invariant), `N_{U/V}(z) = [U:V]·z`, and
`[U:V]·N_{G/V}(w) = N_{G/U}([U:V]·N_{U/V}(w))` by norm transitivity
`N_{G/U} ∘ N_{U/V} = N_{G/V}`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 modified deflation)
-- blueprint.tex profinite-cohom:deflation (ii)
theorem residualNormSubmodule_le_comap {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    ContinuousCohomology.normSubmodule (F.residualRep V)
      ≤ (ContinuousCohomology.normSubmodule (F.residualRep U)).comap
          (F.residualInvariantsTransition h) := by
  intro z hz
  rw [ContinuousCohomology.normSubmodule, LinearMap.mem_range] at hz
  obtain ⟨w, rfl⟩ := hz
  rw [Submodule.mem_comap, ContinuousCohomology.normSubmodule, LinearMap.mem_range]
  set c : ℕ := Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) with hc
  set m : { x // x ∈ F.sub U } := F.residualNormTransitionMap h w with hm
  refine ⟨c • m, ?_⟩
  have hz_inv : ((layerNorm A V (w.val : Rep.quotientToInvariants A V.toSubgroup) :
      Rep.quotientToInvariants A V.toSubgroup) : A)
      ∈ Representation.invariants A.ρ := by
    rw [Representation.mem_invariants]
    intro g
    have hself := Representation.self_norm_apply (Rep.quotientToInvariants A V.toSubgroup).ρ
      (QuotientGroup.mk g) (w.val : Rep.quotientToInvariants A V.toSubgroup)
    have hv := congrArg Subtype.val hself
    rw [fixedRep_ρ_mk_coe] at hv
    exact hv
  apply Subtype.ext
  rw [F.residualTateNormToInvariants_coe, F.residualInvariantsTransition_coe,
    F.residualTateNormToInvariants_coe]
  apply Subtype.ext
  rw [F.residualRep_norm_coe, F.residualNormTransitionMap_coe, F.residualRep_norm_coe]
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_nsmul, hm, F.residualNormTransitionMap_coe, map_nsmul,
    AddSubmonoidClass.coe_nsmul, layerNorm_comp_normTransition h,
    layerNormTransition_coe_of_invariant A h _ hz_inv, hc]

/-- **The degree-`0` modified-deflation transition on the residual system**
`Θ⁰(G/V, A(V)) ⟶ Θ⁰(G/U, A(U))` for `V ≤ U`: the `Submodule.mapQ` of the residual
invariants norm transition `residualInvariantsTransition` (coefficient `N_{U/V}`),
the genuine degree-`0` deflation identity `deflationTateZero (residualRep V) (U/V)`
(identity on invariants) followed by the coefficient norm `N_{U/V} : (A(V))^{U/V} →
A(U)`.  This is the degree-`0` analogue of `FlexibleFamily.transition` (built for
`i ≤ -1` from `restrictedDeflationTransition`).

CORRECTION (task `…-hyp-1-1`, per determ-1): the COMPOSITE identity-then-`N_{U/V}`
is the flexibility-diagram transition coefficient, NOT itself the blueprint
degree-`0` modified deflation deflation(ii) (which is the bare IDENTITY on `A^G`);
as a deflation the composite is off by `|Q|`.  Kept only as the flexibility-diagram
transition. -/
-- blueprint.tex cf:tate-les-lc (degree-`0` residual transition coefficient N_{U/V}; NOT
-- deflation(ii))
noncomputable def tateZeroSubTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    ModuleCat.of k (F.layerTateZeroSub V) ⟶ ModuleCat.of k (F.layerTateZeroSub U) :=
  ModuleCat.ofHom <| Submodule.mapQ _ _ (F.residualInvariantsTransition h)
    (F.residualNormSubmodule_le_comap h)

/-- **Identity law** for the degree-`0` modified-deflation transition: the
transition along `U ≤ U` is the identity. -/
-- blueprint.tex cf:tate-les-lc (degree-0 deflation, identity)
theorem tateZeroSubTransition_self (U : OpenNormalSubgroup G) :
    F.tateZeroSubTransition (le_refl U) = 𝟙 _ := by
  have hmapq : Submodule.mapQ _ _ (F.residualInvariantsTransition (le_refl U))
      (F.residualNormSubmodule_le_comap (le_refl U)) = LinearMap.id := by
    refine Submodule.linearMap_qext _ ?_
    rw [Submodule.mapQ_mkQ, F.residualInvariantsTransition_self, LinearMap.comp_id,
      LinearMap.id_comp]
  rw [tateZeroSubTransition, hmapq]
  rfl

/-- **Composition law** for the degree-`0` modified-deflation transition:
deflating `G/V → G/U → G/W` equals the one-step deflation `G/V → G/W`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 deflation, composition)
theorem tateZeroSubTransition_comp {V U W : OpenNormalSubgroup G}
    (h₁ : V ≤ U) (h₂ : U ≤ W) :
    F.tateZeroSubTransition h₁ ≫ F.tateZeroSubTransition h₂
      = F.tateZeroSubTransition (h₁.trans h₂) := by
  rw [tateZeroSubTransition, tateZeroSubTransition, tateZeroSubTransition,
    ← ModuleCat.ofHom_comp, ← Submodule.mapQ_comp]
  congr 1
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.mapQ_mkQ, Submodule.mapQ_mkQ, F.residualInvariantsTransition_comp]

/-- **The degree-`0` flexibility inverse system** of the terminal segment of
`\label{cf:tate-les-lc}`: for a `FlexibleFamily A`, the functor
`U ↦ Θ⁰(G/U, A(U))` on `OpenNormalSubgroup G`, with transition maps the
degree-`0` modified-deflation `tateZeroSubTransition`.  Mirrors
`ContinuousCohomology.tateProfiniteDiagram` (the `i = 0` layer) and
`FlexibleFamily.flexibilityDiagram` (the `i ≤ -1` analogue). -/
-- blueprint.tex cf:tate-les-lc (terminal segment at Θ⁰; degree-0 inverse system)
noncomputable def flexibilityDiagramZero : OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := ModuleCat.of k (F.layerTateZeroSub U)
  map {_V _U} f := F.tateZeroSubTransition (leOfHom f)
  map_id U := F.tateZeroSubTransition_self U
  map_comp _ _ := (F.tateZeroSubTransition_comp _ _).symm

/-- **The degree-`0` flexibility limit** `varprojlim_U Θ⁰(G/U, A(U))` of the
degree-`0` modified-deflation inverse system.  Mirrors
`FlexibleFamily.flexibilityLimit` and `ContinuousCohomology.tateProfinite`
(the `i ≤ 0` branch). -/
-- blueprint.tex cf:tate-les-lc (terminal segment at Θ⁰; degree-0 flexibility limit)
noncomputable def flexibilityLimitZero : ModuleCat.{u} k :=
  limit F.flexibilityDiagramZero

/-- **Projection of the degree-`0` flexibility limit** onto the layer
`Θ⁰(G/U, A(U))`: the leg of the limit cone.  Mirrors
`FlexibleFamily.flexibilityLimitπ`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 limit projection)
noncomputable def flexibilityLimitZeroπ (U : OpenNormalSubgroup G) :
    F.flexibilityLimitZero ⟶ ModuleCat.of k (F.layerTateZeroSub U) :=
  limit.π F.flexibilityDiagramZero U

/-- Compatibility of the degree-`0` flexibility-limit projections with the
transitions: for `V ≤ U`, projecting to the `V`-layer and then deflating to the
`U`-layer equals projecting directly to the `U`-layer (the cone condition). -/
-- blueprint.tex cf:tate-les-lc (degree-0 limit cone compatibility)
theorem flexibilityLimitZeroπ_comp_transition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    F.flexibilityLimitZeroπ V ≫ F.tateZeroSubTransition h
      = F.flexibilityLimitZeroπ U :=
  limit.w F.flexibilityDiagramZero (homOfLE h)

variable [TotallyDisconnectedSpace G]

/-!
## The degree-`0` flexibility target identification `tateProfinite A 0 ≅ flexibilityLimitZero`

**Reconciliation (task `class-formations-2-1-3-1-5-1-1-1-2-1`).**  An earlier
draft of this module built the degree-`0` target identification the same way as
the negative-degree flexibility comparison: from a layerwise-inclusion
comparison `Θ⁰(G/U, A(U)) ⟶ Θ⁰(G/U, A^U)` (the direct inclusion `A(U) ⊆ A^U`
inducing a map on the genuine finite-group degree-`0` Tate groups) assembled
into a cone over `tateProfiniteDiagram A 0` via a naturality square
`layerInclusionZero_naturality`.

That square is **mathematically false** at degree `0`, for a structural reason.
Conjugating through the presentation isos `tateCohomologyZeroIso (·)`, the square
reduces to an equality of coefficient maps on invariants, from
`(A(V))^{G/V} = A(V) ∩ A^G` into `(A^U)^{G/U} = A^G` (mod `N_{G/U} A^U`):

* **profinite/fixed side** — the degree-`0` profinite deflation
  `tateProfiniteTransition A h 0` is induced by the **identity** on `A^G`
  (`deflationTateZero`, coefficient `invariantsInclToFixed`), so on a
  representative `x ∈ A(V) ∩ A^G` the left–then–top composite gives `[x]`;
* **sub side** — `tateZeroSubTransition h` is the `Submodule.mapQ` of the
  residual invariants norm transition (coefficient `N_{U/V}`), and on a
  `G`-invariant `x`, `N_{U/V}(x) = [U:V]·x`
  (`layerNormTransition_coe_of_invariant`), so the top–then–right composite
  gives `[[U:V]·x]`.

Hence the square would require `([U:V] - 1)·x ∈ N_{G/U} A^U` for every
`x ∈ A(V) ∩ A^G`, which fails over a general `CommRing k` (e.g. `k = ℤ`).  In
the negative-degree analogue `inclusion_naturality_neg`
(`RestrictedDeflationTransition.lean`) the square *does* commute precisely
because **both** sides carry the norm coefficient (the profinite deflation at
`i = -1` is `deflationTateNegOne`, coefficient norm `N_U`); at degree `0` the
profinite deflation switches to the **identity** coefficient while the modified
sub-deflation keeps the norm.  This identity-vs-norm asymmetry between `Ĥ⁰` and
`Ĥ⁻¹` is intrinsic to Tate cohomology, so no glue proof can bridge it.

Consistently, the blueprint's Flexibility lemma `\label{cf:flexibility}` is
stated and proved **only for `i ≤ -1`** and makes no claim of a degree-`0`
flexibility identification via a norm-modified deflation compared through the
layerwise inclusion.  We therefore **remove** the false naturality square
(`layerInclusionZero_naturality`) together with the inclusion-comparison chain
that depended on it (`layerInclusionZero`, `flexibilityComparisonZeroCone`,
`flexibilityComparisonZero`, `flexibilityLimitZeroπ_comp_inclusion`); none was
consumed downstream.  The degree-`0` target identification `flexibilityZero`
below is obtained by the different route the blueprint actually uses — the
level-compact universal-norm identification `\label{cf:universal-norms-lc}` on
the degree-`0` column — not by the (non-commuting) inclusion comparison cone.
-/

-- blueprint.tex cf:flexibility (i ≤ -1 only)
-- blueprint.tex cf:tate-les-lc (terminal segment at Θ⁰ obtained via cf:universal-norms-lc)
--
-- The `FlexibleFamily` degree-`0` universal-norm chain
-- (`flexibilityLimitZeroIsoQuot`, `flexibilityZero`) once assembled downstream in
-- `DegreeZeroFlexibilityQuot.lean` was **deleted** (task
-- `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-2`): it was built on the iso
-- `flexTateZeroLimit ≃+ A^G/N_G A`, which determination
-- `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-1` proved FALSE even for the
-- maximal family `A(U)=A^U`.  The genuine degree-`0` boundary identification is
-- provided by the `UNFlexibleFamily` route (`UNDegreeZeroFlexibilityQuot.lean`,
-- `TateLESBoundaryZero.lean`).

end FlexibleFamily

end ClassFieldTheory
