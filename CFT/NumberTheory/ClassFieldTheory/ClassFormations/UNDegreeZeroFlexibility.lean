/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibleFamily

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibility


/-!
# Part 9: the faithful `\UN` degree-`0` flexibility machinery (`\label{cf:tate-les-lc}`)

Task `class-formations-2-flexfamily-hyp-3-3-4` (degree-`0`/`i = -1` deliverable 1).

This is the blueprint-faithful, `\UN`-based replacement for the degree-`0`
flexibility machinery of `DegreeZeroFlexibility.lean`, which was built on the
`structure FlexibleFamily` (whole-group `normImage` flexibility field).  The
terminal connecting map of the level-compact Tate long exact sequence
(`\label{cf:tate-les-lc}`, terminal segment ending at `Θ⁰`) lands in degree `0`,
so the faithful degree-`0` edifice needs the degree-`0` analogue of the
`UNFlexibleFamily` flexibility identification.

Because `structure UNFlexibleFamily` carries exactly the load-bearing fields the
degree-`0` machinery consumes (`sub`, the residual `G/U`-invariance `invt`, the
faithful flexibility field `univNorm_le`, and the norm-transition compatibility
`transition_le`) — the same interface as `FlexibleFamily` apart from the
flexibility field — every degree-`0` definition and its identity/composition laws
transcribe verbatim from `DegreeZeroFlexibility.lean` onto `UNFlexibleFamily`.
The genuine finite-group content (`layerNormTransition_coe_of_invariant`,
`layerNorm_comp_normTransition`, `restrictedNormTransition`, …) is reused directly
from `DegreeZeroFlexibility.lean` / `UniversalNorms.lean` rather than re-proved.

## Main definitions (faithful analogues of the `FlexibleFamily` degree-`0` API)

* `UNFlexibleFamily.normSubImage` / `normSubImage_mono` — the degree-`0`
  submodule-family norm image `Norm_{G/U}(A(U)) ⊆ A^G` and its monotonicity.
* `UNFlexibleFamily.layerTateZeroSub` — the finite-layer degree-`0` Tate group
  `Θ⁰(G/U, A(U)) = (A(U))^{G/U} / N_{G/U}(A(U))`.
* `UNFlexibleFamily.tateZeroSubTransition` — the degree-`0` modified-deflation
  transition, with `_self` / `_comp` laws.
* `UNFlexibleFamily.flexibilityDiagramZero` / `flexibilityLimitZero` /
  `flexibilityLimitZeroπ` — the degree-`0` inverse system, its limit, and the
  projections, with `flexibilityLimitZeroπ_comp_transition`.

## Reuse

`layerNormTransition_coe_of_invariant`, `layerNorm_comp_normTransition`,
`layerNormTransition_self`/`_comp`/`_ρ`, `restrictedNormTransition`(`_coe`),
`norm_subrepresentation_coe`, `ContinuousCohomology.normSubmodule`,
`Submodule.mapQ`, all as in `DegreeZeroFlexibility.lean`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace UNFlexibleFamily

variable {A : Rep k G} (F : UNFlexibleFamily A)

/-- The residual `G/U`-action on `A(U)` is the restriction of the `G/U`-action on
`A^U`; its underlying value is the ambient action.  (Faithful analogue of
`FlexibleFamily.residualRep_ρ_coe`.) -/
@[simp]
theorem residualRep_ρ_coe (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup)
    (x : F.residualRep U) :
    (((F.residualRep U).ρ g x).val : Rep.quotientToInvariants A U.toSubgroup)
      = (Rep.quotientToInvariants A U.toSubgroup).ρ g
          (x.val : Rep.quotientToInvariants A U.toSubgroup) :=
  rfl

/-- The **degree-`0` submodule-family norm image** `Norm_{G/U}(A(U)) ⊆ A^G`.
Faithful analogue of `FlexibleFamily.normSubImage`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, `Norm_{G/U}(A(U)) ⊆ A^G`)
noncomputable def normSubImage (U : OpenNormalSubgroup G) : Submodule k A :=
  ((F.sub U).map (layerNorm A U)).map
    (invariants (A.ρ.comp U.toSubgroup.subtype)).subtype

/-- **Monotonicity of the submodule-family norm images**.  Faithful analogue of
`FlexibleFamily.normSubImage_mono`. -/
-- blueprint.tex cf:universal-norms-lc (`Norm_{G/V}(A(V)) ⊆ Norm_{G/U}(A(U))`)
theorem normSubImage_mono {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    F.normSubImage V ≤ F.normSubImage U := by
  rintro x hx
  rw [normSubImage] at hx
  rw [normSubImage]
  simp only [Submodule.mem_map, Submodule.subtype_apply] at hx ⊢
  obtain ⟨y, ⟨a, ha, rfl⟩, rfl⟩ := hx
  refine ⟨layerNorm A U (layerNormTransition (A := A) h a),
    ⟨layerNormTransition (A := A) h a, ?_, rfl⟩, ?_⟩
  · exact F.transition_le h ⟨a, ha, rfl⟩
  · exact layerNorm_comp_normTransition h a

/-- **Finite-layer degree-`0` Tate group of the submodule family**
`Θ⁰(G/U, A(U)) = (A(U))^{G/U} / N_{G/U}(A(U))`.  Faithful analogue of
`FlexibleFamily.layerTateZeroSub`. -/
-- blueprint.tex foundations:tate-def (Ĥ⁰(G/U, A(U)) = (A(U))^{G/U}/N_{G/U}A(U))
-- blueprint.tex cf:tate-les-lc (degree-0 layer Θ⁰(G/U,A(U)))
noncomputable abbrev layerTateZeroSub (U : OpenNormalSubgroup G) : Type u :=
  (F.residualRep U).ρ.invariants ⧸ ContinuousCohomology.normSubmodule (F.residualRep U)

/-- **The residual invariants norm transition** `(A(V))^{G/V} → (A(U))^{G/U}` for
`V ≤ U`.  Faithful analogue of `FlexibleFamily.residualNormTransitionMap`. -/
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

/-- **Equivariance of the residual norm transition** through `G/V -> G/U`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 modified deflation, N_{U/V} equivariant)
theorem residualNormTransitionMap_ρ {V U : OpenNormalSubgroup G} (h : V ≤ U) (g : G)
    (x : (F.residualRep V).V) :
    F.residualNormTransitionMap h ((F.residualRep V).ρ (QuotientGroup.mk g) x)
      = (F.residualRep U).ρ (QuotientGroup.mk g) (F.residualNormTransitionMap h x) := by
  apply Subtype.ext
  rw [F.residualNormTransitionMap_coe, F.residualRep_ρ_coe, F.residualRep_ρ_coe,
    F.residualNormTransitionMap_coe]
  exact layerNormTransition_ρ h g x.val

/-- **The residual invariants norm transition** `(A(V))^{G/V} → (A(U))^{G/U}`. -/
noncomputable def residualInvariantsTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (F.residualRep V).ρ.invariants →ₗ[k] (F.residualRep U).ρ.invariants :=
  (F.residualNormTransitionMap h).restrict (fun x hx => by
    rw [Representation.mem_invariants] at hx ⊢
    intro g
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
    conv_rhs => rw [← hx (QuotientGroup.mk g')]
    rw [F.residualNormTransitionMap_ρ])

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

/-- **Underlying value of the residual norm** on `A(U)`. -/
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

/-- **Well-definedness of the degree-`0` modified deflation.**  Faithful analogue
of `FlexibleFamily.residualNormSubmodule_le_comap`. -/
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
  have hz_inv : ((layerNorm A V (w.val : A.quotientToInvariants V.toSubgroup) :
        A.quotientToInvariants V.toSubgroup) : A)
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

/-- **The degree-`0` residual transition coefficient `N_{U/V}`**
`Θ⁰(G/V, A(V)) ⟶ Θ⁰(G/U, A(U))`.  Faithful analogue of
`FlexibleFamily.tateZeroSubTransition`.

CORRECTION (task `…-hyp-1-1`, per determ-1): this is the flexibility-diagram
transition coefficient `N_{U/V}`, NOT the blueprint degree-`0` modified deflation
deflation(ii) (which is the IDENTITY on `A^G`; off by `|Q|` here).  Kept only as a
valid cofiltered-limit functor for the middle-node flexibility exactness. -/
-- blueprint.tex cf:tate-les-lc (degree-`0` residual transition coefficient N_{U/V};
--   NOT deflation(ii))
noncomputable def tateZeroSubTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    ModuleCat.of k (F.layerTateZeroSub V) ⟶ ModuleCat.of k (F.layerTateZeroSub U) :=
  ModuleCat.ofHom <| Submodule.mapQ _ _ (F.residualInvariantsTransition h)
    (F.residualNormSubmodule_le_comap h)

/-- **Identity law** for the degree-`0` modified-deflation transition. -/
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

/-- **Composition law** for the degree-`0` modified-deflation transition. -/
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

/-- **The degree-`0` flexibility inverse system** `U ↦ Θ⁰(G/U, A(U))`.  Faithful
analogue of `FlexibleFamily.flexibilityDiagramZero`. -/
-- blueprint.tex cf:tate-les-lc (terminal segment at Θ⁰; degree-0 inverse system)
noncomputable def flexibilityDiagramZero : OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := ModuleCat.of k (F.layerTateZeroSub U)
  map {_V _U} f := F.tateZeroSubTransition (leOfHom f)
  map_id U := F.tateZeroSubTransition_self U
  map_comp _ _ := (F.tateZeroSubTransition_comp _ _).symm

/-- **The degree-`0` flexibility limit** `varprojlim_U Θ⁰(G/U, A(U))`.  Faithful
analogue of `FlexibleFamily.flexibilityLimitZero`. -/
-- blueprint.tex cf:tate-les-lc (terminal segment at Θ⁰; degree-0 flexibility limit)
noncomputable def flexibilityLimitZero : ModuleCat.{u} k :=
  limit F.flexibilityDiagramZero

/-- **Projection of the degree-`0` flexibility limit** onto the layer
`Θ⁰(G/U, A(U))`.  Faithful analogue of `FlexibleFamily.flexibilityLimitZeroπ`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 limit projection)
noncomputable def flexibilityLimitZeroπ (U : OpenNormalSubgroup G) :
    F.flexibilityLimitZero ⟶ ModuleCat.of k (F.layerTateZeroSub U) :=
  limit.π F.flexibilityDiagramZero U

-- `@[implicit_reducible]`: transparent wrappers — the `Functor.mk` of the known layers and
-- transitions, its `limit`, and the limit leg `limit.π` (mirrors `flexibilityDiagram`,
-- `flexibilityLimit`, `flexibilityLimitπ` in `UNFlexibleFamily.lean`).
attribute [implicit_reducible] flexibilityDiagramZero flexibilityLimitZero flexibilityLimitZeroπ

/-- Compatibility of the degree-`0` flexibility-limit projections with the
transitions (the cone condition). -/
-- blueprint.tex cf:tate-les-lc (degree-0 limit cone compatibility)
theorem flexibilityLimitZeroπ_comp_transition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    F.flexibilityLimitZeroπ V ≫ F.tateZeroSubTransition h
      = F.flexibilityLimitZeroπ U :=
  limit.w F.flexibilityDiagramZero (homOfLE h)

/-- **The layerwise inclusion** `A(U) ⊆ A^U` as a morphism of `G/U`-representations
`F.residualRep U ⟶ Rep.quotientToInvariants A U.toSubgroup`: the subrepresentation `subtype` of
`Rep.subrepresentation (Rep.quotientToInvariants A U) (F.sub U) (F.sub_le_comap U)`
(`= F.residualRep U`, definitionally).  Faithful `\UN` analogue of
`FlexibleFamily.inclusion` / `RestrictedDeflationTransition.inclusion`, built on
the `UNFlexibleFamily` fields (`sub`, `sub_le_comap`). -/
-- blueprint.tex cf:flexibility (comparison map A(U) ⊆ A^U on the Tate limits)
noncomputable def inclusion (U : OpenNormalSubgroup G) :
    F.residualRep U ⟶ Rep.quotientToInvariants A U.toSubgroup :=
  Rep.subtype (Rep.quotientToInvariants A U.toSubgroup) (F.sub U) (F.sub_le_comap U)

variable [TotallyDisconnectedSpace G]

/-!
## The degree-`0` flexibility target identification `tateProfinite A 0 ≅ flexibilityLimitZero`

**Reconciliation (task `class-formations-2-flexfamily-hyp-3-3-4-1-1-1`).**  An
earlier draft of this module built the `\UN` degree-`0` target identification the
same way as the negative-degree flexibility comparison: from a layerwise-inclusion
comparison `Θ⁰(G/U, A(U)) ⟶ Θ⁰(G/U, A^U)` (the direct inclusion `A(U) ⊆ A^U`,
`UNFlexibleFamily.inclusion`, inducing a map on the genuine finite-group degree-`0`
Tate groups) assembled into a cone over `tateProfiniteDiagram A 0` via a naturality
square `layerInclusionZero_naturality`.

That square is **mathematically false** at degree `0`, for a structural reason —
and the obstruction is identical to the one verified for the `FlexibleFamily`
analogue in task `class-formations-2-1-3-1-5-1-1-1-2-1`, since the two
developments are built on the same degree-`0` objects.  Conjugating through the
presentation isos `tateCohomologyZeroIso (F.residualRep ·)`, the square reduces to
an equality of coefficient maps on invariants, from `(A(V))^{G/V}` into
`(A^U)^{G/U}` (mod `N_{G/U} A^U`):

* **profinite/fixed side** — the degree-`0` profinite deflation
  `tateProfiniteTransition A h 0` is induced by the **identity** on `A^G`
  (`deflationTateZero`, coefficient `invariantsInclToFixed`), so on a
  representative `x ∈ A(V) ∩ A^G` the left–then–top composite gives `[x]`;
* **sub side** — `tateZeroSubTransition h` is the `Submodule.mapQ` of the residual
  invariants norm transition (coefficient `N_{U/V}`), and on a `G`-invariant `x`,
  `N_{U/V}(x) = [U:V]·x` (`layerNormTransition_coe_of_invariant`), so the
  top–then–right composite gives `[[U:V]·x]`.

Hence the square would require `([U:V] - 1)·x ∈ N_{G/U} A^U` for every
`x ∈ A(V) ∩ A^G`, which fails over a general `CommRing k` (e.g. `k = ℤ`).  In the
negative-degree analogue `inclusion_naturality_neg`
(`RestrictedDeflationTransition.lean`) the square *does* commute precisely because
**both** sides carry the norm coefficient (the profinite deflation at `i = -1` is
`deflationTateNegOne`, coefficient norm `N_U`); at degree `0` the profinite
deflation switches to the **identity** coefficient while the modified
sub-deflation keeps the norm.  This identity-vs-norm asymmetry between `Ĥ⁰` and
`Ĥ⁻¹` is intrinsic to Tate cohomology, so no glue proof can bridge it.

Consistently, the blueprint's Flexibility lemma `\label{cf:flexibility}` is stated
and proved **only for `i ≤ -1`** and makes no claim of a degree-`0` flexibility
identification via a norm-modified deflation compared through the layerwise
inclusion.  We therefore **remove** the false naturality square
(`layerInclusionZero_naturality`) together with the inclusion-comparison chain
that depended on it (`layerInclusionZero`, `flexibilityComparisonZeroCone`,
`flexibilityComparisonZero`, `flexibilityLimitZeroπ_comp_inclusion`,
`flexibilityComparisonZero_epi`, `flexibilityLimitZero_mono_of_inclusion`,
`flexibilityComparisonZero_mono`); none was consumed downstream (verified by grep
across `CFT/`).  The degree-`0` target identification `flexibilityZero` below is
obtained by the different route the blueprint actually uses — the level-compact
universal-norm identification `\label{cf:universal-norms-lc}` on the degree-`0`
column — not by the (non-commuting) inclusion comparison cone.
-/

-- blueprint.tex cf:flexibility (i ≤ -1 only)
-- blueprint.tex cf:tate-les-lc (terminal segment at Θ⁰ obtained via cf:universal-norms-lc)
--
-- The universal-norm identification `flexibilityLimitZeroIsoQuot` and the target
-- identification `flexibilityZero` are assembled downstream, in
-- `ClassFieldTheory.UNDegreeZeroFlexibilityQuot` (task
-- `class-formations-2-flexfamily-hyp-3-3-4-1-3-1-3`), because they consume the
-- concrete-model iso `flexibilityLimitZeroIsoModel`
-- (`UNDegreeZeroFlexibilityLimit.lean`) and the level-compact limit comparison
-- `flexTateZeroLimitEquiv` (`UNDegreeZeroFlexibilityCompare.lean`), both of which
-- import this file.

end UNFlexibleFamily

end ClassFieldTheory
