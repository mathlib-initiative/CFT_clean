/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityResidualLift

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityResidualCompact

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: the ambient norm-witness fibre object for the residual-lift well-definedness

Task `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-1-1-2-1` — the
INFRASTRUCTURE HALF of the well-definedness (injectivity) König apparatus for
obstruction (I) of the residual-lift crux (blueprint
`\label{cf:universal-norms-lc}`, degree-`0` column).

## Why the ambient fibre

Given a coherent residual family `d ∈ residualInvariantsLimit` with each
component `d_U` a residual invariant AND (the parent hypothesis `hd`)
`d_U ∈ N_{G/U}A^U = normImage A U`, the goal is `d_U ∈ N_{G/U}(A(U)) =
normSubmodule (F.residualRep U)`, which is *not* layerwise.  A fibre over
*residual* witnesses `{w ∈ A(U) : residual-norm w = d_U}` makes König vacuous (its
per-`U` nonemptiness already IS the goal).  So the König system is fibred over
AMBIENT witnesses in `A^U`, where per-`U` nonemptiness is *free* from `hd`:

  `normWitnessSet d U := { w : A^U | N_{G/U} w = (residualInvariantsToInvariants U d_U : A) }`

(target value the ambient image of `d_U ∈ (A(U))^{G/U}` in `A^G ⊆ A^U`).

## Contents (all coherence-FREE — no use of `hd`)

* `normWitnessSet`, `normWitnessObj` — the fibre set and its bundled `TopCat`
  object with the ambient level-compact topology `hlc.topology U`.
* `normWitnessSet_isClosed` — closed in the compact `A^U` (preimage of a
  singleton under the continuous `layerNorm A U`).
* `normWitnessObj_compactSpace`, `normWitnessObj_t2Space`.

The raw transition on the fibre objects is the ambient coefficient norm
transition `layerNormTransition h : A^V → A^U`, continuous by the existing
`continuous_layerNormTransition` (`FlexibilityProduct.lean`); the coherence-free
continuity is reused directly by the assembly child `-2-2`.

The coherence-DEPENDENT inputs (`normWitnessSet_nonempty` and the
coherence-preserving fibre transition well-definedness) are NOT proved here —
they use `hd`/coherence and are the crux child `-2-2`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)

/-! ## The ambient norm-witness fibre set -/

/-- **The ambient norm-witness set at layer `U`.**  For a coherent residual family
`d ∈ residualInvariantsLimit`, the set of ambient witnesses `w ∈ A^U` whose layer
norm `N_{G/U} w` has the same underlying value in `A` as the ambient image of the
`U`-component `d_U = d.val U` under the residual inclusion
`residualInvariantsToInvariants` (`DegreeZeroFlexibilityResidualLift.lean`).

Fibred over the ambient layer `A^U` (rather than the residual sublayer `A(U)`),
so that per-`U` nonemptiness is *free* from the hypothesis `d_U ∈ N_{G/U}A^U`
(child `-2-2`); this is what makes the well-definedness König system non-vacuous.
Ambient-witness analogue of the surjectivity `fibreLiftSet`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
def normWitnessSet (d : F.residualInvariantsLimit) (U : OpenNormalSubgroup G) :
    Set (Rep.quotientToInvariants A U.toSubgroup) :=
  {w | ((layerNorm A U w : Rep.quotientToInvariants A U.toSubgroup) : A)
        = ((F.residualInvariantsToInvariants (OrderDual.ofDual (OrderDual.toDual U))
            (d.val (OrderDual.toDual U)) : invariants A.ρ) : A)}

/-- The ambient target value of the norm-witness fibre, as an element of `A^U`:
the underlying `Rep.quotientToInvariants A U`-value `d_U.1.1` of the residual component
`d_U = d.val U`.  Its `A`-coercion is the target used in `normWitnessSet`
(`residualInvariantsToInvariants_coe`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
noncomputable def normWitnessTarget (d : F.residualInvariantsLimit)
    (U : OpenNormalSubgroup G) : Rep.quotientToInvariants A U.toSubgroup :=
  ((d.val (OrderDual.toDual U)).1.1 : Rep.quotientToInvariants A U.toSubgroup)

/-- The `A`-value of the norm-witness target is the `A`-value of the residual component
`d_U = d.val U`, read at its own (order-dual round-trip) index. -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
theorem normWitnessTarget_coe (d : F.residualInvariantsLimit) (U : OpenNormalSubgroup G) :
    ((F.normWitnessTarget d U : Rep.quotientToInvariants A U.toSubgroup) : A)
      = (((d.val (OrderDual.toDual U)).1.1 :
          Rep.quotientToInvariants A (OrderDual.ofDual (OrderDual.toDual U)).toSubgroup) : A) :=
  rfl

/-- Membership in `normWitnessSet` reduces to an equality *inside* `A^U`: since the
inclusion `A^U ↪ A` is injective, `w` is a norm-witness iff its layer norm equals
the ambient target `normWitnessTarget d U`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
theorem mem_normWitnessSet {d : F.residualInvariantsLimit} {U : OpenNormalSubgroup G}
    {w : Rep.quotientToInvariants A U.toSubgroup} :
    w ∈ F.normWitnessSet d U ↔ layerNorm A U w = F.normWitnessTarget d U := by
  rw [normWitnessSet, Set.mem_ofPred_eq, residualInvariantsToInvariants_coe,
    ← normWitnessTarget_coe]
  exact Subtype.coe_inj

/-! ## Coherence-free per-object facts -/

/-- **The norm-witness set is closed** in the compact Hausdorff `A^U`
(`hlc.topology U`).  It is the preimage of the singleton `{normWitnessTarget d U}`
(closed since `A^U` is Hausdorff, `hlc.t2Space`) under the continuous layer norm
`layerNorm A U` (`layerNorm_continuous`).  Ambient-witness analogue of
`negOneFibreSet_isClosed`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
theorem normWitnessSet_isClosed (d : F.residualInvariantsLimit)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (hlc.topology U.toOpenSubgroup) (F.normWitnessSet d U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @T2Space _ tU := hlc.t2Space U.toOpenSubgroup
  have hset : F.normWitnessSet d U
      = ⇑(layerNorm A U) ⁻¹' {F.normWitnessTarget d U} := by
    ext w
    rw [Set.mem_preimage, Set.mem_singleton_iff, F.mem_normWitnessSet]
  rw [hset]
  exact (isClosed_singleton (x := F.normWitnessTarget d U)).preimage
    (layerNorm_continuous hlc U)

/-! ## The bundled fibre object and its König inputs -/

/-- **The ambient norm-witness fibre object** as a bundled topological space: the
subspace `↥(normWitnessSet d U)` of the compact Hausdorff ambient layer `A^U`,
with the induced level-compact topology (`hlc.topology U`).  Ambient-witness
analogue of `fibreLiftObj`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
@[implicit_reducible]
noncomputable def normWitnessObj (d : F.residualInvariantsLimit)
    (U : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := hlc.topology U.toOpenSubgroup
  TopCat.of ↥(F.normWitnessSet d U)

/-- The norm-witness fibre object is a **compact space**: a closed subset
(`normWitnessSet_isClosed`) of the compact ambient layer `A^U`
(`hlc.compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
theorem normWitnessObj_compactSpace (d : F.residualInvariantsLimit)
    (U : OpenNormalSubgroup G) :
    letI : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
        hlc.topology U.toOpenSubgroup
    CompactSpace ↥(F.normWitnessSet d U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @CompactSpace _ tU := hlc.compactSpace U.toOpenSubgroup
  exact isCompact_iff_compactSpace.mp (F.normWitnessSet_isClosed hlc d U).isCompact

/-- The norm-witness fibre object is **Hausdorff** — a subspace of the Hausdorff
ambient layer `A^U` (`hlc.t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
theorem normWitnessObj_t2Space (d : F.residualInvariantsLimit)
    (U : OpenNormalSubgroup G) :
    letI : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
        hlc.topology U.toOpenSubgroup
    T2Space ↥(F.normWitnessSet d U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @T2Space _ tU := hlc.t2Space U.toOpenSubgroup
  exact inferInstanceAs (T2Space ↥(F.normWitnessSet d U))

/-- **Continuity of the ambient raw transition** `layerNormTransition h : A^V → A^U`
between the ambient level-compact topologies, exactly
`continuous_layerNormTransition` (`FlexibilityProduct.lean`).  Recorded here under
the well-definedness namespace so the assembly child `-2-2` can reuse it as the
raw transition on the norm-witness fibre objects (the coherence-preserving
restriction to the fibres is the crux deferred to that child). -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
theorem continuous_normWitnessRawTransition {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @Continuous _ _ (hlc.topology V.toOpenSubgroup) (hlc.topology U.toOpenSubgroup)
      ⇑(layerNormTransition (A := A) h) :=
  continuous_layerNormTransition hlc h

/-! ## The coherence-dependent König inputs (crux)

These two facts use the hypothesis `hd` (each `d_U ∈ N_{G/U}A^U`) and the limit
coherence of `d`; they are the crux child `-2-2` of the well-definedness König
apparatus.  Everything above is coherence-free. -/

-- The order-dual seam is in the STATEMENT: `hd` applies `residualToFullTateZero U` to
-- `d.val (toDual U)`, whose type is `residualRep (ofDual (toDual U))`, not `residualRep U`;
-- Mathlib's `OrderDual.ofDual`/`toDual` (`Equiv.refl`) must unfold (upstream).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Per-`U` nonemptiness of the ambient norm-witness fibre.**  Immediate from the
parent hypothesis `hd` (in the `φ_U ⟦d_U⟧ = 0` form): via `mem_fibreLiftSet` with
`c = 0`, `φ_U ⟦d_U⟧ = 0` says the ambient value `(d_U : A)` lies in
`N_{G/U}A^U = normImage A U = range (layerNorm A U)` (modulo the `A^G`-inclusion),
so a witness `w ∈ A^U` with `layerNorm A U w = (d_U : A)` exists — exactly a point
of `normWitnessSet d U`.  Ambient-witness analogue of the (would-be) fibre
nonemptiness of the surjectivity apparatus, made *free* by fibring over `A^U`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
theorem normWitnessSet_nonempty (d : F.residualInvariantsLimit)
    (U : OpenNormalSubgroup G)
    (hd : F.residualToFullTateZero U
      (Submodule.Quotient.mk (d.val (OrderDual.toDual U))) = 0) :
    (F.normWitnessSet d U).Nonempty := by
  rw [residualToFullTateZero_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply, normImage, Submodule.mem_map] at hd
  obtain ⟨v, hv, hval⟩ := hd
  rw [LinearMap.mem_range] at hv
  obtain ⟨w, rfl⟩ := hv
  refine ⟨w, ?_⟩
  rw [normWitnessSet, Set.mem_ofPred_eq]
  exact hval

/-- **The coherence-preserving fibre transition** `S_V → S_U` (`V ≤ U`).

The naive transition `layerNormTransition h : A^V → A^U` does NOT preserve the
fibre: `layerNorm A U (layerNormTransition h w) = N_{G/U}(N_{U/V} w) = N_{G/V} w =
layerNorm A V w = d_V`, whereas the `U`-fibre requires target `d_U`.  By limit
coherence `d_U = residualInvariantsTransition h (d_V)`, whose ambient value is
`N_{U/V}(d_V)`; and `d_V = layerNorm A V w` is `G`-invariant, so
`N_{U/V}(d_V) = [U:V] • d_V` (`layerNormTransition_coe_of_invariant`).  Hence the
correct transition scales by the deck index `[U:V]`:
`normWitnessFibreMap h w := [U:V] • layerNormTransition h w`.  This is the same
deck-index correction found for the surjectivity system
(`DegreeZeroFlexibilityResidualLiftFibre.lean`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
@[implicit_reducible]
noncomputable def normWitnessFibreMap {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (w : Rep.quotientToInvariants A V.toSubgroup) : Rep.quotientToInvariants A U.toSubgroup :=
  (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)) •
    layerNormTransition (A := A) h w

/-- **The coherence-preserving fibre transition carries `S_V` into `S_U`.**  For a
coherent `d ∈ residualInvariantsLimit` and `w ∈ normWitnessSet d V`, the deck-index
transition `normWitnessFibreMap h w = [U:V] • layerNormTransition h w` lies in
`normWitnessSet d U`.  Computed on ambient values: the `U`-target is
`(d_U : A) = N_{U/V}(d_V) = [U:V] • (layerNorm A V w : A)` (limit coherence +
`layerNormTransition_coe_of_invariant`, using `d_V = layerNorm A V w`
`G`-invariant), which equals `[U:V] • (layerNorm A U (layerNormTransition h w) : A)`
(`layerNorm_comp_normTransition`) `= (layerNorm A U (normWitnessFibreMap h w) : A)`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0, residual-lift well-def fibre)
theorem normWitnessFibreMap_mem {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (d : F.residualInvariantsLimit) {w : Rep.quotientToInvariants A V.toSubgroup}
    (hw : w ∈ F.normWitnessSet d V) :
    normWitnessFibreMap (A:=A) h w ∈ F.normWitnessSet d U := by
  -- Work on ambient `A`-values throughout: the components `d.val (toDual X)` live at the
  -- order-dual round-trip index `ofDual (toDual X)`, and an `A`-valued equation lets both
  -- spellings of the index meet without unfolding `OrderDual.ofDual`/`toDual`.
  have hwA := congrArg Subtype.val ((F.mem_normWitnessSet).mp hw)
  rw [normWitnessTarget_coe] at hwA
  refine (F.mem_normWitnessSet).mpr (Subtype.ext ?_)
  rw [normWitnessTarget_coe]
  -- invariance of `layerNorm A V w`, hence of the `V`-component `d_V`
  have hinv : ((layerNorm A V w : Rep.quotientToInvariants A V.toSubgroup) : A)
      ∈ Representation.invariants A.ρ := by
    rw [Representation.mem_invariants]
    intro g
    have hself := Representation.self_norm_apply (Rep.quotientToInvariants A V.toSubgroup).ρ
      (QuotientGroup.mk g) w
    have hv := congrArg Subtype.val hself
    rw [fixedRep_ρ_mk_coe] at hv
    exact hv
  have hinvd : (((d.val (OrderDual.toDual V)).1.1 :
      Rep.quotientToInvariants A (OrderDual.ofDual (OrderDual.toDual V)).toSubgroup) : A)
      ∈ Representation.invariants A.ρ := by
    rw [← hwA]; exact hinv
  -- limit coherence `N_{U/V}(d_V) = d_U`, at the components' own indices, on `A`-values
  have hcoh := congrArg (fun x => ((x.1.1 : Rep.quotientToInvariants A _) : A))
    ((F.mem_residualInvariantsLimit).mp d.2 (OrderDual.toDual_le_toDual.mpr h))
  simp only [F.residualInvariantsTransition_coe, F.residualNormTransitionMap_coe,
    layerNormTransition_coe_of_invariant A _ _ hinvd, ← hwA] at hcoh
  -- the deck index read at either spelling of the indices
  have hcard : Fintype.card ((OrderDual.ofDual (OrderDual.toDual U)).toSubgroup ⧸
        (OrderDual.ofDual (OrderDual.toDual V)).toSubgroup.subgroupOf
          (OrderDual.ofDual (OrderDual.toDual U)).toSubgroup)
      = Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) := by
    rw [OrderDual.ofDual_toDual, OrderDual.ofDual_toDual]
  rw [← hcoh, hcard, normWitnessFibreMap, map_nsmul, AddSubmonoidClass.coe_nsmul,
    layerNorm_comp_normTransition h]

/-! ## The norm-witness fibre functor and its König inputs -/

/-- **Continuity of the coherence-preserving fibre transition.**  The deck-index
transition `normWitnessFibreMap h = [U:V] • layerNormTransition h` is continuous
between the ambient level-compact topologies: `layerNormTransition h` is
continuous (`continuous_normWitnessRawTransition`) and the ambient layer `A^U` is
a topological additive group (`hlc.topologicalAddGroup`), so the constant `ℕ`
scalar multiple is continuous (`ContinuousConstSMul`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 residual-lift well-def fibre system)
theorem continuous_normWitnessFibreMap {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @Continuous _ _ (hlc.topology V.toOpenSubgroup) (hlc.topology U.toOpenSubgroup)
      (normWitnessFibreMap (A := A) h) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      hlc.topology V.toOpenSubgroup
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      hlc.topology U.toOpenSubgroup
  have : @IsTopologicalAddGroup _ tU _ := hlc.topologicalAddGroup U.toOpenSubgroup
  -- BUMP: A.1 — the scalar `ℕ` is no longer inferred through the `normWitnessFibreMap` unfolding.
  exact (continuous_normWitnessRawTransition hlc h).const_smul
    (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup))

/-- **The ambient norm-witness fibre functor** `OpenNormalSubgroup G ⥤ TopCat`,
sending `U ↦ normWitnessObj hlc F d U` (the ambient witness fibre with the
level-compact subspace topology) and a morphism `V ⟶ U` (`V ≤ U`) to the
coherence-preserving deck-index transition `normWitnessFibreMap h` restricted to
the fibres — well defined into `normWitnessSet d U` by `normWitnessFibreMap_mem`,
continuous via `continuous_normWitnessFibreMap`.  The NON-dual order is used, so
`V ≤ U` induces `fibre_V → fibre_U`, exactly as in `flexTateZeroFibreFunctor`.
Functoriality reduces on underlying values to `layerNormTransition_self` (with the
trivial deck index `1`) and `layerNormTransition_comp` (with the deck-index tower
law `Subgroup.relIndex_mul_relIndex`).  Ambient-witness analogue of
`flexTateZeroFibreFunctor`. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 residual-lift well-def fibre system)
@[implicit_reducible]
noncomputable def normWitnessFibreFunctor (d : F.residualInvariantsLimit) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj U := F.normWitnessObj hlc d U
  map {V U} f :=
    letI tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
        hlc.topology V.toOpenSubgroup
    letI tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
        hlc.topology U.toOpenSubgroup
    TopCat.ofHom
      { toFun := fun w =>
          ⟨normWitnessFibreMap (A := A) (leOfHom f) w.1,
            F.normWitnessFibreMap_mem (leOfHom f) d w.2⟩
        continuous_toFun := by
          have hfin : Continuous (fun w : ↥(F.normWitnessSet d V) =>
              normWitnessFibreMap (A := A) (leOfHom f) w.1) :=
            (continuous_normWitnessFibreMap hlc (leOfHom f)).comp
              continuous_induced_dom
          exact hfin.subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro w
    refine Subtype.ext ?_
    change normWitnessFibreMap (A := A) (le_refl U) w.1 = w.1
    have hss : Subsingleton (U.toSubgroup ⧸ U.toSubgroup.subgroupOf U.toSubgroup) :=
      Subgroup.subgroupOf_self U.toSubgroup ▸ QuotientGroup.subsingleton_quotient_top
    have : Unique (U.toSubgroup ⧸ U.toSubgroup.subgroupOf U.toSubgroup) :=
      uniqueOfSubsingleton 1
    rw [normWitnessFibreMap, layerNormTransition_self,
      Fintype.card_unique, one_nsmul]
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro w
    refine Subtype.ext ?_
    change normWitnessFibreMap (A := A) ((leOfHom f).trans (leOfHom g)) w.1
      = normWitnessFibreMap (A := A) (leOfHom g)
          (normWitnessFibreMap (A := A) (leOfHom f) w.1)
    -- deck-index tower law via `Subgroup.relIndex`
    have hcard : ∀ (X Y : OpenNormalSubgroup G),
        Fintype.card (Y.toSubgroup ⧸ X.toSubgroup.subgroupOf Y.toSubgroup)
          = X.toSubgroup.relIndex Y.toSubgroup := by
      intro X Y
      rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
    have htower : Fintype.card
          (V₃.toSubgroup ⧸ V₁.toSubgroup.subgroupOf V₃.toSubgroup)
        = Fintype.card (V₃.toSubgroup ⧸ V₂.toSubgroup.subgroupOf V₃.toSubgroup)
          * Fintype.card (V₂.toSubgroup ⧸ V₁.toSubgroup.subgroupOf V₂.toSubgroup) := by
      rw [hcard V₁ V₃, hcard V₂ V₃, hcard V₁ V₂, mul_comm]
      exact (Subgroup.relIndex_mul_relIndex V₁.toSubgroup V₂.toSubgroup V₃.toSubgroup
        (leOfHom f) (leOfHom g)).symm
    rw [normWitnessFibreMap, normWitnessFibreMap, normWitnessFibreMap, map_nsmul,
      smul_smul, ← layerNormTransition_comp (leOfHom f) (leOfHom g), htower]

/-- Each norm-witness fibre object is **nonempty**, from the per-`U` hypothesis
`hd` (`normWitnessSet_nonempty`, in the `φ_U ⟦d_U⟧ = 0` form). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 residual-lift well-def fibre system)
theorem normWitnessFibreFunctor_obj_nonempty (d : F.residualInvariantsLimit)
    (U : OpenNormalSubgroup G)
    (hd : F.residualToFullTateZero U
      (Submodule.Quotient.mk (d.val (OrderDual.toDual U))) = 0) :
    Nonempty ((F.normWitnessFibreFunctor hlc d).obj U) :=
  (F.normWitnessSet_nonempty d U hd).to_subtype

/-- Each norm-witness fibre object is a **compact space**
(`normWitnessObj_compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 residual-lift well-def fibre system)
theorem normWitnessFibreFunctor_obj_compactSpace (d : F.residualInvariantsLimit)
    (U : OpenNormalSubgroup G) :
    CompactSpace ((F.normWitnessFibreFunctor hlc d).obj U) :=
  F.normWitnessObj_compactSpace hlc d U

/-- Each norm-witness fibre object is **Hausdorff** (`normWitnessObj_t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (degree-0 residual-lift well-def fibre system)
theorem normWitnessFibreFunctor_obj_t2Space (d : F.residualInvariantsLimit)
    (U : OpenNormalSubgroup G) :
    T2Space ((F.normWitnessFibreFunctor hlc d).obj U) :=
  F.normWitnessObj_t2Space hlc d U

/-! ## Obstruction (I): the assembled König argument -/

include hlc in
/-- **Obstruction (I): limit-level well-definedness of the residual lift.**

If a *coherent* residual-invariants family `d ∈ residualInvariantsLimit`
(automatically `d_U = N_{U/V}(d_V)` for `V ≤ U`) has every component mapping to
zero under the full-layer comparison `φ_U = residualToFullTateZero`
— equivalently every component lies in `(A(U))^{G/U} ∩ N_{G/U}A^U` — then `d`
already lies in the residual-denominator limit `residualDenomLimit`, i.e. every
component `d_U ∈ N_{G/U}(A(U)) = normSubmodule (F.residualRep U)`.

This is the well-definedness crux of the parent lift map `residualLiftDiag`.

**Not a layerwise fact.**  Layerwise `(A(U))^{G/U} ∩ N_{G/U}A^U` is in general
strictly larger than `N_{G/U}(A(U))`; the conclusion genuinely uses limit
coherence, discharged here by a König compact-fibre argument (in the spirit of
`flexTateZeroDiag_surjective`).

**Proof.**  Apply `nonempty_sections_of_compact_t2_cofiltered_system` to the
ambient norm-witness fibre functor `normWitnessFibreFunctor hlc d` (per-object
nonempty via `hd`, compact/Hausdorff, continuous transitions), obtaining a
coherent ambient witness family `(w_U)` with `w_U ∈ A^U` and
`N_{G/U} w_U = d_U`.  Section coherence `w_U = [U:V]·N_{U/V}(w_V)` places `w_U`
in every `N_{U/V}A^V` (`V ≤ U`), hence in the per-layer universal norms
`N_U A = layerUniversalNorms A U`, which lie in `A(U)` by the flexibility
hypothesis `layerUniversalNorms_le`.  So `w_U ∈ A(U)` and its residual norm
`N_{G/U} w_U = d_U` exhibits `d_U ∈ normSubmodule (F.residualRep U)`.

Requires `A` level-compact (`hlc`): this is the standing hypothesis of the whole
proposition `\label{cf:universal-norms-lc}` ("If `C` is level-compact then …"),
and is what makes the fibre objects compact Hausdorff so König applies. -/
-- blueprint.tex cf:universal-norms-lc (degree-0 column, residual-lift well-definedness (I))
-- Long proof (≈41 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: one König application
--   (`nonempty_sections_of_compact_t2_cofiltered_system`) followed by reading the section at a
--   layer: fibre condition, universal-norm membership from coherence, flexibility, and the
--   residual norm identity.
-- * General lemma to extract, or a construction to fix?  The fibre-object inputs are already
--   separate lemmas (`normWitnessFibreFunctor_obj_*`); the fibre wrappers are now tagged.
-- * Strategy suboptimal or circular?  Neither.
theorem residualDenomLimit_of_residualToFullTateZero_eq_zero
    (d : F.residualInvariantsLimit)
    (hd : ∀ U : OpenNormalSubgroup G,
      F.residualToFullTateZero U (Submodule.Quotient.mk (d.val (OrderDual.toDual U))) = 0) :
    d ∈ F.residualDenomLimit := by
  -- the well-definedness König system as a `Type u`-valued cofiltered inverse system
  set S := F.normWitnessFibreFunctor hlc d ⋙ forget TopCat with hS
  -- a coherent ambient witness family exists (König on nonempty compact Hausdorff fibres)
  have hsec : S.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system S
      (fun U => (F.normWitnessFibreFunctor hlc d).obj U |>.str)
      (fun U => F.normWitnessFibreFunctor_obj_compactSpace hlc d U)
      (fun U => F.normWitnessFibreFunctor_obj_t2Space hlc d U)
      (fun U => F.normWitnessFibreFunctor_obj_nonempty hlc d U (hd U))
      (fun {V U} f => ((F.normWitnessFibreFunctor hlc d).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  rw [mem_residualDenomLimit]
  intro i
  -- work at layer `U = ofDual i`; `w = w_U` is the ambient witness there
  set U : OpenNormalSubgroup G := OrderDual.ofDual i with hU
  set w : Rep.quotientToInvariants A U.toSubgroup := (s U).1 with hw
  -- the fibre condition: `N_{G/U} w = d_U` (as ambient values)
  have hwmem : layerNorm A U w = F.normWitnessTarget d U :=
    (F.mem_normWitnessSet).mp (s U).2
  -- coherence forces `w` into the per-layer universal norms `N_U A`
  have huniv : w ∈ layerUniversalNorms A U := by
    rw [mem_layerUniversalNorms]
    intro V
    -- section coherence for the morphism `V.1 ⟶ U`
    have hcoh := hs (homOfLE V.2)
    have hval : normWitnessFibreMap (A := A) V.2 (s V.1).1 = w :=
      congrArg (fun z : ↥(F.normWitnessSet d U) => z.1) hcoh
    rw [LinearMap.mem_range]
    refine ⟨(Fintype.card (U.toSubgroup ⧸ V.1.toSubgroup.subgroupOf U.toSubgroup))
      • (s V.1).1, ?_⟩
    rw [map_nsmul]
    exact hval
  -- hence `w ∈ A(U)` by the flexibility hypothesis `N_U A ⊆ A(U)`
  have hsub : w ∈ F.sub U := F.layerUniversalNorms_le U huniv
  -- the residual norm of `w ∈ A(U)` equals `d_U`, exhibiting it in `normSubmodule`
  refine ⟨⟨w, hsub⟩, ?_⟩
  apply Subtype.ext
  rw [F.residualTateNormToInvariants_coe]
  apply Subtype.ext
  rw [F.residualRep_norm_coe, hwmem, normWitnessTarget]
  rfl

end FlexibleFamily

end ClassFieldTheory
