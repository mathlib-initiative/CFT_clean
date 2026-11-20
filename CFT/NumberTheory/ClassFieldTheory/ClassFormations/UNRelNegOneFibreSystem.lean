/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual


/-!
# Part 9: the *relative* degree-`(-1)` fibre inverse system for `cf:tate-les-lc`(i)

This module builds the **map-relative** degree-`(-1)` norm-coherent fibre inverse
system for a map `j : A ⟶ A''` of level-compact `G`-modules and a coherent target
family `z ∈ tateNegOneLimit A''`, feeding the terminal-Tate topological König
argument that discharges the coherent-lift / surjectivity step of
`\label{cf:tate-les-lc}`(i) at degree `-1` (blueprint.tex ~7294–7311, reusing the
`cf:universal-norms-lc`(ii) argument).

It is the degree-`(-1)` analogue of BOTH landed templates:

* the absolute degree-`(-1)` `negOneFibreFunctor`
  (`CFT/ClassFormations/NegOneFibreSystem.lean`), whose fibre is the preimage of a
  *value* `z_U` under the finite-layer Tate quotient `mk`, and
* the relative degree-`0` `relFibreFunctor`
  (`CFT/ClassFormations/UNRelFibreSystem.lean`), which fixes a map `j` and takes
  the fibre of a *composite* over a target thread.

Here the fibre inside the norm kernel `{}_{N_{G/V}}C^V = normKer A V` is the set
of `y` whose **`j`-induced** finite-layer Tate class equals the target component
`z_V ∈ Θ⁻¹(G/V,(A'')^V)`:

  `relNegOneFibreSet j z V := { y | (Θ⁻¹-map of j)(mk y) = z_V }`.

The `j`-induced finite-layer Tate map on `Θ⁻¹(G/V,·^V)` is exactly the right end
`τ₃` of the degree-`(-1)` universal-norm column morphism `negOneColumnMap`
(`CFT/ClassFormations/UniversalNormColumns.lean`), which on the norm kernels is
the coefficient map `normKerRepMap` modulo the augmentation submodules; we reuse
it (`relNegOneLayerMap`), we do not redefine it.

## Scope boundary (IMPORTANT)

This module provides **everything except per-object nonemptiness**, sorry-free.
At degree `-1` nonemptiness is *not* free from level-compact surjectivity
(the finite-layer connecting `δ_U` need not vanish; a counter-model — `G = ℤ/2`,
`A = ℤ[ℤ/2]`, `A'' = ℤ₋` — is recorded in the parent `-3` task).  Nonemptiness is
the load-bearing divisibility/lim¹ argument delivered by the SEPARATE sibling
child `-3-2`; hence the per-object König inputs delivered here are only
`relNegOneFibreFunctor_obj_{compactSpace,t2Space}`.

## Contents

* `relNegOneLayerMap j V` — the `j`-induced finite-layer Tate map
  `Θ⁻¹(G/V,A^V) → Θ⁻¹(G/V,(A'')^V)`, reusing `(negOneColumnMap A A'' j V).τ₃`.
* `relNegOneFibreSet j z V` — the fibre inside `normKer A V`.
* `relNegOneFibreMap_mem` — the norm transition `N_{U/V}` (`normKerTransition`)
  carries the fibre into the fibre, by naturality of the `j`-induced layer map
  (`relNegOneLayerMap_naturality`) plus target coherence
  (`negOneTargetComp_coherent`).
* `relNegOneFibreSet_isClosed` / `..._compactSpace` / `..._t2Space` — per-layer
  closed (hence compact) inside the compact norm kernel (`negOneKer_compactSpace`)
  and Hausdorff (`negOneKer_t2Space`), following the `negOneFibreSet_isClosed`
  coset route adapted to the relative target and using the continuity datum
  `IsContinuousFixedMap`.
* `relNegOneFibreFunctor hlcA j z : OpenNormalSubgroup G ⥤ TopCat` — the inverse
  system, with per-object König inputs
  `relNegOneFibreFunctor_obj_{compactSpace,t2Space}`.

Faithful to `cf:tate-les-lc`(i) / `cf:universal-norms-lc`(ii).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A A'' : Rep.{u} k G}

/-! ## The `j`-induced finite-layer Tate map on `Θ⁻¹` -/

/-- The **`j`-induced finite-layer degree-`(-1)` Tate map**
`Θ⁻¹(G/V,A^V) → Θ⁻¹(G/V,(A'')^V)`, i.e. the right end `τ₃` of the degree-`(-1)`
universal-norm column morphism `negOneColumnMap A A'' j V`.  On the norm kernels
it is the coefficient map `normKerRepMap` modulo the augmentation submodules.  We
reuse the already-built column morphism rather than redefining the `mapQ`. -/
-- blueprint.tex cf:universal-norms-limit / cf:tate-les-lc(i) (`j`-induced Θ⁻¹ map)
noncomputable def relNegOneLayerMap (j : A ⟶ A'') (V : OpenNormalSubgroup G) :
    layerTateNegOne A V →ₗ[k] layerTateNegOne A'' V :=
  (negOneColumnMap A A'' j V).τ₃.hom.toLinearMap

/-- The `j`-image of a norm-kernel element, as a genuine `normKer A'' V` element:
its underlying value is `fixedRepMap j (y)` (which lands in the norm kernel by
`fixedRepMap_mem_normKer`).  This is `normKerRepMap` re-typed against
`normKer A'' V` (rather than `normKerRep A'' V`) so quotient classes live in
`layerTateNegOne A'' V` with a single module instance. -/
-- blueprint.tex cf:universal-norms-limit (`normKerRepMap j` on values = `fixedRepMap j`)
noncomputable def relNegOneCoeff (j : A ⟶ A'') (V : OpenNormalSubgroup G)
    (y : normKer A V) : normKer A'' V :=
  ⟨(fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup),
    fixedRepMap_mem_normKer A A'' j V y.property⟩

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem relNegOneCoeff_val (j : A ⟶ A'') (V : OpenNormalSubgroup G) (y : normKer A V) :
    ((relNegOneCoeff j V y : normKer A'' V) : Rep.quotientToInvariants A'' V.toSubgroup)
      = (fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The `j`-induced layer map computed on a class `mk y`: it is the class of the
coefficient image `relNegOneCoeff j V y` (`= normKerRepMap j y`).  (This is
`Submodule.mapQ_apply` for `τ₃`.) -/
-- blueprint.tex cf:universal-norms-limit (Θ⁻¹-map on a class)
theorem relNegOneLayerMap_mk (j : A ⟶ A'') (V : OpenNormalSubgroup G) (y : normKer A V) :
    relNegOneLayerMap j V (Submodule.Quotient.mk y)
      = Submodule.Quotient.mk (relNegOneCoeff j V y) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the `j`-induced layer map w.r.t. the Tate transition.**  For
`V ≤ U`, the `j`-induced Θ⁻¹ map commutes with the degree-`(-1)` Tate transition
`tateNegOneTransition` on both sides.  Reduces on underlying values to naturality
of `j` w.r.t. the norm transition (`fixedRepMap_layerNormTransition`). -/
-- blueprint.tex cf:tate-les-lc(i) (`j`-induced Θ⁻¹ map natural in the Tate transition)
theorem relNegOneLayerMap_naturality (j : A ⟶ A'') {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (c : layerTateNegOne A V) :
    relNegOneLayerMap j U (tateNegOneTransition (A := A) h c)
      = tateNegOneTransition (A := A'') h (relNegOneLayerMap j V c) := by
  induction c using Submodule.Quotient.induction_on with
  | H y =>
    have hL : tateNegOneTransition (A := A) h (Submodule.Quotient.mk y)
        = Submodule.Quotient.mk (normKerTransition (A := A) h y) := by
      rw [tateNegOneTransition, Submodule.mapQ_apply]
    have hR : tateNegOneTransition (A := A'') h
          (Submodule.Quotient.mk (relNegOneCoeff j V y))
        = Submodule.Quotient.mk
            (normKerTransition (A := A'') h (relNegOneCoeff j V y)) := by
      rw [tateNegOneTransition, Submodule.mapQ_apply]
    rw [hL, relNegOneLayerMap_mk, relNegOneLayerMap_mk, hR]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    rw [relNegOneCoeff_val, normKerTransition_coe, normKerTransition_coe, relNegOneCoeff_val]
    exact Subtype.ext (fixedRepMap_layerNormTransition A A'' j h
        (y : Rep.quotientToInvariants A V.toSubgroup))

/-! ## The relative degree-`(-1)` fibre set -/

/-- The **relative degree-`(-1)` fibre set** inside the norm kernel
`{}_{N_{G/V}}C^V = normKer A V`: the set of `y` whose `j`-induced finite-layer
Tate class `relNegOneLayerMap j V (mk y)` equals the target component `z_V` of a
coherent family `z ∈ tateNegOneLimit A''`.  (When `j = 𝟙` and `A'' = A` this
specializes to the absolute `negOneFibreSet`.) -/
-- blueprint.tex cf:tate-les-lc(i) (relative fibre = (Θ⁻¹-map of j)⁻¹({z_V}) ⊆ 𝔫_G C^V)
def relNegOneFibreSet (j : A ⟶ A'') (z : tateNegOneLimit A'') (V : OpenNormalSubgroup G) :
    Set (normKer A V) :=
  {y | relNegOneLayerMap j V (Submodule.Quotient.mk y) = negOneTargetComp z V}

omit [TotallyDisconnectedSpace G] in
/-- Membership in `relNegOneFibreSet`: the API consumers use instead of unfolding the
definition. -/
theorem mem_relNegOneFibreSet {j : A ⟶ A''} {z : tateNegOneLimit A''}
    {V : OpenNormalSubgroup G} {y : normKer A V} :
    y ∈ relNegOneFibreSet j z V ↔
      relNegOneLayerMap j V (Submodule.Quotient.mk y) = negOneTargetComp z V :=
  Iff.rfl

omit [TotallyDisconnectedSpace G] in
/-- **Transition into the relative fibre.** The norm transition `N_{U/V}`
(`normKerTransition`, `V ≤ U`) takes `relNegOneFibreSet j z V` into
`relNegOneFibreSet j z U`, by naturality of the `j`-induced layer map
(`relNegOneLayerMap_naturality`) together with target coherence
(`negOneTargetComp_coherent`, applied to `z` for `A''`). -/
-- blueprint.tex cf:tate-les-lc(i) (transition well defined into the relative fibre)
theorem relNegOneFibreMap_mem {j : A ⟶ A''} {z : tateNegOneLimit A''}
    {V U : OpenNormalSubgroup G} (h : V ≤ U) {y : normKer A V}
    (hy : y ∈ relNegOneFibreSet j z V) :
    normKerTransition (A := A) h y ∈ relNegOneFibreSet j z U := by
  rw [mem_relNegOneFibreSet] at hy ⊢
  have hmapQ : Submodule.Quotient.mk (normKerTransition (A := A) h y)
      = tateNegOneTransition (A := A) h (Submodule.Quotient.mk y) := by
    rw [tateNegOneTransition, Submodule.mapQ_apply]
  rw [hmapQ, relNegOneLayerMap_naturality, hy, negOneTargetComp_coherent z h]

/-! ## The relative fibre set is closed (hence compact) -/

omit [TotallyDisconnectedSpace G] in
/-- **Closedness (hence compactness) of the relative degree-`(-1)` fibre.**
Following the `negOneFibreSet_isClosed` coset route adapted to the relative
target: fix a representative `w ∈ normKer A'' V` of `z_V` (surjectivity of the
quotient `mk`), so the fibre condition `relNegOneLayerMap j V (mk y) = z_V`
becomes `mk (relNegOneCoeff j V y) = mk w`, i.e.
`fixedRepMap j (y) - w ∈ I_{G/V}(A'')^V = augSub A'' V`.  The fibre is thus the
preimage of the closed set `augSub A'' V` (`augSub_isClosed`) under the continuous
map `y ↦ fixedRepMap j (y) - w`, continuous by the genuine continuity datum
`IsContinuousFixedMap` (`continuous_fixedRepMap`) composed with the norm-kernel
inclusion. -/
-- blueprint.tex cf:tate-les-lc(i) (relative fibre closed: coset of I_{G/V}(A'')^V)
theorem relNegOneFibreSet_isClosed (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hf : IsContinuousFixedMap hlcA hlcA'' j) (z : tateNegOneLimit A'')
    (V : OpenNormalSubgroup G) :
    @IsClosed _ (negOneKerTopology hlcA V) (relNegOneFibreSet j z V) := by
  let tAV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlcA V
  let tA''V : TopologicalSpace (Rep.quotientToInvariants A'' V.toSubgroup) :=
      flexFactorTopology hlcA'' V
  let tK : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  have : IsTopologicalAddGroup (Rep.quotientToInvariants A'' V.toSubgroup) :=
    hlcA''.topologicalAddGroup V.toOpenSubgroup
  -- fix a representative `w` of the target component `z_V`
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (negOneTargetComp z V)
  -- express the fibre as a preimage of the closed augmentation submodule `augSub A'' V`
  have hset : relNegOneFibreSet j z V
      = (fun y : normKer A V =>
          (fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup)
            - (w : Rep.quotientToInvariants A'' V.toSubgroup)) ⁻¹'
              (SetLike.coe (augSub A'' V)) := by
    ext y
    rw [mem_relNegOneFibreSet, Set.mem_preimage, SetLike.mem_coe]
    rw [relNegOneLayerMap_mk, ← hw, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.subtype_apply, AddSubgroupClass.coe_sub, relNegOneCoeff_val]
  rw [hset]
  have hcont : @Continuous _ _ tK tA''V
      (fun y : normKer A V =>
        (fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup)
          - (w : Rep.quotientToInvariants A'' V.toSubgroup)) :=
    ((continuous_fixedRepMap hf V).comp continuous_induced_dom).sub continuous_const
  exact (augSub_isClosed hlcA'' V).preimage hcont

/-! ## The relative degree-`(-1)` fibre functor -/

/-- The relative degree-`(-1)` fibre object as a bundled topological space: the
subspace `↥(relNegOneFibreSet j z V)` of the norm kernel `{}_{N_{G/V}}C^V`, with
the induced level-compact topology. -/
-- blueprint.tex cf:tate-les-lc(i) (relative degree-`(-1)` fibre object)
noncomputable def relNegOneFibreObj (hlcA : IsLevelCompact A) (j : A ⟶ A'')
    (z : tateNegOneLimit A'') (V : OpenNormalSubgroup G) : TopCat.{u} :=
  let : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  TopCat.of ↥(relNegOneFibreSet j z V)

/-- The **relative degree-`(-1)` fibre functor** `F : OpenNormalSubgroup G ⥤ TopCat`,
sending `V ↦ ↥(relNegOneFibreSet j z V)` (with the norm-kernel subspace topology)
and a morphism `V ⟶ U` (`V ≤ U`) to the norm transition `normKerTransition N_{U/V}`
restricted to the fibres — well defined into `relNegOneFibreSet j z U` by
`relNegOneFibreMap_mem`, continuous via `continuous_layerNormTransition`
(`normKerTransition_coe`).  Functoriality (`map_id`, `map_comp`) reduces on
underlying values to `layerNormTransition_self`/`layerNormTransition_comp`, exactly
as the absolute `negOneFibreFunctor` and the relative degree-`0` `relFibreFunctor`. -/
-- blueprint.tex cf:tate-les-lc(i) (relative degree-`(-1)` fibre inverse system)
noncomputable def relNegOneFibreFunctor (hlcA : IsLevelCompact A) (j : A ⟶ A'')
    (z : tateNegOneLimit A'') : OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj V := relNegOneFibreObj hlcA j z V
  map {V U} f :=
    let tV : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
    let tU : TopologicalSpace (normKer A U) := negOneKerTopology hlcA U
    let tVc : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
        flexFactorTopology hlcA V
    let tUc : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
        flexFactorTopology hlcA U
    TopCat.ofHom
      { toFun := fun y =>
          ⟨normKerTransition (A := A) (leOfHom f) y.val,
            relNegOneFibreMap_mem (leOfHom f) y.property⟩
        continuous_toFun := by
          have hfin : Continuous (fun y : ↥(relNegOneFibreSet j z V) =>
              ((normKerTransition (A := A) (leOfHom f) y.val : normKer A U)
                : Rep.quotientToInvariants A U.toSubgroup)) := by
            have hcomp : (fun y : ↥(relNegOneFibreSet j z V) =>
                  ((normKerTransition (A := A) (leOfHom f) y.val : normKer A U)
                    : Rep.quotientToInvariants A U.toSubgroup))
                = (fun a : Rep.quotientToInvariants A V.toSubgroup =>
                    layerNormTransition (A := A) (leOfHom f) a)
                  ∘ (fun y : ↥(relNegOneFibreSet j z V) =>
                      (y.val : Rep.quotientToInvariants A V.toSubgroup)) := by
              funext y; rw [Function.comp_apply, normKerTransition_coe]
            rw [hcomp]
            exact (continuous_layerNormTransition hlcA (leOfHom f)).comp
              (continuous_induced_dom.comp continuous_induced_dom)
          exact (continuous_induced_rng.2 hfin).subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro y
    exact Subtype.ext (Subtype.ext
      (layerNormTransition_self (A := A) (y.val : Rep.quotientToInvariants A U.toSubgroup)))
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro y
    exact Subtype.ext (Subtype.ext
      (layerNormTransition_comp (leOfHom f) (leOfHom g)
        (y.val : Rep.quotientToInvariants A V₁.toSubgroup)).symm)

/-! ## Per-object König inputs (compactness + Hausdorffness) -/

omit [TotallyDisconnectedSpace G] in
/-- Each relative degree-`(-1)` fibre object is a **compact space**: a closed
subset (`relNegOneFibreSet_isClosed`, using the continuity datum
`IsContinuousFixedMap`) of the compact norm kernel (`negOneKer_compactSpace`). -/
-- blueprint.tex cf:tate-les-lc(i) (relative fibre compact)
theorem relNegOneFibreFunctor_obj_compactSpace (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (j : A ⟶ A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j) (z : tateNegOneLimit A'')
    (V : OpenNormalSubgroup G) :
    CompactSpace ((relNegOneFibreFunctor hlcA j z).obj V) := by
  let tK : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  have : @CompactSpace _ tK := negOneKer_compactSpace hlcA V
  have hcompact : @IsCompact _ tK (relNegOneFibreSet j z V) :=
    (relNegOneFibreSet_isClosed hlcA hlcA'' j hf z V).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

omit [TotallyDisconnectedSpace G] in
/-- Each relative degree-`(-1)` fibre object is **Hausdorff** — a subspace of the
Hausdorff norm kernel (`negOneKer_t2Space`). -/
-- blueprint.tex cf:tate-les-lc(i) (relative fibre Hausdorff)
theorem relNegOneFibreFunctor_obj_t2Space (hlcA : IsLevelCompact A) (j : A ⟶ A'')
    (z : tateNegOneLimit A'') (V : OpenNormalSubgroup G) :
    T2Space ((relNegOneFibreFunctor hlcA j z).obj V) := by
  let tK : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  have : @T2Space _ tK := negOneKer_t2Space hlcA V
  exact inferInstanceAs (T2Space ↥(relNegOneFibreSet j z V))

end ClassFieldTheory
