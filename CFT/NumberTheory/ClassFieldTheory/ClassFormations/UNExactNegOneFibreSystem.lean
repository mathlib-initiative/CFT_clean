/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WeakImageDatum

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual


/-!
# Part 9: the *exact* degree-`(-1)` source fibre inverse system for the coherent lift

This module builds the **map-relative, EXACT** degree-`(-1)` norm-coherent fibre
inverse system for a map `j : A ⟶ A''` of level-compact `G`-modules and an
*honest kernel thread* `c ∈ negOneLimit A''`.  It feeds the coherent-lift König
assembly of the surjectivity step (child `…-5-1-3`).

It is the exact analogue of the *Tate* (augmentation) version
`CFT/ClassFormations/UNRelNegOneFibreSystem.lean`, with the finite-layer Tate
quotient equation `Θ⁻¹(j)(mk y) = z_V` (a coset of the augmentation submodule)
replaced by the **exact per-value** equation `j(y) = c_V` (a single point).  The
fibre inside the norm kernel `{}_{N_{G/V}}C^V = normKer A V` is the set of `y`
whose `j`-image *value* equals the target component `c_V ∈ (A'')^V`:

  `exactNegOneFibreSet j c V := { y | fixedRepMap j (y) = c_V }`.

Because the target is a *point* rather than a *submodule*, closedness is strictly
easier than in the Tate version: it is the preimage of the closed singleton
`{c_V}` (the layer `(A'')^V` is Hausdorff, `flexFactorTopology`) under the
continuous map `y ↦ fixedRepMap j (y)`.

## Contents

* `exactNegOneFibreSet j c V` — the exact source fibre inside `normKer A V`.
* `exactNegOneFibreMap_mem` — the norm transition `N_{U/V}` (`normKerTransition`,
  `V ≤ U`) carries the fibre into the fibre, by naturality of `j` w.r.t. the norm
  transition (`fixedRepMap_layerNormTransition`) plus the coherence of the honest
  kernel thread `c` (`layerNormLimit`/`negOneLimit` membership).
* `exactNegOneFibreSet_isClosed` / `..._compactSpace` / `..._t2Space` — per-layer
  closed (hence compact) inside the compact norm kernel (`negOneKer_compactSpace`)
  and Hausdorff (`negOneKer_t2Space`), via the closed-singleton preimage route and
  the continuity datum `IsContinuousFixedMap`.
* `exactNegOneFibreObj` / `exactNegOneFibreFunctor hlcA j c` — the inverse system
  `OpenNormalSubgroup G ⥤ TopCat`, with per-object König inputs
  `exactNegOneFibreFunctor_obj_{compactSpace,t2Space}`.

Faithful to `cf:tate-les-lc`(i) / `cf:universal-norms-lc`(ii).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {A A'' : Rep.{u} k G}

/-! ## The exact degree-`(-1)` source fibre set -/

/-- The **exact degree-`(-1)` source fibre set** inside the norm kernel
`{}_{N_{G/V}}C^V = normKer A V`: the set of `y` whose `j`-image *value*
`fixedRepMap j (y) ∈ (A'')^V` equals the target component `c_V` of an honest
kernel thread `c ∈ negOneLimit A''`.  No augmentation slack — this is the
*exact* equation, cutting out a fibre of a point rather than of a coset. -/
-- blueprint.tex cf:tate-les-lc(i) (exact source fibre = j⁻¹({c_V}) ⊆ 𝔫_G C^V)
def exactNegOneFibreSet (j : A ⟶ A'') (c : negOneLimit A'') (V : OpenNormalSubgroup G) :
    Set (normKer A V) :=
  {y | (fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup)
        = (c.val (OrderDual.toDual V) : Rep.quotientToInvariants A'' V.toSubgroup)}

/-- Membership in the exact source fibre: the defining equation. The intended
unfolding point of `exactNegOneFibreSet`. -/
theorem mem_exactNegOneFibreSet {j : A ⟶ A''} {c : negOneLimit A''}
    {V : OpenNormalSubgroup G} {y : normKer A V} :
    y ∈ exactNegOneFibreSet j c V ↔
      (fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup)
        = (c.val (OrderDual.toDual V) : Rep.quotientToInvariants A'' V.toSubgroup) :=
  Iff.rfl

/-- **Coherence of the honest kernel thread `c`**: for `V ≤ U`, the norm transition
`N_{U/V}` (`layerNormTransition`) carries the component `c_V` to `c_U`, read off
the inverse-limit membership `c ∈ negOneLimit A''` (its `layerNormLimit` clause). -/
-- blueprint.tex cf:universal-norms (c coherent under the norm transition N_{U/V})
theorem exactNegOneTargetComp_coherent (c : negOneLimit A'') {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    layerNormTransition (A := A'') h (c.val (OrderDual.toDual V))
      = c.val (OrderDual.toDual U) :=
  (mem_layerNormLimit A'').mp c.property.1 (OrderDual.toDual_le_toDual.mpr h)

/-- **Transition into the exact source fibre.** The norm transition `N_{U/V}`
(`normKerTransition`, `V ≤ U`) takes `exactNegOneFibreSet j c V` into
`exactNegOneFibreSet j c U`, by naturality of `j` w.r.t. the norm transition
(`fixedRepMap_layerNormTransition`) together with the coherence of the honest
kernel thread `c` (`exactNegOneTargetComp_coherent`). -/
-- blueprint.tex cf:tate-les-lc(i) (transition well defined into the exact fibre)
theorem exactNegOneFibreMap_mem {j : A ⟶ A''} {c : negOneLimit A''}
    {V U : OpenNormalSubgroup G} (h : V ≤ U) {y : normKer A V}
    (hy : y ∈ exactNegOneFibreSet j c V) :
    normKerTransition (A := A) h y ∈ exactNegOneFibreSet j c U := by
  rw [mem_exactNegOneFibreSet] at hy ⊢
  apply Subtype.ext
  rw [normKerTransition_coe,
    fixedRepMap_layerNormTransition A A'' j h (y : Rep.quotientToInvariants A V.toSubgroup), hy]
  exact congrArg (fun t : Rep.quotientToInvariants A'' U.toSubgroup => (t : A''))
    (exactNegOneTargetComp_coherent c h)

/-! ## The exact source fibre set is closed (hence compact) -/

/-- **Closedness (hence compactness) of the exact degree-`(-1)` source fibre.**
Strictly easier than the Tate version: the fibre is the preimage of the CLOSED
SINGLETON `{c_V}` (the target layer `(A'')^V` is Hausdorff, `flexFactorTopology`,
so points are closed) under the continuous map `y ↦ fixedRepMap j (y)`
(`continuous_fixedRepMap hf V` composed with the norm-kernel inclusion). -/
-- blueprint.tex cf:tate-les-lc(i) (exact source fibre closed: preimage of the point c_V)
theorem exactNegOneFibreSet_isClosed (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hf : IsContinuousFixedMap hlcA hlcA'' j) (c : negOneLimit A'')
    (V : OpenNormalSubgroup G) :
    @IsClosed _ (negOneKerTopology hlcA V) (exactNegOneFibreSet j c V) := by
  let tAV : TopologicalSpace (A.quotientToInvariants V.toSubgroup) := flexFactorTopology hlcA V
  let tA''V : TopologicalSpace (A''.quotientToInvariants V.toSubgroup) :=
    flexFactorTopology hlcA'' V
  let tK : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  have : @T2Space _ tA''V := hlcA''.t2Space V.toOpenSubgroup
  -- bind the target component at the clean layer type `(A'')^V` (its raw type
  -- carries `ofDual (toDual V)`, only defeq to `V`)
  obtain ⟨cV, hcV⟩ : ∃ cV : A''.quotientToInvariants V.toSubgroup, cV = c.val (OrderDual.toDual V)
      :=
    ⟨c.val (OrderDual.toDual V), rfl⟩
  -- express the fibre as a preimage of the closed singleton `{c_V}`
  have hset : exactNegOneFibreSet j c V
      = (fun y : normKer A V =>
          (fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup))
        ⁻¹' {cV} := by
    ext y
    rw [mem_exactNegOneFibreSet, Set.mem_preimage, Set.mem_singleton_iff, hcV]
  rw [hset]
  have hcont : @Continuous _ _ tK tA''V
      (fun y : normKer A V =>
        (fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup)) :=
    (continuous_fixedRepMap hf V).comp continuous_induced_dom
  exact (isClosed_singleton (x := cV)).preimage hcont

/-! ## The exact degree-`(-1)` source fibre functor -/

/-- The exact degree-`(-1)` source fibre object as a bundled topological space:
the subspace `↥(exactNegOneFibreSet j c V)` of the norm kernel `{}_{N_{G/V}}C^V`,
with the induced level-compact topology. -/
-- blueprint.tex cf:tate-les-lc(i) (exact degree-`(-1)` source fibre object)
noncomputable def exactNegOneFibreObj (hlcA : IsLevelCompact A) (j : A ⟶ A'')
    (c : negOneLimit A'') (V : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  TopCat.of ↥(exactNegOneFibreSet j c V)

/-- The **exact degree-`(-1)` source fibre functor**
`F : OpenNormalSubgroup G ⥤ TopCat`, sending `V ↦ ↥(exactNegOneFibreSet j c V)`
(with the norm-kernel subspace topology) and a morphism `V ⟶ U` (`V ≤ U`) to the
norm transition `normKerTransition N_{U/V}` restricted to the fibres — well
defined into `exactNegOneFibreSet j c U` by `exactNegOneFibreMap_mem`, continuous
via `continuous_layerNormTransition` (`normKerTransition_coe`).  Functoriality
(`map_id`, `map_comp`) reduces on underlying values to
`layerNormTransition_self`/`layerNormTransition_comp`, exactly as the Tate
`relNegOneFibreFunctor`. -/
-- blueprint.tex cf:tate-les-lc(i) (exact degree-`(-1)` source fibre inverse system)
noncomputable def exactNegOneFibreFunctor (hlcA : IsLevelCompact A) (j : A ⟶ A'')
    (c : negOneLimit A'') : OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj V := exactNegOneFibreObj hlcA j c V
  map {V U} f :=
    letI tV : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
    letI tU : TopologicalSpace (normKer A U) := negOneKerTopology hlcA U
    letI tVc : TopologicalSpace (A.quotientToInvariants V.toSubgroup) := flexFactorTopology hlcA V
    letI tUc : TopologicalSpace (A.quotientToInvariants U.toSubgroup) := flexFactorTopology hlcA U
    TopCat.ofHom
      { toFun := fun y =>
          ⟨normKerTransition (A := A) (leOfHom f) y.val,
            exactNegOneFibreMap_mem (leOfHom f) y.property⟩
        continuous_toFun := by
          have hfin : Continuous (fun y : ↥(exactNegOneFibreSet j c V) =>
              ((normKerTransition (A := A) (leOfHom f) y.val : normKer A U)
                : Rep.quotientToInvariants A U.toSubgroup)) := by
            have hcomp : (fun y : ↥(exactNegOneFibreSet j c V) =>
                  ((normKerTransition (A := A) (leOfHom f) y.val : normKer A U)
                    : Rep.quotientToInvariants A U.toSubgroup))
                = (fun a : Rep.quotientToInvariants A V.toSubgroup =>
                    layerNormTransition (A := A) (leOfHom f) a)
                  ∘ (fun y : ↥(exactNegOneFibreSet j c V) =>
                      (y.val : A.quotientToInvariants V.toSubgroup)) := by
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

/-- Each exact degree-`(-1)` source fibre object is a **compact space**: a closed
subset (`exactNegOneFibreSet_isClosed`, using the continuity datum
`IsContinuousFixedMap`) of the compact norm kernel (`negOneKer_compactSpace`). -/
-- blueprint.tex cf:tate-les-lc(i) (exact source fibre compact)
theorem exactNegOneFibreFunctor_obj_compactSpace (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (j : A ⟶ A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j) (c : negOneLimit A'')
    (V : OpenNormalSubgroup G) :
    CompactSpace ((exactNegOneFibreFunctor hlcA j c).obj V) := by
  let tK : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  have : @CompactSpace _ tK := negOneKer_compactSpace hlcA V
  have hcompact : @IsCompact _ tK (exactNegOneFibreSet j c V) :=
    (exactNegOneFibreSet_isClosed hlcA hlcA'' j hf c V).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- Each exact degree-`(-1)` source fibre object is **Hausdorff** — a subspace of
the Hausdorff norm kernel (`negOneKer_t2Space`). -/
-- blueprint.tex cf:tate-les-lc(i) (exact source fibre Hausdorff)
theorem exactNegOneFibreFunctor_obj_t2Space (hlcA : IsLevelCompact A) (j : A ⟶ A'')
    (c : negOneLimit A'') (V : OpenNormalSubgroup G) :
    T2Space ((exactNegOneFibreFunctor hlcA j c).obj V) := by
  let tK : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  have : @T2Space _ tK := negOneKer_t2Space hlcA V
  exact inferInstanceAs (T2Space ↥(exactNegOneFibreSet j c V))

/-! ## `hlcA''`-free variants consuming the weak image datum

These variants replace the image-term level-compactness `hlcA''` (refuted for
abstract formation modules) and the continuity datum `hj` by a weak image datum
`wd : WeakLevelT2ContMap hlcA j` (per-layer T2 topology on the `A''` layers +
continuity of `fixedRepMap j`, **no** compactness).  The singleton-preimage
closedness argument is unchanged except the target topology/T2 now come from `wd`;
the fibre compactness still comes entirely from `negOneKer_compactSpace hlcA` (the
middle).  The original `hlcA''`-based lemmas are recovered by feeding
`WeakLevelT2ContMap.of_isLevelCompact hj`. -/

/-- **Closedness of the exact source fibre from a weak image datum.**  Identical
to `exactNegOneFibreSet_isClosed` except the target-layer Hausdorff topology and
the continuity of `y ↦ fixedRepMap j (y)` come from the weak image datum `wd`
instead of `hlcA''` + `hj`.  The fibre is the preimage of the closed singleton
`{c_V}` (Hausdorff `wd.topology V`) under the continuous map. -/
-- blueprint.tex cf:tate-les-lc(i) (exact source fibre closed, weak image datum)
theorem exactNegOneFibreSet_isClosed_weakImage (hlcA : IsLevelCompact A)
    (j : A ⟶ A'') (wd : WeakLevelT2ContMap hlcA j) (c : negOneLimit A'')
    (V : OpenNormalSubgroup G) :
    @IsClosed _ (negOneKerTopology hlcA V) (exactNegOneFibreSet j c V) := by
  let tAV : TopologicalSpace (A.quotientToInvariants V.toSubgroup) := flexFactorTopology hlcA V
  let tA''V : TopologicalSpace (Rep.quotientToInvariants A'' V.toSubgroup) := wd.topology V
  let tK : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  have : @T2Space _ tA''V := wd.t2Space V
  obtain ⟨cV, hcV⟩ : ∃ cV : A''.quotientToInvariants V.toSubgroup, cV = c.val (OrderDual.toDual V)
      :=
    ⟨c.val (OrderDual.toDual V), rfl⟩
  have hset : exactNegOneFibreSet j c V
      = (fun y : normKer A V =>
          (fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup))
        ⁻¹' {cV} := by
    ext y
    rw [mem_exactNegOneFibreSet, Set.mem_preimage, Set.mem_singleton_iff, hcV]
  rw [hset]
  have hcont : @Continuous _ _ tK tA''V
      (fun y : normKer A V =>
        (fixedRepMap A A'' j V.toSubgroup).hom (y : Rep.quotientToInvariants A V.toSubgroup)) :=
    (wd.continuous_fixedRepMap V).comp continuous_induced_dom
  exact (isClosed_singleton (x := cV)).preimage hcont

/-- Each exact source fibre object is a **compact space** from a weak image datum:
a closed subset (`exactNegOneFibreSet_isClosed_weakImage`) of the compact norm
kernel (`negOneKer_compactSpace hlcA`, the middle) — no `A''`-layer compactness. -/
-- blueprint.tex cf:tate-les-lc(i) (exact source fibre compact, weak image datum)
theorem exactNegOneFibreFunctor_obj_compactSpace_weakImage (hlcA : IsLevelCompact A)
    (j : A ⟶ A'') (wd : WeakLevelT2ContMap hlcA j) (c : negOneLimit A'')
    (V : OpenNormalSubgroup G) :
    CompactSpace ((exactNegOneFibreFunctor hlcA j c).obj V) := by
  let tK : TopologicalSpace (normKer A V) := negOneKerTopology hlcA V
  have : @CompactSpace _ tK := negOneKer_compactSpace hlcA V
  have hcompact : @IsCompact _ tK (exactNegOneFibreSet j c V) :=
    (exactNegOneFibreSet_isClosed_weakImage hlcA j wd c V).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

end ClassFieldTheory
