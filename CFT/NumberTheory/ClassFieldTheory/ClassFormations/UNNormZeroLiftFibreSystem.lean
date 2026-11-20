/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNRelSourceZeroFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig

/-!
# Part 9 (dual): the degree-`0` norm-zero-lift fibre inverse system inside `\UN_·(A)`

This module builds the compact-cofiltered **fibre-system infrastructure**, living
inside the *layer universal norms* `\UN_V(A) = layerUniversalNorms A V` of the
**middle** module `A`, that feeds the cross-level `hdiv` König engine of the
source degree-`0` surjectivity of the abstract duality theorem
(blueprint.tex `\label{cf:tate-les-lc-surj}`, bp ~7430–7470).

It is the greenfield, **divisibility-FREE**, `[TotallyDisconnectedSpace G]`-FREE
half — definitions + topology only: no `hdiv`, no analytic content, and
(crucially) **no nonemptiness**.  It mirrors the SOURCE degree-`0` fibre system
`sourceZeroFibreSet` (`UNRelSourceZeroFibreSystem.lean`) and the fibre half of the
relative König engine (`UNRelSourceFibreKoenig.lean`), but for the **PAIR
condition** on the MIDDLE module `A` (not the source `A'`):

Given a coherent norm-zero target thread `t = (t_V)` in `\UN_·(A'')`, i.e. a family
`t : (V : OpenNormalSubgroup G) → \UN_V(A'')` that is compatible with the `\UN`-layer
norm transitions (`htcoh : ∀ V U (hh : V ≤ U), unLayerTransition A'' hh (t V) = t U`)
and whose whole-group norm vanishes at every level
(`htnorm : ∀ V, ((unLayerNorm A'' V (t V) : A''^G) : A'') = 0`), we take inside the
compact layer `\UN_V(A)` the fibre of the **pair** of conditions

* the finite-layer norm map `N_V(j) = unNormImageMap A A'' j V` hits the thread
  value `t V`, and
* the whole-group norm `N_{G/V} = unLayerNorm A V` vanishes:

  `normZeroLiftFibreSet A A'' j t V`
     = `{ c : \UN_V(A) | N_V(j)(c) = t V ∧ ((unLayerNorm A V c : A^G) : A) = 0 }`.

Because both constraints are level-compatible (the `N_V(j)` leg by the thread
coherence `htcoh` together with `unNormImageMap_unLayerTransition`; the
whole-group-norm leg by norm transitivity `unLayerNorm_unLayerTransition` into the
level-independent target `A^G`), the family is a compatible inverse system: the
`\UN`-layer norm transition `N_{U/V}` (`unLayerTransition`, `V ≤ U`) carries the
`V`-fibre into the `U`-fibre.  Note `htnorm` is *not* needed for the transition
into the fibre (it is a coherence property of the thread `t` itself); it is carried
as data of the thread interface for downstream use.

## Contents

* `normZeroLiftFibreSet A A'' j t V` — the pair-condition degree-`0`
  norm-zero-lift fibre set inside the compact layer `\UN_V(A)`.
* `normZeroLiftFibreMap_mem` — the `\UN`-layer norm transition `N_{U/V}`
  (`unLayerTransition`, `V ≤ U`) carries the fibre into the `U`-fibre.
* `continuous_normZeroLiftTransition` — the `\UN`-layer norm transition is
  continuous (restriction of `continuous_unLayerTransition`).
* `normZeroLiftFibreSet_isClosed` — closed (hence compact) inside the compact
  `\UN_V(A)`: intersection of the two closed preimages under the continuous
  `N_V(j)` and whole-group-norm legs.
* `normZeroLiftFibreObj` / `normZeroLiftFibreFunctor` — the fibre inverse system
  as a functor `OpenNormalSubgroup G ⥤ TopCat`.
* Per-object König inputs: `normZeroLiftFibreFunctor_obj_compactSpace`,
  `normZeroLiftFibreFunctor_obj_t2Space`.

Nonemptiness (the `hdiv`/`lim¹ = 0` core) is deliberately NOT proved here — it is
the sibling task (which will `depends_on` this one).  No new axioms; sorry-free.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## Coefficient continuity of `N_V(j)` on the `\UN` layers -/

/-- **Coefficient continuity of `N_V(j)`** for the `unLayerTopology` layers: the
underlying map `Subtype.val ∘ N_V(j) = fixedRepMap j ∘ Subtype.val`
(`unNormImageMap_coe`) is continuous.  (A local re-derivation, kept here to avoid
importing the heavier residual-thread modules that also provide it, keeping this
fibre module lightweight.) -/
-- blueprint.tex cf:tate-les-lc(i) (coefficient continuity of `N_V(j)`)
theorem continuous_normZeroLiftUnNormImage {A A'' : Rep k G} (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') {j : A ⟶ A''} (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (V : OpenNormalSubgroup G) :
    @Continuous _ _ (unLayerTopology hlcA V) (unLayerTopology hlcA'' V)
      (unNormImageMap A A'' j V) := by
  let tA : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
    hlcA.topology V.toOpenSubgroup
  let tA'' : TopologicalSpace (Rep.quotientToInvariants A'' V.toSubgroup) :=
    hlcA''.topology V.toOpenSubgroup
  refine continuous_induced_rng.2 ?_
  have hcont : @Continuous _ _ (unLayerTopology hlcA V) tA''
      ((fixedRepMap A A'' j V.toSubgroup).hom.toLinearMap ∘
        (Subtype.val : ↥(layerUniversalNorms A V) → Rep.quotientToInvariants A V.toSubgroup)) :=
    (continuous_fixedRepMap hj V).comp
      (@continuous_induced_dom _ _
        (Subtype.val : ↥(layerUniversalNorms A V) → Rep.quotientToInvariants A V.toSubgroup) tA)
  refine hcont.congr (fun x => ?_)
  exact (unNormImageMap_coe A A'' j V x).symm

/-! ## The middle degree-`0` norm-zero-lift fibre set `normZeroLiftFibreSet` -/

/-- The **degree-`0` norm-zero-lift fibre set** inside the compact layer
`\UN_V(A) = layerUniversalNorms A V`: the set of `c ∈ \UN_V(A)` satisfying the PAIR
condition — the finite-layer norm map `N_V(j) = unNormImageMap A A'' j V` hits the
coherent thread value `t V ∈ \UN_V(A'')`, **and** the whole-group norm
`N_{G/V}(c) = unLayerNorm A V c ∈ A^G` has underlying `A`-value `0`. -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 pair-condition norm-zero-lift fibre in `\UN_V(A)`)
def normZeroLiftFibreSet (A A'' : Rep k G) (j : A ⟶ A'')
    (t : (V : OpenNormalSubgroup G) → layerUniversalNorms A'' V)
    (V : OpenNormalSubgroup G) : Set ↥(layerUniversalNorms A V) :=
  {c | unNormImageMap A A'' j V c = t V
        ∧ ((unLayerNorm A V c : invariants A.ρ) : A) = 0}

/-- Membership in `normZeroLiftFibreSet`: the pair condition. The API consumers rewrite
with instead of unfolding the definition. -/
theorem mem_normZeroLiftFibreSet {A A'' : Rep k G} {j : A ⟶ A''}
    {t : (V : OpenNormalSubgroup G) → layerUniversalNorms A'' V}
    {V : OpenNormalSubgroup G} {c : ↥(layerUniversalNorms A V)} :
    c ∈ normZeroLiftFibreSet A A'' j t V ↔
      unNormImageMap A A'' j V c = t V ∧ ((unLayerNorm A V c : invariants A.ρ) : A) = 0 :=
  Iff.rfl

/-- `normZeroLiftFibreSet` as the intersection of its two legs. -/
theorem normZeroLiftFibreSet_eq_inter (A A'' : Rep k G) (j : A ⟶ A'')
    (t : (V : OpenNormalSubgroup G) → layerUniversalNorms A'' V)
    (V : OpenNormalSubgroup G) :
    normZeroLiftFibreSet A A'' j t V
      = {c : ↥(layerUniversalNorms A V) | unNormImageMap A A'' j V c = t V}
        ∩ {c : ↥(layerUniversalNorms A V) |
            ((unLayerNorm A V c : invariants A.ρ) : A) = 0} :=
  rfl

/-- **Transition into the norm-zero-lift fibre / monotonicity.**  For `V ≤ U` the
`\UN`-layer norm transition `N_{U/V}` (`unLayerTransition`) carries
`normZeroLiftFibreSet A A'' j t V` into `normZeroLiftFibreSet A A'' j t U`:

* the `N_V(j)` leg is preserved by `unNormImageMap_unLayerTransition` (`N(j)`
  commutes with the norm transitions) together with the thread coherence `htcoh`
  (`N_{U/V}(t V) = t U`);
* the whole-group-norm leg is preserved by norm transitivity
  `unLayerNorm_unLayerTransition` into the level-independent target `A^G`
  (`N_{G/U}(N_{U/V} c) = N_{G/V}(c) = 0`).

(`htnorm` is not needed here; it is carried as a coherence datum of the thread.) -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 norm-zero-lift fibre transition)
theorem normZeroLiftFibreMap_mem {A A'' : Rep k G} {j : A ⟶ A''}
    {t : (V : OpenNormalSubgroup G) → layerUniversalNorms A'' V}
    (htcoh : ∀ (V U : OpenNormalSubgroup G) (hh : V ≤ U),
      unLayerTransition A'' hh (t V) = t U)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) {c : ↥(layerUniversalNorms A V)}
    (hc : c ∈ normZeroLiftFibreSet A A'' j t V) :
    unLayerTransition A h c ∈ normZeroLiftFibreSet A A'' j t U := by
  rw [mem_normZeroLiftFibreSet] at hc ⊢
  obtain ⟨h1, h2⟩ := hc
  refine ⟨?_, ?_⟩
  · rw [unNormImageMap_unLayerTransition, h1]
    exact htcoh V U h
  · rw [unLayerNorm_unLayerTransition]
    exact h2

/-- **Continuity of the `\UN`-layer norm transition on the norm-zero-lift fibres.**
For `V ≤ U`, the norm transition `N_{U/V}` (`unLayerTransition`) is continuous for
the level-compact subspace topologies on `\UN_V(A)`, `\UN_U(A)` — this is exactly
`continuous_unLayerTransition` (`UNRelSourceZeroFibreSystem.lean`), restated for
the middle module. -/
-- blueprint.tex cf:tate-les-lc-surj (continuity of `N_{U/V}` on `\UN`, norm-zero-lift fibres)
theorem continuous_normZeroLiftTransition {A : Rep k G} (hlcA : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @Continuous _ _ (unLayerTopology hlcA V) (unLayerTopology hlcA U)
      (unLayerTransition A h) :=
  continuous_unLayerTransition hlcA h

/-- **Closedness (hence compactness) of the norm-zero-lift fibre** inside the
compact layer `\UN_V(A)`.  The fibre is the intersection of two closed sets:

* the `N_V(j)`-leg set `{c | N_V(j)(c) = t V}` is the preimage of the closed
  singleton `{t V}` in the Hausdorff `\UN_V(A'')` under the continuous `N_V(j)`
  (`continuous_normZeroLiftUnNormImage`);
* the whole-group-norm leg `{c | ((N_{G/V}(c) : A^G) : A) = 0}` is the preimage,
  under the continuous whole-group norm `c ↦ layerNorm A V (c : A^V)`
  (`layerNorm_continuous`), of the closed subsingleton value-set
  `{e : A^V | (e : A) = 0}` in the Hausdorff layer `A^V` (`hlcA.t2Space`). -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 norm-zero-lift fibre closed in compact `\UN_V(A)`)
theorem normZeroLiftFibreSet_isClosed {A A'' : Rep k G} (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') {j : A ⟶ A''} (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (t : (V : OpenNormalSubgroup G) → layerUniversalNorms A'' V)
    (V : OpenNormalSubgroup G) :
    @IsClosed _ (unLayerTopology hlcA V) (normZeroLiftFibreSet A A'' j t V) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlcA V
  let tLV : TopologicalSpace ↥(layerUniversalNorms A V) := unLayerTopology hlcA V
  let tA'' : TopologicalSpace (Rep.quotientToInvariants A'' V.toSubgroup) :=
    flexFactorTopology hlcA'' V
  let tLV'' : TopologicalSpace ↥(layerUniversalNorms A'' V) := unLayerTopology hlcA'' V
  have : @T2Space _ tV := hlcA.t2Space V.toOpenSubgroup
  have : @T2Space _ tA'' := hlcA''.t2Space V.toOpenSubgroup
  have : @T2Space _ tLV'' :=
    inferInstanceAs (@T2Space ↥(layerUniversalNorms A'' V) tLV'')
  -- Leg 1: `{c | N_V(j)(c) = t V}` is closed (preimage of a closed singleton).
  have hleg1 : @IsClosed _ tLV
      {c : ↥(layerUniversalNorms A V) | unNormImageMap A A'' j V c = t V} := by
    have hpre :=
      (@isClosed_singleton _ tLV'' _ (t V)).preimage
        (continuous_normZeroLiftUnNormImage hlcA hlcA'' hj V)
    convert hpre using 1
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  -- Leg 2: `{c | ((N_{G/V}(c) : A^G) : A) = 0}` is closed (preimage of a closed
  -- subsingleton value-set under the continuous whole-group norm).
  have hsub : @IsClosed _ tV
      {e : Rep.quotientToInvariants A V.toSubgroup | (e : A) = (0 : A)} := by
    apply Set.Subsingleton.isClosed
    intro x hx y hy
    simp only [Set.mem_ofPred_eq] at hx hy
    exact Subtype.ext (by rw [hx, hy])
  have hcont : @Continuous _ _ tLV tV
      (fun c : ↥(layerUniversalNorms A V) =>
        layerNorm A V (c : Rep.quotientToInvariants A V.toSubgroup)) :=
    (layerNorm_continuous hlcA V).comp continuous_subtypeVal
  have hleg2 : @IsClosed _ tLV
      {c : ↥(layerUniversalNorms A V) | ((unLayerNorm A V c : invariants A.ρ) : A) = 0} := by
    have hpre := hsub.preimage hcont
    convert hpre using 1
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [unLayerNorm_coe]
  -- The fibre is the intersection of the two closed legs.
  rw [normZeroLiftFibreSet_eq_inter]
  exact hleg1.inter hleg2

/-! ## The norm-zero-lift fibre functor `normZeroLiftFibreFunctor` -/

/-- The norm-zero-lift fibre object as a bundled topological space: the subspace
`↥(normZeroLiftFibreSet A A'' j t V)` of the compact layer `\UN_V(A)`, with the
level-compact subspace topology (`unLayerTopology`). -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 norm-zero-lift fibre object)
noncomputable def normZeroLiftFibreObj {A A'' : Rep k G} (hlcA : IsLevelCompact A)
    (j : A ⟶ A'') (t : (V : OpenNormalSubgroup G) → layerUniversalNorms A'' V)
    (V : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace ↥(layerUniversalNorms A V) := unLayerTopology hlcA V
  TopCat.of ↥(normZeroLiftFibreSet A A'' j t V)

/-- The **norm-zero-lift fibre functor** `F : OpenNormalSubgroup G ⥤ TopCat`,
`V ↦ ↥(normZeroLiftFibreSet A A'' j t V)`, with the `\UN`-layer norm transitions
`N_{U/V}` (`unLayerTransition`) restricted to the fibres — well defined by
`normZeroLiftFibreMap_mem` (using the thread coherence `htcoh`), continuous by
`continuous_normZeroLiftTransition`.  Functoriality is
`layerNormTransition_self`/`_comp` (through `unLayerTransition_coe`). -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 norm-zero-lift fibre inverse system)
noncomputable def normZeroLiftFibreFunctor {A A'' : Rep k G} (hlcA : IsLevelCompact A)
    (j : A ⟶ A'') {t : (V : OpenNormalSubgroup G) → layerUniversalNorms A'' V}
    (htcoh : ∀ (V U : OpenNormalSubgroup G) (hh : V ≤ U),
      unLayerTransition A'' hh (t V) = t U) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj V := normZeroLiftFibreObj hlcA j t V
  map {V U} f :=
    letI tLV : TopologicalSpace ↥(layerUniversalNorms A V) := unLayerTopology hlcA V
    letI tLU : TopologicalSpace ↥(layerUniversalNorms A U) := unLayerTopology hlcA U
    TopCat.ofHom
      { toFun := fun c =>
          ⟨unLayerTransition A (leOfHom f) c.val,
            normZeroLiftFibreMap_mem htcoh (leOfHom f) c.property⟩
        continuous_toFun :=
          ((continuous_normZeroLiftTransition hlcA (leOfHom f)).comp
            continuous_subtypeVal).subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro c
    exact Subtype.ext (Subtype.ext
      (layerNormTransition_self (A := A) (c.val : Rep.quotientToInvariants A U.toSubgroup)))
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro c
    exact Subtype.ext (Subtype.ext
      (layerNormTransition_comp (leOfHom f) (leOfHom g)
        (c.val : Rep.quotientToInvariants A V₁.toSubgroup)).symm)

/-! ## Per-object König inputs -/

/-- Each norm-zero-lift fibre object is a **compact space** — a closed subset
(`normZeroLiftFibreSet_isClosed`) of the compact layer `\UN_V(A)`, which is itself
a closed subset (`layerUniversalNorms_isClosed`) of the compact layer `A^V`
(`hlcA.compactSpace`). -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 norm-zero-lift fibre compact)
theorem normZeroLiftFibreFunctor_obj_compactSpace {A A'' : Rep k G}
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'') {j : A ⟶ A''}
    (hj : IsContinuousFixedMap hlcA hlcA'' j)
    {t : (V : OpenNormalSubgroup G) → layerUniversalNorms A'' V}
    (htcoh : ∀ (V U : OpenNormalSubgroup G) (hh : V ≤ U),
      unLayerTransition A'' hh (t V) = t U)
    (V : OpenNormalSubgroup G) :
    CompactSpace ((normZeroLiftFibreFunctor hlcA j htcoh).obj V) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlcA V
  let tLV : TopologicalSpace ↥(layerUniversalNorms A V) := unLayerTopology hlcA V
  have : @CompactSpace _ tV := hlcA.compactSpace V.toOpenSubgroup
  have hLclosed : @IsClosed _ tV (SetLike.coe (layerUniversalNorms A V)) :=
    layerUniversalNorms_isClosed hlcA V
  have hLcompact : @CompactSpace _ tLV :=
    isCompact_iff_compactSpace.mp hLclosed.isCompact
  have hfibcompact : @IsCompact _ tLV (normZeroLiftFibreSet A A'' j t V) :=
    (normZeroLiftFibreSet_isClosed hlcA hlcA'' hj t V).isCompact
  exact isCompact_iff_compactSpace.mp hfibcompact

/-- Each norm-zero-lift fibre object is **Hausdorff** — a subspace of the Hausdorff
layer `\UN_V(A) ⊆ A^V` (`hlcA.t2Space`). -/
-- blueprint.tex cf:tate-les-lc-surj (degree-0 norm-zero-lift fibre Hausdorff)
theorem normZeroLiftFibreFunctor_obj_t2Space {A A'' : Rep k G}
    (hlcA : IsLevelCompact A) {j : A ⟶ A''}
    {t : (V : OpenNormalSubgroup G) → layerUniversalNorms A'' V}
    (htcoh : ∀ (V U : OpenNormalSubgroup G) (hh : V ≤ U),
      unLayerTransition A'' hh (t V) = t U)
    (V : OpenNormalSubgroup G) :
    T2Space ((normZeroLiftFibreFunctor hlcA j htcoh).obj V) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlcA V
  have : @T2Space _ tV := hlcA.t2Space V.toOpenSubgroup
  let tLV : TopologicalSpace ↥(layerUniversalNorms A V) := unLayerTopology hlcA V
  have : @T2Space _ tLV := inferInstanceAs (@T2Space ↥(layerUniversalNorms A V) tLV)
  exact inferInstanceAs (T2Space ↥(normZeroLiftFibreSet A A'' j t V))

end ClassFieldTheory
