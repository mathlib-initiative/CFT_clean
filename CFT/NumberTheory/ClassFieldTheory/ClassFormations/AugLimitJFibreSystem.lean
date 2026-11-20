/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneNormImageProductFibre


/-!
# Part 9: the augmentation `j`-fibre inverse system for `cf:flexibility` (`i = -1`)

This module assembles the **augmentation `j`-fibre inverse system** feeding the
cofiltered-limit (König) proof of `transitionDelta_augLift_exists`
(`CFT/ClassFormations/TransitionNormColumnDeltaMap.lean`,
`blueprint.tex` `\label{cf:flexibility}`, `i = -1`): the augmentation-limit
surjectivity of the top map `I_G A → I_G A''` induced by a map
`j : A ⟶ A''` of level-compact `G`-modules.

Fix a level-compact left-exact `0 → A' →ⁱ A →ʲ A''`, `hUN : UNSurjHyp A A'' j`,
and a coherent augmentation-limit family `x'' ∈ augLimit A''` (a member of
`layerNormLimit A''` all of whose components lie in the augmentation submodules;
so each `x''_V = x'' (toDual V) ∈ augSub A'' V`).

Unlike the *Tate-quotient* relative degree-`(-1)` fibre system
`relNegOneFibreFunctor` (`CFT/ClassFormations/UNRelNegOneFibreSystem.lean`),
whose fibre inside `normKer A V` matches a *class* `mod I_{G/V}(A'')^V`, the fibre
here is at the **value level** inside the augmentation submodule itself: the
preimage of the *value* `x''_V ∈ augSub A'' V` under the `j`-induced layer map
`fixedRepMap j : A^V → (A'')^V`.

## Index category

The index category is `OpenNormalSubgroup G` with the order category structure
(`Preorder.smallCategory`): a morphism `V ⟶ U` is `V ≤ U`, so the functor runs in
the covariant norm direction `N_{U/V}` (`layerNormTransition`) and sections are
coherent norm families, exactly as in `negOneFibreFunctor` /
`relNegOneFibreFunctor`. As a `SemilatticeInf` it is `IsCofilteredOrEmpty` — all
the König lemma needs.

## Contents

* `augJFibreSet j x'' V := { a ∈ augSub A V | fixedRepMap j (a) = x''_V }` — the
  fibre inside the finite augmentation layer `augSub A V ⊆ (A)^V`.
* `augJFibreSet_map_mem` — the norm transition `layerNormTransition (h : V ≤ U)`
  carries `augJFibreSet j x'' V` into `augJFibreSet j x'' U`
  (`layerNormTransition_augSub_le` keeps it augmentation; naturality of the
  `j`-induced layer map `fixedRepMap_layerNormTransition` plus coherence of `x''`
  keep it in the fibre).
* `augSub_compactSpace` / `augSub_t2Space` — the finite augmentation layer
  `augSub A V` is compact Hausdorff for the subspace topology `flexAugTopology`
  (closed in the compact Hausdorff layer `(A)^V`, `augSub_isClosed`).
* `augJFibreSet_isClosed` — each fibre is closed (preimage of a point under the
  continuous `fixedRepMap j` restricted to `augSub A V`).
* `augJFibreObj` / `augJFibreFunctor : OpenNormalSubgroup G ⥤ TopCat` — the
  subspace `↥(augJFibreSet j x'' V)` with the `flexAugTopology` subspace topology,
  and a morphism `V ⟶ U` acting by the restricted norm transition.
* Per-object König inputs `augJFibreFunctor_obj_{compactSpace,t2Space,nonempty}`.
  The per-level nonemptiness — the **per-level augmentation preimage**: every
  `x''_V ∈ augSub A'' V` has an `augSub A V`-preimage under `fixedRepMap j`,
  threading the cofinal `\UN`-surjective refinement `exists_cofinal_unNormImageSurj`
  of `hUN` — is the load-bearing content (`augJFibreSet_nonempty`). It is now
  proved in full: decompose `x''_W` (the `W`-component at a cofinal
  `\UN`-surjective `W ≤ V`, coherent to `x''_V`) as an augmentation of universal
  norms of `A''` via `productFibre_assembly`, lift each universal-norm
  coefficient through `N_W(j) = unNormImageMap` (surjective at `W`), reassemble
  the augmentation lift `a_W ∈ augSub A W`, and transport it up to `V` along
  `N_{V/W}` (`layerNormTransition_augSub_le`, `fixedRepMap_layerNormTransition`),
  exactly as `NegOneFibreNonemptyBelowBarrier` handles the relative degree-`(-1)`
  fibre nonemptiness.

## Firewall

Imports only `NegOneFibreSystem`, `LevelCompactMap`, `FlexibleFamilyResidual`,
`UniversalNormColumns`, `UNSurjectivityColumn`, and `NegOneNormImageProductFibre`
(the product-space augmentation assembly `productFibre_assembly`), all transitively
clean of the seven forbidden negative-descent modules
(`TateLESThreadSourceVanish`, `UNRelNegOneFibreCofinal`,
`NegOneNormImageProductDescent`, `NegOneUniversalNormDescentML`,
`NegOneNormPreimageASubStep2`, `NegOneNormKernelMLCore`,
`NegOneFibreNonemptyBelowBarrier`). No axioms, no `sorry`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A A'' : Rep.{u} k G}

/-! ## Compactness and Hausdorffness of the augmentation layer -/

omit [TotallyDisconnectedSpace G] in
/-- **The augmentation layer `I_{G/V}(A)^V = augSub A V` is a compact space** for
the subspace topology `flexAugTopology hlc V`: it is closed (`augSub_isClosed`) in
the compact Hausdorff layer `(A)^V`. -/
-- blueprint.tex cf:flexibility (Ã-augmentation layer compact, i = -1)
theorem augSub_compactSpace (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G) :
    @CompactSpace _ (flexAugTopology hlc V) := by
  let tVc : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlc V
  have : T2Space (Rep.quotientToInvariants A V.toSubgroup) := hlc.t2Space V.toOpenSubgroup
  have : CompactSpace (Rep.quotientToInvariants A V.toSubgroup) := hlc.compactSpace V.toOpenSubgroup
  exact isCompact_iff_compactSpace.mp (augSub_isClosed hlc V).isCompact

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The augmentation layer is Hausdorff** for the subspace topology
`flexAugTopology hlc V` — a subspace of the Hausdorff layer `(A)^V`. -/
-- blueprint.tex cf:flexibility (Ã-augmentation layer Hausdorff, i = -1)
theorem augSub_t2Space (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G) :
    @T2Space _ (flexAugTopology hlc V) := by
  let tVc : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlc V
  have : T2Space (Rep.quotientToInvariants A V.toSubgroup) := hlc.t2Space V.toOpenSubgroup
  exact T2Space.of_injective_continuous
    (f := fun a : augSub A V => (a : Rep.quotientToInvariants A V.toSubgroup))
    Subtype.coe_injective continuous_induced_dom

/-! ## The augmentation `j`-fibre set -/

/-- The target `V`-component `x''_V = x'' (toDual V) ∈ (A'')^V` of a coherent
augmentation-limit family `x''`, with its type pinned to the non-dual layer
`Rep.quotientToInvariants A'' V.toSubgroup` (so downstream instance resolution finds the level
topology `flexFactorTopology hlc'' V`). -/
-- blueprint.tex cf:flexibility (target component x''_V)
def augJTarget
    (x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup)
    (V : OpenNormalSubgroup G) : Rep.quotientToInvariants A'' V.toSubgroup :=
  x (OrderDual.toDual V)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `augJTarget x V` is the component of `x` at `toDual V` (the unfolding point of
`augJTarget`). -/
theorem augJTarget_apply
    (x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup)
    (V : OpenNormalSubgroup G) : augJTarget x V = x (OrderDual.toDual V) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Coherence of the target components**: for `x'' ∈ layerNormLimit A''` and `V ≤ U`,
the norm transition `N_{U/V}` takes `x''_V` to `x''_U`. -/
theorem layerNormTransition_augJTarget
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup}
    (hx : x ∈ layerNormLimit A'') {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    layerNormTransition (A := A'') h (augJTarget x V) = augJTarget x U := by
  rw [layerNormLimit, mem_AddInvLim] at hx
  have hmem := hx (OrderDual.toDual_le_toDual.mpr h)
  rw [LinearMap.toAddMonoidHom_coe] at hmem
  rw [augJTarget_apply, augJTarget_apply]
  exact hmem

/-- The **augmentation `j`-fibre set** inside the finite augmentation layer
`I_{G/V}(A)^V = augSub A V`: the set of `a` whose `j`-induced layer image
`fixedRepMap j (a) ∈ (A'')^V` equals the target component
`x''_V = x'' (toDual V)` of a coherent augmentation-limit family
`x'' ∈ augLimit A''`. -/
-- blueprint.tex cf:flexibility (augmentation j-fibre = fixedRepMap j ⁻¹({x''_V}) ⊆ I_{G/V}(A)^V)
def augJFibreSet (j : A ⟶ A'')
    (x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup)
    (V : OpenNormalSubgroup G) : Set (augSub A V) :=
  {a | (fixedRepMap A A'' j V.toSubgroup).hom (a : Rep.quotientToInvariants A V.toSubgroup)
        = augJTarget x V}

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Membership in the augmentation `j`-fibre set (the unfolding point of `augJFibreSet`). -/
theorem mem_augJFibreSet {j : A ⟶ A''}
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup}
    {V : OpenNormalSubgroup G} {a : augSub A V} :
    a ∈ augJFibreSet j x V ↔
      (fixedRepMap A A'' j V.toSubgroup).hom (a : Rep.quotientToInvariants A V.toSubgroup)
        = augJTarget x V :=
  Iff.rfl

omit [TotallyDisconnectedSpace G] in
/-- **Transition into the augmentation `j`-fibre.** The norm transition `N_{U/V}`
(`layerNormTransition`, `V ≤ U`) takes `augJFibreSet j x'' V` into
`augJFibreSet j x'' U`: it keeps the element in the augmentation submodule
(`layerNormTransition_augSub_le`), and by naturality of the `j`-induced layer map
(`fixedRepMap_layerNormTransition`) together with the coherence of `x''` under the
norm transition (read off `x'' ∈ layerNormLimit A''`), the fibre condition is
preserved: `fixedRepMap j (N_{U/V} a) = N_{U/V}(fixedRepMap j a) = N_{U/V} x''_V
= x''_U`. -/
-- blueprint.tex cf:flexibility (transition well defined into the augmentation j-fibre)
theorem augJFibreSet_map_mem (j : A ⟶ A'')
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup}
    (hx : x ∈ layerNormLimit A'') {V U : OpenNormalSubgroup G} (h : V ≤ U)
    {a : augSub A V} (ha : a ∈ augJFibreSet j x V) :
    (⟨layerNormTransition (A := A) h (a : Rep.quotientToInvariants A V.toSubgroup),
        layerNormTransition_augSub_le h
          (a : Rep.quotientToInvariants A V.toSubgroup) a.property⟩ : augSub A U)
      ∈ augJFibreSet j x U := by
  rw [mem_augJFibreSet] at ha ⊢
  -- naturality of the `j`-induced layer map w.r.t. the norm transition
  have hnat : (fixedRepMap A A'' j U.toSubgroup).hom
        (layerNormTransition (A := A) h (a : Rep.quotientToInvariants A V.toSubgroup))
      = layerNormTransition (A := A'') h
          ((fixedRepMap A A'' j V.toSubgroup).hom (a : Rep.quotientToInvariants A V.toSubgroup)) :=
    Subtype.ext (fixedRepMap_layerNormTransition A A'' j h
        (a : Rep.quotientToInvariants A V.toSubgroup))
  rw [hnat, ha, layerNormTransition_augJTarget hx h]

/-! ## The augmentation `j`-fibre set is closed -/

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Closedness of the augmentation `j`-fibre.** The fibre is the preimage of the
point `{x''_V}` under the map `a ↦ fixedRepMap j (a)`, continuous from the
augmentation layer `augSub A V` (subspace topology `flexAugTopology`) into the
Hausdorff layer `(A'')^V` (the continuity datum `IsContinuousFixedMap`
`continuous_fixedRepMap` composed with the inclusion `augSub A V ↪ (A)^V`); a point
is closed in the Hausdorff target. -/
-- blueprint.tex cf:flexibility (augmentation j-fibre closed)
theorem augJFibreSet_isClosed (hlc : IsLevelCompact A) (hlc'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hf : IsContinuousFixedMap hlc hlc'' j)
    (x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup)
    (V : OpenNormalSubgroup G) :
    @IsClosed _ (flexAugTopology hlc V) (augJFibreSet j x V) := by
  let tVaug : TopologicalSpace (augSub A V) := flexAugTopology hlc V
  let tVc : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlc V
  let tV''c : TopologicalSpace (Rep.quotientToInvariants A'' V.toSubgroup) :=
    flexFactorTopology hlc'' V
  have : T2Space (Rep.quotientToInvariants A'' V.toSubgroup) := hlc''.t2Space V.toOpenSubgroup
  have hcont : @Continuous _ _ tVaug tV''c
      (fun a : augSub A V =>
        (fixedRepMap A A'' j V.toSubgroup).hom (a : Rep.quotientToInvariants A V.toSubgroup)) :=
    (continuous_fixedRepMap hf V).comp continuous_induced_dom
  have hset : augJFibreSet j x V
      = (fun a : augSub A V =>
          (fixedRepMap A A'' j V.toSubgroup).hom (a : Rep.quotientToInvariants A V.toSubgroup))
        ⁻¹' {augJTarget x V} := by
    ext a
    rw [mem_augJFibreSet, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hset]
  exact (isClosed_singleton (x := augJTarget x V)).preimage hcont

/-! ## The augmentation `j`-fibre functor -/

/-- The augmentation `j`-fibre object as a bundled topological space: the subspace
`↥(augJFibreSet j x'' V)` of the augmentation layer `augSub A V`, with the induced
`flexAugTopology` subspace topology. -/
-- blueprint.tex cf:flexibility (augmentation j-fibre object)
-- Tagged (as `FlexibleFamily.flexTateZeroFibreObj`): `TopCat.of` the known subspace
-- `↥(augJFibreSet j x V)`, a transparent wrapper; consumers read section components as
-- elements of `augSub A V`.
@[implicit_reducible]
noncomputable def augJFibreObj (hlc : IsLevelCompact A) (j : A ⟶ A'')
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup}
    (_hx : x ∈ augLimit A'') (V : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace (augSub A V) := flexAugTopology hlc V
  TopCat.of ↥(augJFibreSet j x V)

/-- The **augmentation `j`-fibre functor** `F : OpenNormalSubgroup G ⥤ TopCat`,
sending `V ↦ ↥(augJFibreSet j x'' V)` (with the `flexAugTopology` subspace
topology) and a morphism `V ⟶ U` (`V ≤ U`) to the norm transition
`layerNormTransition N_{U/V}` restricted to the fibres — well defined into
`augJFibreSet j x'' U` by `augJFibreSet_map_mem`, continuous via
`continuous_layerNormTransition`. Functoriality (`map_id`, `map_comp`) reduces on
underlying values to `layerNormTransition_self`/`layerNormTransition_comp`, exactly
as `negOneFibreFunctor` / `relNegOneFibreFunctor`. -/
-- blueprint.tex cf:flexibility (augmentation j-fibre inverse system, i = -1)
-- Tagged (as `FlexibleFamily.flexTateZeroFibreFunctor`): `Functor.mk` of the known objects
-- `augJFibreObj` and the known restricted norm transitions (laws are Props).
@[implicit_reducible]
noncomputable def augJFibreFunctor (hlc : IsLevelCompact A) (j : A ⟶ A'')
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup}
    (hx : x ∈ augLimit A'') : OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj V := augJFibreObj hlc j hx V
  map {V U} f :=
    letI tVaug : TopologicalSpace (augSub A V) := flexAugTopology hlc V
    letI tUaug : TopologicalSpace (augSub A U) := flexAugTopology hlc U
    letI tVc : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      flexFactorTopology hlc V
    letI tUc : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      flexFactorTopology hlc U
    TopCat.ofHom
      { toFun := fun y =>
          ⟨⟨layerNormTransition (A := A) (leOfHom f)
              (y.val : Rep.quotientToInvariants A V.toSubgroup),
              layerNormTransition_augSub_le (leOfHom f)
                (y.val : Rep.quotientToInvariants A V.toSubgroup) y.val.property⟩,
            augJFibreSet_map_mem j hx.1 (leOfHom f) y.property⟩
        continuous_toFun := by
          -- continuity checked on underlying `(A)^U`-values through the induced topologies
          have hc1 : @Continuous _ _ _ tVaug
              (fun y : ↥(augJFibreSet j x V) => (y.val : augSub A V)) :=
            continuous_induced_dom
          have hc2 : @Continuous _ _ tVaug tVc
              (fun a : augSub A V => (a : Rep.quotientToInvariants A V.toSubgroup)) :=
            continuous_induced_dom
          have hval : @Continuous _ _ _ tUc
              (fun y : ↥(augJFibreSet j x V) =>
                layerNormTransition (A := A) (leOfHom f)
                  ((y.val : augSub A V) : Rep.quotientToInvariants A V.toSubgroup)) :=
            (continuous_layerNormTransition hlc (leOfHom f)).comp (hc2.comp hc1)
          exact (hval.subtype_mk _).subtype_mk _ }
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

/-! ## Per-object König inputs -/

-- `hf` is part of the `port-source` statement but the proof does not use it (rule 5).
set_option linter.unusedVariables false in
omit [TotallyDisconnectedSpace G] in
/-- **Per-level augmentation preimage** (the load-bearing surjectivity content).
For a coherent augmentation-limit family `x'' ∈ augLimit A''` and every open normal
`V`, the augmentation `j`-fibre over `x''_V` is nonempty: the target
`x''_V = ∑_σ (σ-1) c_σ ∈ augSub A'' V` admits an `augSub A V`-preimage under
`fixedRepMap j`. Where a naive level-`V` lift is unavailable, the cofinal
`\UN`-surjective refinement of `hUN` (`exists_cofinal_unNormImageSurj`) is threaded,
exactly as `NegOneFibreNonemptyBelowBarrier` handles the relative degree-`(-1)`
fibre nonemptiness. Deferred to the follow-up child. -/
-- blueprint.tex cf:flexibility (per-level augmentation preimage, i = -1)
theorem augJFibreSet_nonempty (hlc : IsLevelCompact A) (hlc'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hf : IsContinuousFixedMap hlc hlc'' j) (hUN : UNSurjHyp A A'' j)
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup}
    (hx : x ∈ augLimit A'') (V : OpenNormalSubgroup G) :
    (augJFibreSet j x V).Nonempty := by
  -- Length (~60 lines): necessary — five genuinely distinct steps (cofinal level, product
  -- assembly at `A''`, lifting the coefficients through `j`, the `W`-level lift and its image,
  -- transport to `V`). The reusable pieces are already lemmas (`productFibre_assembly`,
  -- `exists_cofinal_unNormImageSurj`, `fixedRepMap_layerNormTransition`, and the coherence
  -- `layerNormTransition_augJTarget` extracted here); the strategy is the blueprint's, direct.
  classical
  -- (1) Select a cofinal `\UN`-surjective level `W ≤ V` from `hUN`.
  obtain ⟨S, hcof, hSsurj⟩ := exists_cofinal_unNormImageSurj A A'' j hUN
  obtain ⟨W, hWS, hWV⟩ := hcof V
  have hWsurj : UNNormImageSurjAt A A'' j W := hSsurj W hWS
  rw [UNNormImageSurjAt] at hWsurj
  -- (2) Decompose the target `W`-component `x''_W ∈ augSub A'' W` as an
  -- augmentation of *universal norms* of `A''`: apply the product-space assembly
  -- (`productFibre_assembly`) at `A''`, level `W`, pinned at
  -- `a₀ = ⟨x''_W, hx.2⟩`, with per-fibre nonemptiness from `x'' ∈ augLimit A''`.
  set a₀ : augSub A'' W :=
    (⟨x (OrderDual.toDual W), ((mem_augLimit A'').mp hx).2 (OrderDual.toDual W)⟩ : augSub A'' W)
      with ha₀
  have hne : ∀ Wj : {W' : OpenNormalSubgroup G // W' ≤ W},
      (flexFV Wj.property ⁻¹' {a₀}).Nonempty := fun Wj => productFibreObj_nonempty W hx Wj
  obtain ⟨c, hcUN, hcsum⟩ := productFibre_assembly hlc'' W a₀ hne
  -- `hcsum : ∑_σ (σ·c_σ - c_σ) = x''_W`, with `c_σ ∈ \UN_W(A'')`.
  -- (3) Lift each coefficient `c_σ ∈ \UN_W(A'')` through `N_W(j)` at the
  -- surjective level `W` to `b_σ ∈ \UN_W(A)` with `fixedRepMap j (b_σ) = c_σ`.
  choose b hb using fun σ => hWsurj (⟨c σ, hcUN σ⟩ : layerUniversalNorms A'' W)
  have hbc : ∀ σ, (fixedRepMap A A'' j W.toSubgroup).hom
      ((b σ : Rep.quotientToInvariants A W.toSubgroup)) = c σ := by
    intro σ
    have h1 := congrArg
      (fun t : layerUniversalNorms A'' W => (t : Rep.quotientToInvariants A'' W.toSubgroup)) (hb σ)
    rw [unNormImageMap_coe] at h1
    exact h1
  -- (4) Assemble the `W`-level lift `a_W = ∑_σ (σ·b_σ - b_σ) ∈ augSub A W`.
  set aW : Rep.quotientToInvariants A W.toSubgroup :=
    ∑ σ : G ⧸ W.toSubgroup,
      ((Rep.quotientToInvariants A W.toSubgroup).ρ σ
          ((b σ : Rep.quotientToInvariants A W.toSubgroup))
        - (b σ : Rep.quotientToInvariants A W.toSubgroup)) with haW
  have haW_aug : aW ∈ augSub A W := by
    rw [haW, augSub]
    refine Submodule.sum_mem _ fun σ _ => ?_
    exact Representation.Coinvariants.sub_mem_ker
      (ρ := (Rep.quotientToInvariants A W.toSubgroup).ρ) σ _
  -- `fixedRepMap j (a_W) = ∑_σ (σ·c_σ - c_σ) = x''_W`, by equivariance.
  have hj_aW : (fixedRepMap A A'' j W.toSubgroup).hom aW = augJTarget x W := by
    have hstep : (fixedRepMap A A'' j W.toSubgroup).hom aW
        = ∑ σ : G ⧸ W.toSubgroup,
            ((Rep.quotientToInvariants A'' W.toSubgroup).ρ σ (c σ) - c σ) := by
      rw [haW, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_sub, Rep.hom_comm_apply, hbc σ]
    rw [hstep, hcsum, augJTarget_apply]
  -- (5) Transport `a_W` up to `V` along the norm transition `N_{V/W}`; it stays
  -- in the augmentation submodule and, by naturality of `j` and coherence of
  -- `x''`, lands in the fibre over `x''_V`.
  refine ⟨⟨layerNormTransition (A := A) hWV aW,
      layerNormTransition_augSub_le hWV aW haW_aug⟩, ?_⟩
  rw [mem_augJFibreSet]
  -- naturality `fixedRepMap j (N_{V/W} a_W) = N_{V/W}(fixedRepMap j a_W)`
  have hnat : (fixedRepMap A A'' j V.toSubgroup).hom
        (layerNormTransition (A := A) hWV aW)
      = layerNormTransition (A := A'') hWV
          ((fixedRepMap A A'' j W.toSubgroup).hom aW) :=
    Subtype.ext (fixedRepMap_layerNormTransition A A'' j hWV aW)
  -- coherence of `x''`: `N_{V/W}(x''_W) = x''_V = augJTarget x V`
  rw [hnat, hj_aW,
    layerNormTransition_augJTarget ((mem_augLimit A'').mp hx).1 hWV]

omit [TotallyDisconnectedSpace G] in
/-- Each augmentation `j`-fibre object is **nonempty** (`augJFibreSet_nonempty`,
the per-level augmentation preimage). -/
-- blueprint.tex cf:flexibility (augmentation j-fibre nonempty)
theorem augJFibreFunctor_obj_nonempty (hlc : IsLevelCompact A) (hlc'' : IsLevelCompact A'')
    (j : A ⟶ A'') (hf : IsContinuousFixedMap hlc hlc'' j) (hUN : UNSurjHyp A A'' j)
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup}
    (hx : x ∈ augLimit A'') (V : OpenNormalSubgroup G) :
    Nonempty ((augJFibreFunctor hlc j hx).obj V) :=
  (augJFibreSet_nonempty hlc hlc'' j hf hUN hx V).to_subtype

omit [TotallyDisconnectedSpace G] in
/-- Each augmentation `j`-fibre object is a **compact space**: a closed subset
(`augJFibreSet_isClosed`) of the compact augmentation layer (`augSub_compactSpace`). -/
-- blueprint.tex cf:flexibility (augmentation j-fibre compact)
theorem augJFibreFunctor_obj_compactSpace (hlc : IsLevelCompact A)
    (hlc'' : IsLevelCompact A'') (j : A ⟶ A'')
    (hf : IsContinuousFixedMap hlc hlc'' j)
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup}
    (hx : x ∈ augLimit A'') (V : OpenNormalSubgroup G) :
    CompactSpace ((augJFibreFunctor hlc j hx).obj V) := by
  let tVaug : TopologicalSpace (augSub A V) := flexAugTopology hlc V
  have : @CompactSpace _ tVaug := augSub_compactSpace hlc V
  have hcompact : @IsCompact _ tVaug (augJFibreSet j x V) :=
    (augJFibreSet_isClosed hlc hlc'' j hf x V).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

omit [TotallyDisconnectedSpace G] in
/-- Each augmentation `j`-fibre object is **Hausdorff** — a subspace of the
Hausdorff augmentation layer (`augSub_t2Space`). -/
-- blueprint.tex cf:flexibility (augmentation j-fibre Hausdorff)
theorem augJFibreFunctor_obj_t2Space (hlc : IsLevelCompact A) (j : A ⟶ A'')
    {x : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A''
        (OrderDual.ofDual U).toSubgroup}
    (hx : x ∈ augLimit A'') (V : OpenNormalSubgroup G) :
    T2Space ((augJFibreFunctor hlc j hx).obj V) := by
  let tVaug : TopologicalSpace (augSub A V) := flexAugTopology hlc V
  have : @T2Space _ tVaug := augSub_t2Space hlc V
  exact inferInstanceAs (T2Space ↥(augJFibreSet j x V))

end ClassFieldTheory
