/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits


/-!
# Part 9: the fibre inverse system for `tateNegOneDiag_surjective` (`i = -1`)

This module assembles, for a level-compact discrete `G`-module `A`
(`hlc : IsLevelCompact A`) and a coherent target family `z ∈ tateNegOneLimit A`,
the nonempty compact Hausdorff **fibre inverse system** feeding the topological
König lemma that discharges `tateNegOneDiag_surjective` in
`CFT/ClassFormations/UniversalNormLimits.lean`
(`blueprint.tex` `\label{cf:universal-norms-lc}` (ii),
`Θ⁻¹(G,C) ≅ 𝔫_G C / I_G C`).

It is the degree-`(-1)` analogue of the `unFibreFunctor` of
`CFT/ClassFormations/UNFibreSystem.lean` (which handled the degree-`0` universal
norms). Instead of a preimage of a *value* under `N_{G/U}`, the fibre here is a
coset of the augmentation submodule `I_{G/U}C^U` inside the norm kernel
`{}_{N_{G/U}}C^U` — namely the preimage of the target component `z_U` under the
finite-layer Tate quotient map `mk : {}_{N_{G/U}}C^U → Θ⁻¹(G/U,C^U)`.

## Index category

As in `UNFibreSystem`, the index category is `OpenNormalSubgroup G` with the
order category structure (`Preorder.smallCategory`): a morphism `V ⟶ U` is
`V ≤ U`, so the functor's action runs in the covariant norm direction `N_{U/V}`
(`normKerTransition`) and sections are coherent norm families. As a
`SemilatticeInf` it is `IsCofilteredOrEmpty` — all the König lemma needs. (The
`(OpenNormalSubgroup G)ᵒᵈ` reindexing of `tateNegOneLimit` is the same cofiltered
system read in the reverse-inclusion presentation; a covariant `TopCat` functor
carrying the norm transition must use the non-dual order so that `V ≤ U` maps
`fibre_V → fibre_U`.)

## Contents

* `negOneFibreSet hlc z U := { y ∈ 𝔫_G C^U | mk y = z_U }` — a coset of
  `I_{G/U}C^U` inside `{}_{N_{G/U}}C^U`, carried in `↥(normKer A U)` with the
  subspace topology induced from `flexFactorTopology hlc U`.
* `augSub_isClosed` — the augmentation submodule `I_{G/U}C^U` is closed in the
  compact Hausdorff layer `C^U` (it is the continuous image `flexFU` of the
  compact product `Ã_U`, using `augSub_mem_flexFV_image`).
* `negOneFibreFunctor hlc z : OpenNormalSubgroup G ⥤ TopCat` — sends
  `U ↦ ↥(negOneFibreSet hlc z U)` and a morphism `V ⟶ U` to the norm transition
  `normKerTransition N_{U/V}` restricted to the fibres (well defined by the
  coherence of `z` under `tateNegOneTransition`).
* Per-object König inputs: `negOneFibreFunctor_obj_nonempty`,
  `negOneFibreFunctor_obj_compactSpace`, `negOneFibreFunctor_obj_t2Space`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

/-! ## The augmentation submodule is closed in the compact layer -/

/-- **`I_{G/U}C^U = augSub A U` is closed in the compact Hausdorff layer `C^U`.**
It is the continuous image (`continuous_flexFU`) of the compact product `Ã_U`
(`flexProd_compactSpace`) under the coset-sum map `f_U`, whose range is exactly
`augSub A U` (surjectivity from `augSub_mem_flexFV_image` at `V = U`, using
`layerNormTransition_self`); a compact subset of a Hausdorff space is closed. -/
-- blueprint.tex cf:universal-norms-lc (I_{G/U}C^U closed in C^U)
theorem augSub_isClosed (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @IsClosed _ (flexFactorTopology hlc U) (SetLike.coe (augSub A U)) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  let tprod : TopologicalSpace (flexProd A U U) := flexProdTopology hlc U U
  let taug : TopologicalSpace (augSub A U) := flexAugTopology hlc U
  have : T2Space (Rep.quotientToInvariants A U.toSubgroup) := hlc.t2Space U.toOpenSubgroup
  have : CompactSpace (Rep.quotientToInvariants A U.toSubgroup) := hlc.compactSpace U.toOpenSubgroup
  have hcp : @CompactSpace (flexProd A U U) tprod :=
    @Pi.compactSpace (G ⧸ U.toSubgroup) (fun _ => Rep.quotientToInvariants A U.toSubgroup)
      (fun _ => flexFactorTopology hlc U) (fun _ => hlc.compactSpace U.toOpenSubgroup)
  have hcont : Continuous
      (fun a : flexProd A U U =>
        ((flexFU U a : augSub A U) : Rep.quotientToInvariants A U.toSubgroup)) :=
    continuous_induced_dom.comp (continuous_flexFU hlc U)
  have hset : (SetLike.coe (augSub A U) : Set (Rep.quotientToInvariants A U.toSubgroup))
      = Set.range (fun a : flexProd A U U =>
          ((flexFU U a : augSub A U) : Rep.quotientToInvariants A U.toSubgroup)) := by
    ext w
    simp only [SetLike.mem_coe, Set.mem_range]
    constructor
    · intro hw
      obtain ⟨b, hb⟩ := augSub_mem_flexFV_image (le_refl U) w hw
      refine ⟨b, ?_⟩
      -- `N_{U/U} = id` (`layerNormTransition_self`), so `hb` collapses to `f_U b = w`.
      simp only [show ∀ a : Rep.quotientToInvariants A U.toSubgroup,
          layerNormTransition (A := A) (le_refl U) a = a from
        fun a => layerNormTransition_self a] at hb
      rwa [flexFU_coe]
    · rintro ⟨a, rfl⟩
      exact (flexFU U a).property
  rw [hset]
  exact (isCompact_range hcont).isClosed

/-! ## The fibre set and its topology -/

/-- The target `U`-component `z_U ∈ Θ⁻¹(G/U,C^U) = layerTateNegOne A U` of a
coherent family `z ∈ tateNegOneLimit A`. -/
-- blueprint.tex cf:universal-norms-lc (target component z_U)
def negOneTargetComp (z : tateNegOneLimit A) (U : OpenNormalSubgroup G) :
    layerTateNegOne A U :=
  z.val (OrderDual.toDual U)

-- A transparent wrapper (the `U`-component projection of `z`): tagged so the fibre-system
-- consumers (`tateNegOneDiag_surjective`) read `z_U` without a default-transparency unfolding.
attribute [implicit_reducible] negOneTargetComp

/-- **Coherence of the target family `z`**: `N_{U/V}` (as the Tate transition
`tateNegOneTransition`) carries `z_V` to `z_U` for `V ≤ U`, read off the
inverse-limit membership `z ∈ tateNegOneLimit A`. -/
-- blueprint.tex cf:universal-norms-lc (z coherent under the Tate transition)
theorem negOneTargetComp_coherent (z : tateNegOneLimit A) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    tateNegOneTransition (A := A) h (negOneTargetComp z V) = negOneTargetComp z U := by
  have hh : (OrderDual.toDual U) ≤ (OrderDual.toDual V) := OrderDual.toDual_le_toDual.mpr h
  -- `f hh (z_V) = z_U` with `f hh = tateNegOneTransition (ofDual_le_ofDual.mpr hh)`;
  -- `ofDual (toDual U) = U` definitionally, and the transition proof arg is irrelevant.
  obtain ⟨v, hv⟩ := z
  have hv' := hv
  rw [tateNegOneLimit, mem_AddInvLim] at hv'
  have hcoh := hv' hh
  rw [LinearMap.toAddMonoidHom_coe] at hcoh
  rw [negOneTargetComp, negOneTargetComp]
  exact hcoh

/-- The fibre-defining set inside the norm kernel `{}_{N_{G/U}}C^U = normKer A U`:
the set of `y` whose finite-layer Tate class `mk y ∈ Θ⁻¹(G/U,C^U)` equals `z_U`.
It is a coset of `I_{G/U}C^U`. Carried in `↥(normKer A U)`. -/
-- blueprint.tex cf:universal-norms-lc (fibre = mk⁻¹({z_U}) ⊆ 𝔫_G C^U)
def negOneFibreSet (z : tateNegOneLimit A) (U : OpenNormalSubgroup G) :
    Set (normKer A U) :=
  {y | Submodule.Quotient.mk y = negOneTargetComp z U}

/-- Membership in the fibre set `negOneFibreSet z U` (its defining condition). -/
theorem mem_negOneFibreSet {z : tateNegOneLimit A} {U : OpenNormalSubgroup G}
    {y : normKer A U} :
    y ∈ negOneFibreSet z U ↔ Submodule.Quotient.mk y = negOneTargetComp z U :=
  Iff.rfl

/-- The subspace topology on the norm kernel `{}_{N_{G/U}}C^U = normKer A U`,
induced from the level-compact layer topology `flexFactorTopology hlc U` on
`C^U` through the inclusion `normKer A U ↪ C^U`. -/
-- blueprint.tex cf:universal-norms-lc (subspace topology on the norm kernel)
@[reducible] noncomputable def negOneKerTopology (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) : TopologicalSpace (normKer A U) :=
  TopologicalSpace.induced (fun y : normKer A U => (y : Rep.quotientToInvariants A U.toSubgroup))
    (flexFactorTopology hlc U)

/-- The norm kernel `{}_{N_{G/U}}C^U` is a **compact space**: it is closed in the
compact layer `C^U` (`ker N_{G/U}`, the preimage of `{0}` under the continuous
`N_{G/U}` (`continuous_layerNorm`) into the Hausdorff layer). -/
-- blueprint.tex cf:universal-norms-lc (norm kernel compact)
theorem negOneKer_compactSpace (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @CompactSpace _ (negOneKerTopology hlc U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  have : T2Space (Rep.quotientToInvariants A U.toSubgroup) := hlc.t2Space U.toOpenSubgroup
  have : CompactSpace (Rep.quotientToInvariants A U.toSubgroup) := hlc.compactSpace U.toOpenSubgroup
  have hclosed : IsClosed (SetLike.coe (normKer A U) :
      Set (Rep.quotientToInvariants A U.toSubgroup)) := by
    have hset : (SetLike.coe (normKer A U) : Set (Rep.quotientToInvariants A U.toSubgroup))
        = (fun y : Rep.quotientToInvariants A U.toSubgroup => layerNorm A U y) ⁻¹' {0} := by
      ext y
      simp only [SetLike.mem_coe, normKer, LinearMap.mem_ker, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [hset]
    exact (isClosed_singleton (x := (0 : Rep.quotientToInvariants A U.toSubgroup))).preimage
      (layerNorm_continuous hlc U)
  -- the subtype with the induced topology is exactly the subspace of a closed set
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- The norm kernel is **Hausdorff** for the induced topology — a subspace of the
Hausdorff layer `C^U`. -/
-- blueprint.tex cf:universal-norms-lc (norm kernel Hausdorff)
theorem negOneKer_t2Space (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @T2Space _ (negOneKerTopology hlc U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  have : T2Space (Rep.quotientToInvariants A U.toSubgroup) := hlc.t2Space U.toOpenSubgroup
  exact T2Space.of_injective_continuous
    (f := fun y : normKer A U => (y : Rep.quotientToInvariants A U.toSubgroup))
    Subtype.coe_injective continuous_induced_dom

/-! ## The fibre set is nonempty and closed -/

/-- The fibre is **nonempty**: the finite-layer Tate quotient map
`mk : {}_{N_{G/U}}C^U → Θ⁻¹(G/U,C^U)` is surjective, so some `y₀` maps to `z_U`. -/
-- blueprint.tex cf:universal-norms-lc (fibre nonempty)
theorem negOneFibreSet_nonempty (z : tateNegOneLimit A) (U : OpenNormalSubgroup G) :
    (negOneFibreSet z U).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective _ (negOneTargetComp z U)
  exact ⟨y₀, mem_negOneFibreSet.mpr hy₀⟩

/-- The fibre is **closed** in the norm kernel: fixing a representative `y₀`
(`negOneFibreSet_nonempty`), the fibre is the coset `y₀ + I_{G/U}C^U`, i.e. the
preimage of the closed set `I_{G/U}C^U` (`augSub_isClosed`) under the continuous
map `y ↦ (y - y₀ : C^U)`. -/
-- blueprint.tex cf:universal-norms-lc (fibre closed)
theorem negOneFibreSet_isClosed (hlc : IsLevelCompact A) (z : tateNegOneLimit A)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (negOneKerTopology hlc U) (negOneFibreSet z U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  let tK : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
  have : IsTopologicalAddGroup (Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topologicalAddGroup U.toOpenSubgroup
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective _ (negOneTargetComp z U)
  have hcont : @Continuous _ _ tK tU
      (fun y : normKer A U =>
        (y : Rep.quotientToInvariants A U.toSubgroup) -
          (y₀ : Rep.quotientToInvariants A U.toSubgroup)) :=
    continuous_induced_dom.sub continuous_const
  have hset : negOneFibreSet z U
      = (fun y : normKer A U =>
          (y : Rep.quotientToInvariants A U.toSubgroup) -
            (y₀ : Rep.quotientToInvariants A U.toSubgroup)) ⁻¹'
        (SetLike.coe (augSub A U)) := by
    ext y
    rw [mem_negOneFibreSet, Set.mem_preimage, SetLike.mem_coe]
    rw [← hy₀, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
      AddSubgroupClass.coe_sub]
  rw [hset]
  exact (augSub_isClosed hlc U).preimage hcont

/-! ## The fibre functor -/

/-- The norm transition `N_{U/V}` (`normKerTransition`) takes the fibre over `V`
into the fibre over `U`, by the coherence of `z` under `tateNegOneTransition`
(`negOneTargetComp_coherent`) together with
`tateNegOneTransition h (mk y) = mk (N_{U/V} y)`. -/
-- blueprint.tex cf:universal-norms-lc (transition well defined into the fibre)
theorem negOneFibreMap_mem {z : tateNegOneLimit A} {V U : OpenNormalSubgroup G}
    (h : V ≤ U) {y : normKer A V} (hy : y ∈ negOneFibreSet z V) :
    normKerTransition (A := A) h y ∈ negOneFibreSet z U := by
  rw [mem_negOneFibreSet] at hy ⊢
  have hmapQ : tateNegOneTransition (A := A) h (Submodule.Quotient.mk y)
      = Submodule.Quotient.mk (normKerTransition (A := A) h y) := by
    rw [tateNegOneTransition, Submodule.mapQ_apply]
  rw [← hmapQ, hy, negOneTargetComp_coherent z h]

/-- The fibre object as a bundled topological space: the subspace
`↥(negOneFibreSet z U)` of the norm kernel `{}_{N_{G/U}}C^U`, with the induced
level-compact topology. -/
-- blueprint.tex cf:universal-norms-lc (fibre object f_U⁻¹(z_U))
noncomputable def negOneFibreObj (hlc : IsLevelCompact A) (z : tateNegOneLimit A)
    (U : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
  TopCat.of ↥(negOneFibreSet z U)

-- A transparent wrapper (`TopCat.of` of the fibre subtype with the induced topology): tagged so
-- elements of the fibre object are seen as elements of `negOneFibreSet z U` at `.implicit`.
attribute [implicit_reducible] negOneFibreObj

/-- The **fibre functor** `F : OpenNormalSubgroup G ⥤ TopCat`, sending
`U ↦ ↥(negOneFibreSet z U)` (with the norm-kernel subspace topology) and a
morphism `V ⟶ U` (`V ≤ U`) to the norm transition `normKerTransition N_{U/V}`
restricted to the fibres — well defined into `negOneFibreSet z U` by
`negOneFibreMap_mem`, continuous via `continuous_layerNormTransition`
(`normKerTransition_coe`). Functoriality (`map_id`, `map_comp`) reduces on
underlying values to `layerNormTransition_self`/`layerNormTransition_comp`. -/
-- blueprint.tex cf:universal-norms-lc (fibre inverse system F_fib, i = -1)
noncomputable def negOneFibreFunctor (hlc : IsLevelCompact A) (z : tateNegOneLimit A) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj U := negOneFibreObj hlc z U
  map {V U} f :=
    letI tV : TopologicalSpace (normKer A V) := negOneKerTopology hlc V
    letI tU : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
    letI tVc : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      flexFactorTopology hlc V
    letI tUc : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      flexFactorTopology hlc U
    TopCat.ofHom
      { toFun := fun y =>
          ⟨normKerTransition (A := A) (leOfHom f) y.val, negOneFibreMap_mem (leOfHom f) y.property⟩
        continuous_toFun := by
          -- continuity checked on underlying `C^U`-values through the induced topologies
          have hfin : Continuous (fun y : ↥(negOneFibreSet z V) =>
              ((normKerTransition (A := A) (leOfHom f) y.val : normKer A U)
                : Rep.quotientToInvariants A U.toSubgroup)) := by
            have hcomp : (fun y : ↥(negOneFibreSet z V) =>
                  ((normKerTransition (A := A) (leOfHom f) y.val : normKer A U)
                    : Rep.quotientToInvariants A U.toSubgroup))
                = (fun a : Rep.quotientToInvariants A V.toSubgroup =>
                    layerNormTransition (A := A) (leOfHom f) a)
                  ∘ (fun y : ↥(negOneFibreSet z V) =>
                      (y.val : Rep.quotientToInvariants A V.toSubgroup)) := by
              funext y; rw [Function.comp_apply, normKerTransition_coe]
            rw [hcomp]
            exact (continuous_layerNormTransition hlc (leOfHom f)).comp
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

-- `Functor.mk` of the known object map `negOneFibreObj` and the known morphism map
-- (`normKerTransition` restricted to fibres): tagged so a section of the fibre system is read
-- componentwise (`tateNegOneDiag_surjective`) without unfolding the functor at default.
attribute [implicit_reducible] negOneFibreFunctor

/-! ## Per-object König inputs -/

/-- Each fibre object is **nonempty** (`negOneFibreSet_nonempty`). -/
-- blueprint.tex cf:universal-norms-lc (fibre nonempty)
theorem negOneFibreFunctor_obj_nonempty (hlc : IsLevelCompact A) (z : tateNegOneLimit A)
    (U : OpenNormalSubgroup G) :
    Nonempty ((negOneFibreFunctor hlc z).obj U) :=
  (negOneFibreSet_nonempty z U).to_subtype

/-- Each fibre object is a **compact space**: a closed subset
(`negOneFibreSet_isClosed`) of the compact norm kernel (`negOneKer_compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (fibre compact)
theorem negOneFibreFunctor_obj_compactSpace (hlc : IsLevelCompact A) (z : tateNegOneLimit A)
    (U : OpenNormalSubgroup G) :
    CompactSpace ((negOneFibreFunctor hlc z).obj U) := by
  let tK : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
  have : @CompactSpace _ tK := negOneKer_compactSpace hlc U
  have hcompact : @IsCompact _ tK (negOneFibreSet z U) :=
    (negOneFibreSet_isClosed hlc z U).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- Each fibre object is **Hausdorff** — a subspace of the Hausdorff norm kernel
(`negOneKer_t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (fibre Hausdorff)
theorem negOneFibreFunctor_obj_t2Space (hlc : IsLevelCompact A) (z : tateNegOneLimit A)
    (U : OpenNormalSubgroup G) :
    T2Space ((negOneFibreFunctor hlc z).obj U) := by
  let tK : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
  have : @T2Space _ tK := negOneKer_t2Space hlc U
  exact inferInstanceAs (T2Space ↥(negOneFibreSet z U))

end ClassFieldTheory
