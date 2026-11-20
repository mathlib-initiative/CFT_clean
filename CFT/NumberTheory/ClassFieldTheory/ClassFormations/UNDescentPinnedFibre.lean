/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: the **pinned** norm-kernel fibre system (König/Mittag-Leffler)

This module builds the compact cofiltered-limit ("pinned König") construction that
discharges `exists_negOneLimit_pinned_of_layerUniversalNorms`
(`UNDescentAlongIDegreeZero.lean`): a norm-kernel element
`wW ∈ {}_{N_{G/W}}(A)^W = normKer A W` that is *also* a per-layer universal norm
(`wW ∈ \UN_W(A) = layerUniversalNorms A W`) is the `W`-component of a genuine
coherent norm-kernel thread `c ∈ 𝔫_G A = negOneLimit A`, with the value at `W`
matching `wW` **exactly** (not merely up to its Tate class).

## Route

It is the degree-`(-1)` König argument of `tateNegOneDiag_surjective`
(`NegOneSurjective.lean`) with the fibre set replaced by the **pinned** set: at an
open normal `U` the fibre is

  `pinnedFibreSet W wW U := { y ∈ {}_{N_{G/U}}(A)^U | N_{(U⊔W)/U}(y) = N_{(U⊔W)/W}(wW) }`,

the elements whose norm up to the join `U ⊔ W` agrees with the norm of `wW` up to
`U ⊔ W`.  This is the natural common-overgroup pin: it makes the norm transitions
`N_{U/V}` carry fibre `V` into fibre `U` (`pinnedFibreMap_mem`, using
`N_{(U⊔W)/(V⊔W)} ∘ N_{(V⊔W)/·} = N_{(U⊔W)/·}`), each fibre is nonempty (using
`wW ∈ \UN_W(A)`: pick `V₀ = U ⊓ W`, write `wW = N_{W/V₀}(b)`, then `N_{U/V₀}(b)`
lies in the fibre and in `normKer A U`), closed and compact in the level-compact
layer.  The topological König lemma
`nonempty_sections_of_compact_t2_cofiltered_system` then yields a coherent section,
which reindexes to a thread `c ∈ negOneLimit A`.

At the special index `U = W` the constraint is
`N_{(W⊔W)/W}(y) = N_{(W⊔W)/W}(wW)` and `N_{(W⊔W)/W}` (i.e.
`layerNormTransition (le_sup_left : W ≤ W ⊔ W)`) is **injective**
(`layerNormTransition_sup_left_injective`: it has the left inverse
`N_{(W⊔W)/W}·↾ = N_{W/W} = 𝟙` via `layerNormTransition_comp`), so the section value
at `W` is *exactly* `wW` — this is what upgrades the class-level pin of
`exists_layerUniversalNorms_negOneRep_coherent` (`UNRelNegOneFibreNonempty.lean`)
to an exact-value pin.

Faithful to `cf:universal-norms-lc` (pinned coherent norm-kernel thread, König).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

/-! ## Injectivity of the self-join norm transition `N_{(W⊔W)/W}` -/

/-- **`N_{(W⊔W)/W}` is injective.**  The norm transition
`layerNormTransition (le_sup_left : W ≤ W ⊔ W) : C^W → C^{W⊔W}` has a left inverse,
namely `N_{(W⊔W)/W}` in the other direction along `W ⊔ W ≤ W` (`sup_le le_rfl
le_rfl`): their composite is `N_{W/W} = 𝟙` by `layerNormTransition_comp`
(`layerNormTransition` is independent of the `≤` proof, so the resulting `W ≤ W`
transition is the identity on the trivial layer).  Hence it is injective, which is
what pins the section value at `W` to `wW` exactly. -/
-- blueprint.tex cf:universal-norms-lc (self-join norm transition injective, pin at W)
theorem layerNormTransition_sup_left_injective (W : OpenNormalSubgroup G) :
    Function.Injective
      (layerNormTransition (A := A) (le_sup_left : W ≤ W ⊔ W)) := by
  refine Function.LeftInverse.injective
    (g := layerNormTransition (A := A) (sup_le le_rfl le_rfl : W ⊔ W ≤ W)) ?_
  intro a
  rw [layerNormTransition_comp (le_sup_left : W ≤ W ⊔ W) (sup_le le_rfl le_rfl : W ⊔ W ≤ W)]
  exact layerNormTransition_self a

/-! ## The pinned fibre set -/

/-- The **pinned fibre set** inside the norm kernel `{}_{N_{G/U}}(A)^U = normKer A U`:
the elements `y` whose norm up to the join `U ⊔ W` agrees with that of `wW`,
`N_{(U⊔W)/U}(y) = N_{(U⊔W)/W}(wW)`.  Carried in `↥(normKer A U)`. -/
-- blueprint.tex cf:universal-norms-lc (pinned fibre `{ N_{(U⊔W)/U} y = N_{(U⊔W)/W} wW }`)
def pinnedFibreSet (W : OpenNormalSubgroup G) (wW : normKer A W)
    (U : OpenNormalSubgroup G) : Set (normKer A U) :=
  {y | layerNormTransition (A := A) (le_sup_left : U ≤ U ⊔ W)
          (y : Rep.quotientToInvariants A U.toSubgroup)
        = layerNormTransition (A := A) (le_sup_right : W ≤ U ⊔ W)
          (wW : Rep.quotientToInvariants A W.toSubgroup)}

/-- Membership in the pinned fibre set: the fibre equation
`N_{(U⊔W)/U}(y) = N_{(U⊔W)/W}(wW)`. The intended unfolding point of `pinnedFibreSet`. -/
theorem mem_pinnedFibreSet {W : OpenNormalSubgroup G} {wW : normKer A W}
    {U : OpenNormalSubgroup G} {y : normKer A U} :
    y ∈ pinnedFibreSet W wW U ↔
      layerNormTransition (A := A) (le_sup_left : U ≤ U ⊔ W)
          (y : Rep.quotientToInvariants A U.toSubgroup)
        = layerNormTransition (A := A) (le_sup_right : W ≤ U ⊔ W)
          (wW : Rep.quotientToInvariants A W.toSubgroup) :=
  Iff.rfl

/-- **The pinned fibre is nonempty.**  Because `wW ∈ \UN_W(A)`, at `V₀ = U ⊓ W`
we can write `wW = N_{W/V₀}(b)` for some `b ∈ C^{V₀}`; then `y := N_{U/V₀}(b)`
lands in `normKer A U` (its `N_{G/U}`-norm equals `N_{G/W}(wW) = 0`) and satisfies
`N_{(U⊔W)/U}(y) = N_{(U⊔W)/V₀}(b) = N_{(U⊔W)/W}(wW)`. -/
-- blueprint.tex cf:universal-norms-lc (pinned fibre nonempty via `wW ∈ \UN_W(A)`)
theorem pinnedFibreSet_nonempty (W : OpenNormalSubgroup G) (wW : normKer A W)
    (hwWUN : (wW : Rep.quotientToInvariants A W.toSubgroup) ∈ layerUniversalNorms A W)
    (U : OpenNormalSubgroup G) : (pinnedFibreSet W wW U).Nonempty := by
  have hV₀U : U ⊓ W ≤ U := inf_le_left
  have hV₀W : U ⊓ W ≤ W := inf_le_right
  obtain ⟨b, hb⟩ := (mem_layerUniversalNorms.mp hwWUN) ⟨U ⊓ W, hV₀W⟩
  -- `hb : layerNormTransition hV₀W b = wW`
  have hwk : layerNorm A W (wW : Rep.quotientToInvariants A W.toSubgroup) = 0 :=
    LinearMap.mem_ker.mp wW.property
  -- `y := N_{U/V₀}(b)` lies in the norm kernel
  have hyker : layerNormTransition (A := A) hV₀U b ∈ normKer A U := by
    rw [normKer, LinearMap.mem_ker]
    apply Subtype.ext
    have h1 : (layerNorm A (U ⊓ W) b : Rep.quotientToInvariants A (U ⊓ W).toSubgroup) = 0 := by
      apply Subtype.ext
      have hc := layerNorm_comp_normTransition hV₀W b
      rw [hb] at hc
      -- hc : (layerNorm A W wW : A) = (layerNorm A (U⊓W) b : A)
      rw [← hc]
      simp [hwk]
    rw [layerNorm_comp_normTransition hV₀U b, h1]
    rfl
  refine ⟨⟨layerNormTransition (A := A) hV₀U b, hyker⟩, ?_⟩
  rw [mem_pinnedFibreSet]
  rw [layerNormTransition_comp hV₀U (le_sup_left : U ≤ U ⊔ W), ← hb,
    layerNormTransition_comp hV₀W (le_sup_right : W ≤ U ⊔ W)]

/-- **Norm transitions preserve the pinned fibre.**  For `V ≤ U`, `N_{U/V}` sends
`pinnedFibreSet W wW V` into `pinnedFibreSet W wW U`: apply
`N_{(U⊔W)/(V⊔W)}` to the fibre equation at `V` and use norm transitivity. -/
-- blueprint.tex cf:universal-norms-lc (transition well defined into the pinned fibre)
theorem pinnedFibreMap_mem {W : OpenNormalSubgroup G} {wW : normKer A W}
    {V U : OpenNormalSubgroup G} (h : V ≤ U) {y : normKer A V}
    (hy : y ∈ pinnedFibreSet W wW V) :
    normKerTransition (A := A) h y ∈ pinnedFibreSet W wW U := by
  rw [mem_pinnedFibreSet] at hy ⊢
  have hVWUW : V ⊔ W ≤ U ⊔ W := sup_le_sup_right h W
  have key := congrArg (layerNormTransition (A := A) hVWUW) hy
  rw [layerNormTransition_comp (le_sup_left : V ≤ V ⊔ W) hVWUW,
    layerNormTransition_comp (le_sup_right : W ≤ V ⊔ W) hVWUW] at key
  rw [normKerTransition_coe, layerNormTransition_comp h (le_sup_left : U ≤ U ⊔ W)]
  exact key

/-- The pinned fibre is **closed** in the norm kernel: it is the preimage of a
single point of the Hausdorff layer `C^{U⊔W}` under the continuous norm transition
`N_{(U⊔W)/U}` restricted to `normKer A U`. -/
-- blueprint.tex cf:universal-norms-lc (pinned fibre closed)
theorem pinnedFibreSet_isClosed (hlc : IsLevelCompact A) (W : OpenNormalSubgroup G)
    (wW : normKer A W) (U : OpenNormalSubgroup G) :
    @IsClosed _ (negOneKerTopology hlc U) (pinnedFibreSet W wW U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  let tUW : TopologicalSpace (Rep.quotientToInvariants A (U ⊔ W).toSubgroup) :=
    flexFactorTopology hlc (U ⊔ W)
  let tK : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
  have : T2Space (Rep.quotientToInvariants A (U ⊔ W).toSubgroup) :=
    hlc.t2Space (U ⊔ W).toOpenSubgroup
  have hcont : @Continuous _ _ tK tUW
      (fun y : normKer A U =>
        layerNormTransition (A := A) (le_sup_left : U ≤ U ⊔ W)
          (y : Rep.quotientToInvariants A U.toSubgroup)) :=
    (continuous_layerNormTransition hlc (le_sup_left : U ≤ U ⊔ W)).comp
      continuous_induced_dom
  have hset : pinnedFibreSet W wW U
      = (fun y : normKer A U =>
          layerNormTransition (A := A) (le_sup_left : U ≤ U ⊔ W)
            (y : Rep.quotientToInvariants A U.toSubgroup)) ⁻¹'
        {layerNormTransition (A := A) (le_sup_right : W ≤ U ⊔ W)
          (wW : Rep.quotientToInvariants A W.toSubgroup)} := by
    ext y
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_pinnedFibreSet]
  rw [hset]
  exact isClosed_singleton.preimage hcont

/-! ## The pinned fibre functor -/

/-- The pinned fibre object: the subspace `↥(pinnedFibreSet W wW U)` of the norm
kernel `{}_{N_{G/U}}(A)^U`, with the induced level-compact topology. -/
-- blueprint.tex cf:universal-norms-lc (pinned fibre object)
-- Transparent wrapper (`TopCat.of` of the fibre subtype): consumers read its points as
-- elements of `↥(pinnedFibreSet W wW U)`.
@[implicit_reducible]
noncomputable def pinnedFibreObj (hlc : IsLevelCompact A) (W : OpenNormalSubgroup G)
    (wW : normKer A W) (U : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
  TopCat.of ↥(pinnedFibreSet W wW U)

/-- The **pinned fibre functor** `F : OpenNormalSubgroup G ⥤ TopCat`, sending
`U ↦ ↥(pinnedFibreSet W wW U)` (with the norm-kernel subspace topology) and a
morphism `V ⟶ U` (`V ≤ U`) to the norm transition `normKerTransition N_{U/V}`
restricted to the fibres — well defined by `pinnedFibreMap_mem`, continuous via
`continuous_layerNormTransition`.  Exactly `negOneFibreFunctor` with the pinned
fibre in place of the class-fibre. -/
-- blueprint.tex cf:universal-norms-lc (pinned fibre inverse system)
-- Tagged so that `(pinnedFibreFunctor …).obj U` reduces to `pinnedFibreObj …` (a projection of
-- this structure literal) at implicit transparency.
@[implicit_reducible]
noncomputable def pinnedFibreFunctor (hlc : IsLevelCompact A) (W : OpenNormalSubgroup G)
    (wW : normKer A W) : OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj U := pinnedFibreObj hlc W wW U
  map {V U} f :=
    letI tV : TopologicalSpace (normKer A V) := negOneKerTopology hlc V
    letI tU : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
    letI tVc : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      flexFactorTopology hlc V
    letI tUc : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      flexFactorTopology hlc U
    TopCat.ofHom
      { toFun := fun y =>
          ⟨normKerTransition (A := A) (leOfHom f) y.val, pinnedFibreMap_mem (leOfHom f) y.property⟩
        continuous_toFun := by
          have hfin : Continuous (fun y : ↥(pinnedFibreSet W wW V) =>
              ((normKerTransition (A := A) (leOfHom f) y.val : normKer A U)
                : Rep.quotientToInvariants A U.toSubgroup)) := by
            have hcomp : (fun y : ↥(pinnedFibreSet W wW V) =>
                  ((normKerTransition (A := A) (leOfHom f) y.val : normKer A U)
                    : Rep.quotientToInvariants A U.toSubgroup))
                = (fun a : Rep.quotientToInvariants A V.toSubgroup =>
                    layerNormTransition (A := A) (leOfHom f) a)
                  ∘ (fun y : ↥(pinnedFibreSet W wW V) =>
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

/-! ## Per-object König inputs -/

/-- Each pinned fibre object is **nonempty** (`pinnedFibreSet_nonempty`). -/
-- blueprint.tex cf:universal-norms-lc (pinned fibre nonempty)
theorem pinnedFibreFunctor_obj_nonempty (hlc : IsLevelCompact A)
    (W : OpenNormalSubgroup G) (wW : normKer A W)
    (hwWUN : (wW : Rep.quotientToInvariants A W.toSubgroup) ∈ layerUniversalNorms A W)
    (U : OpenNormalSubgroup G) :
    Nonempty ((pinnedFibreFunctor hlc W wW).obj U) :=
  (pinnedFibreSet_nonempty W wW hwWUN U).to_subtype

/-- Each pinned fibre object is a **compact space**: a closed subset
(`pinnedFibreSet_isClosed`) of the compact norm kernel (`negOneKer_compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (pinned fibre compact)
theorem pinnedFibreFunctor_obj_compactSpace (hlc : IsLevelCompact A)
    (W : OpenNormalSubgroup G) (wW : normKer A W) (U : OpenNormalSubgroup G) :
    CompactSpace ((pinnedFibreFunctor hlc W wW).obj U) := by
  let tK : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
  have : @CompactSpace _ tK := negOneKer_compactSpace hlc U
  have hcompact : @IsCompact _ tK (pinnedFibreSet W wW U) :=
    (pinnedFibreSet_isClosed hlc W wW U).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- Each pinned fibre object is **Hausdorff** — a subspace of the Hausdorff norm
kernel (`negOneKer_t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (pinned fibre Hausdorff)
theorem pinnedFibreFunctor_obj_t2Space (hlc : IsLevelCompact A)
    (W : OpenNormalSubgroup G) (wW : normKer A W) (U : OpenNormalSubgroup G) :
    T2Space ((pinnedFibreFunctor hlc W wW).obj U) := by
  let tK : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
  have : @T2Space _ tK := negOneKer_t2Space hlc U
  exact inferInstanceAs (T2Space ↥(pinnedFibreSet W wW U))

/-! ## The pinned thread -/

/-- **Pinned coherent norm-kernel thread (König/Mittag-Leffler).**  A norm-kernel
element `wW ∈ {}_{N_{G/W}}(A)^W` that is *also* a per-layer universal norm
(`wW ∈ \UN_W(A)`) is the `W`-component of a genuine coherent norm-kernel thread
`c ∈ 𝔫_G A = negOneLimit A`, with the value at `W` matching `wW` **exactly**.

Applies the topological König lemma
`nonempty_sections_of_compact_t2_cofiltered_system` to the pinned fibre system
`pinnedFibreFunctor hlc W wW`; a section reindexes to a coherent thread
`c ∈ negOneLimit A`, and the injectivity of the self-join norm transition
(`layerNormTransition_sup_left_injective`) forces `c_W = wW` exactly. -/
-- blueprint.tex cf:universal-norms-lc (pinned coherent norm-kernel thread, König)
theorem exists_negOneLimit_pinned_of_layerUniversalNorms
    (hlcA : IsLevelCompact A) (W : OpenNormalSubgroup G) (wW : normKer A W)
    (hwWUN : (wW : Rep.quotientToInvariants A W.toSubgroup) ∈ layerUniversalNorms A W) :
    ∃ c : negOneLimit A,
      (c : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
            Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup)
          (OrderDual.toDual W) = (wW : Rep.quotientToInvariants A W.toSubgroup) := by
  -- the pinned fibre system as a `Type u`-valued cofiltered inverse system
  set F := pinnedFibreFunctor hlcA W wW ⋙ forget TopCat with hF
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (pinnedFibreFunctor hlcA W wW).obj V |>.str)
      (fun V => pinnedFibreFunctor_obj_compactSpace hlcA W wW V)
      (fun V => pinnedFibreFunctor_obj_t2Space hlcA W wW V)
      (fun V => pinnedFibreFunctor_obj_nonempty hlcA W wW hwWUN V)
      (fun {V W'} f => ((pinnedFibreFunctor hlcA W wW).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  -- reindex the section to a family over the dual index
  set x : ∀ i : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup :=
    fun i => ((s (OrderDual.ofDual i)).val : normKer A (OrderDual.ofDual i)) with hx
  -- coherence: `x` lies in the norm inverse limit
  have hlim : x ∈ layerNormLimit A := by
    rw [mem_layerNormLimit]
    intro i j h
    have hVU : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
      OrderDual.ofDual_le_ofDual.mpr h
    have hcoh := hs (homOfLE hVU)
    have key : (normKerTransition (A := A) hVU (s (OrderDual.ofDual j)).val
        : normKer A (OrderDual.ofDual i))
        = (s (OrderDual.ofDual i)).val :=
      congrArg (fun w => (w.val : normKer A (OrderDual.ofDual i))) hcoh
    rw [hx]
    rw [← normKerTransition_coe (A := A) hVU]
    exact congrArg (fun w : normKer A (OrderDual.ofDual i) =>
      (w : Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup)) key
  -- each component lies in the norm kernel
  have hker : ∀ U : (OpenNormalSubgroup G)ᵒᵈ, x U ∈ normKer A (OrderDual.ofDual U) :=
    fun U => (s (OrderDual.ofDual U)).val.property
  refine ⟨⟨x, hlim, hker⟩, ?_⟩
  -- pin at `W`: the section value at `W` is exactly `wW` by self-join injectivity
  have hsW := (s W).property
  rw [mem_pinnedFibreSet] at hsW
  exact layerNormTransition_sup_left_injective W hsW

end ClassFieldTheory
