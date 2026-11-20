/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 10: single-target compact-fibre König infrastructure for the A'-norm descent

This module supplies, for a fixed open normal `V : OpenNormalSubgroup G`, a
representation `A'` and a fixed **norm target** `c₀ : invariants A'.ρ`, the
**topological compact-fibre König infrastructure** feeding the corrected
`negOneNormImageDescent_cosetCorrect` proof
(`CFT/ClassFormations/NegOneNormImageProductDescent.lean`).

It is the exact `A'`-analogue of `productFibreFunctor` /
`productFibre_coherent_section` in
`CFT/ClassFormations/NegOneNormImageProductFibre.lean` — but for a **single fixed
norm target** rather than an augmentation coset-sum, and hence with **no product
over `G/V`**: the fibre is a single-coordinate norm-preimage in the compact layer
`A'^W`, strictly lighter than `flexProd`.

## What this module builds

Fix `V`, `c₀ : invariants A'.ρ`.  For each finer open normal `W ≤ V` form the
fibre of the layer norm `N_{G/W} : A'^W → A'^W` over the (`W`-invariant image of
the) target `c₀`:

    F_W(c₀) := { w' ∈ A'^W | N_{G/W}(w') = c₀ }

where `N_{G/W}(w') = c₀` is compared through the underlying value in `A'` (both
sides are `G`-invariants).  Because the target `c₀ ∈ C^G = invariants A'.ρ` is a
`G`-invariant, `N_{G/W}` always lands in `C^G`, so the SAME target `c₀` pins every
fibre (no per-level "transition" of the target is needed — the norm transitivity
`layerNorm_comp_normTransition`, `N_{G/W₂} ∘ N_{W₂/W₁} = N_{G/W₁}`, makes the
system coherent).

Provided, all `sorry`-free:

  1. `preimFibreObj hlc V c₀ Wj : TopCat` — the fibre object, a closed subset of
     the compact `A'^W`, with `preimFibreObj_compactSpace` / `preimFibreObj_t2Space`.
  2. `preimFibreHom` (via `layerNormTransition` restricted to the fibre) and the
     functor `preimFibreFunctor hlc V c₀ : {W // W ≤ V} ⥤ TopCat` with
     `map_id`/`map_comp`.
  3. `preimFibre_coherent_section` — GIVEN per-fibre nonemptiness, the König
     coherent section via `nonempty_sections_of_compact_t2_cofiltered_system`.
  4. `preimFibre_universalNorm` — the read-off: from a coherent section the
     `V`-coordinate lies in `layerUniversalNorms A' V` and has `N_{G/V}(s_V) = c₀`,
     i.e. `∃ w' ∈ layerUniversalNorms A' V, N_{G/V}(w') = c₀` CONDITIONAL on
     per-fibre nonemptiness.  (This is NOT the unconditional
     `c₀ ∈ normImage A' V`; the nonemptiness hypothesis is the analytic input,
     supplied downstream from divisibility + the coherent thread.)

## Reuse

`flexFactorTopology`, `layerNormTransition`, `continuous_layerNormTransition`,
`layerNormTransition_self`, `layerNormTransition_comp` from
`FlexibilityProduct` / `UniversalNormLimits` / `RestrictedDeflationTransition`;
`layerNorm`, `layerNorm_continuous`, `layerNorm_comp_normTransition` from
`UniversalNorms` / `UniversalNormLimits`; `layerUniversalNorms`,
`mem_layerUniversalNorms` from `LayerUniversalNorms`; and
`nonempty_sections_of_compact_t2_cofiltered_system` from
`CompactTateLimitExact`.  No chapter notions are reintroduced locally.

## Import discipline

Strictly BELOW `NegOneUniversalNormDescentML`; imports none of
`NegOneUniversalNormDescentML`, `NegOneNormKernelMLCore`,
`UNRelNegOneFibreCofinal`, `TateLESThreadSourceVanish`,
`TateLESThreadSnakeBridge`, or anything routing through the snake `δ = 0`.  No
`hdiv`, no coherent `A''` thread, no new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A' : Rep.{u} k G}

/-! ## The `W`-level image of the `G`-invariant target `c₀` -/

/-- The `k`-linear image of the `G`-invariant target `c₀ ∈ C^G = invariants A'.ρ`
inside the finer layer `C^W = Rep.quotientToInvariants A' W` (a `G`-invariant vector is in
particular `W`-invariant).  This is the fixed point that the layer norm
`N_{G/W}` must hit for `w'` to lie in the fibre `F_W(c₀)`. -/
-- blueprint.tex cf:universal-norms-lc (target `c₀ ∈ C^G ↪ C^W`, single-target fibre)
noncomputable def invariantsToLayer (A' : Rep k G) (W : OpenNormalSubgroup G)
    (c₀ : invariants A'.ρ) : Rep.quotientToInvariants A' W.toSubgroup :=
  ⟨(c₀ : A'.V), by
    rw [mem_invariants]
    intro g
    exact (mem_invariants A'.ρ (c₀ : A'.V)).mp c₀.property (g : G)⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp]
theorem invariantsToLayer_coe (W : OpenNormalSubgroup G) (c₀ : invariants A'.ρ) :
    ((invariantsToLayer A' W c₀ : Rep.quotientToInvariants A' W.toSubgroup) : A'.V) = (c₀ : A'.V) :=
  rfl

/-! ## The fibre set and objects, and the inverse-system functor over `{W ≤ V}` -/

/-- **The single-target fibre set** `F_W(c₀) = { w' ∈ A'^W | N_{G/W}(w') = c₀ }`,
the preimage of the `W`-level target `invariantsToLayer A' W c₀` under the layer
norm `N_{G/W} = layerNorm A' W`.  Exposed as a named `def` (rather than inlined)
so downstream statements refer to one stable symbol, keeping elaboration light. -/
-- blueprint.tex cf:universal-norms-lc (single-target fibre set `F_W(c₀)`)
noncomputable def preimFibreSet (A' : Rep k G) (W : OpenNormalSubgroup G)
    (c₀ : invariants A'.ρ) : Set (Rep.quotientToInvariants A' W.toSubgroup) :=
  (fun w => layerNorm A' W w) ⁻¹' {invariantsToLayer A' W c₀}

theorem mem_preimFibreSet {W : OpenNormalSubgroup G} {c₀ : invariants A'.ρ}
    {w : Rep.quotientToInvariants A' W.toSubgroup} :
    w ∈ preimFibreSet A' W c₀ ↔ layerNorm A' W w = invariantsToLayer A' W c₀ := by
  rw [preimFibreSet, Set.mem_preimage, Set.mem_singleton_iff]

/-- **The single-target fibre object** at a finer level `Wj = ⟨W, W ≤ V⟩`, pinned
by the norm target `c₀ ∈ C^G`: the subspace
`F_W(c₀) = { w' ∈ A'^W | N_{G/W}(w') = c₀ }` of the compact layer `A'^W`, with the
`flexFactorTopology` subspace topology, bundled as a `TopCat`.  (Single-coordinate
analogue of `productFibreObj`.) -/
-- blueprint.tex cf:universal-norms-lc (single-target fibre object)
@[implicit_reducible]
noncomputable def preimFibreObj (hlc : IsLevelCompact A') (V : OpenNormalSubgroup G)
    (c₀ : invariants A'.ρ) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) : TopCat.{u} :=
  letI : TopologicalSpace (Rep.quotientToInvariants A' Wj.val.toSubgroup) :=
      flexFactorTopology hlc Wj.val
  TopCat.of ↥(preimFibreSet A' Wj.val c₀)

/-- **The fibre is closed** in the compact layer `A'^W`: it is the preimage of the
point `invariantsToLayer A' W c₀` under the continuous layer norm
`N_{G/W} = layerNorm A' W` (`layerNorm_continuous`), and `{·}` is closed in the
Hausdorff layer (`hlc.t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (single-target fibre closed)
theorem preimFibreSet_isClosed (hlc : IsLevelCompact A') (c₀ : invariants A'.ρ)
    (W : OpenNormalSubgroup G) :
    @IsClosed _ (flexFactorTopology hlc W) (preimFibreSet A' W c₀) := by
  rw [preimFibreSet]
  let tW : TopologicalSpace (Rep.quotientToInvariants A' W.toSubgroup) := flexFactorTopology hlc W
  have : T2Space (Rep.quotientToInvariants A' W.toSubgroup) := hlc.t2Space W.toOpenSubgroup
  have hcont : @Continuous _ _ tW tW (fun w => layerNorm A' W w) :=
    layerNorm_continuous hlc W
  exact isClosed_singleton.preimage hcont

/-- **Fibre-preservation of the transition** `N_{W₂/W₁} = layerNormTransition h`:
it carries `F_{W₁}(c₀)` into `F_{W₂}(c₀)`.  This is the norm transitivity
`N_{G/W₂} ∘ N_{W₂/W₁} = N_{G/W₁}` (`layerNorm_comp_normTransition`): if
`N_{G/W₁}(y) = c₀` then `N_{G/W₂}(N_{W₂/W₁} y) = N_{G/W₁}(y) = c₀`. -/
-- blueprint.tex cf:universal-norms-lc (single-target fibre transition well defined)
theorem preimFibreMap_mem (c₀ : invariants A'.ρ) {W₁ W₂ : OpenNormalSubgroup G}
    (h : W₁ ≤ W₂) {y : Rep.quotientToInvariants A' W₁.toSubgroup}
    (hy : y ∈ preimFibreSet A' W₁ c₀) :
    layerNormTransition (A := A') h y ∈ preimFibreSet A' W₂ c₀ := by
  rw [mem_preimFibreSet] at hy ⊢
  apply Subtype.ext
  rw [layerNorm_comp_normTransition h y, hy, invariantsToLayer_coe, invariantsToLayer_coe]

-- blueprint.tex cf:universal-norms-lc (single-target fibre transition)
@[implicit_reducible]
noncomputable def preimFibreHom (hlc : IsLevelCompact A') (V : OpenNormalSubgroup G)
    (c₀ : invariants A'.ρ) {W₁ W₂ : {W : OpenNormalSubgroup G // W ≤ V}} (h : W₁ ≤ W₂) :
    preimFibreObj hlc V c₀ W₁ ⟶ preimFibreObj hlc V c₀ W₂ :=
  letI : TopologicalSpace (Rep.quotientToInvariants A' W₁.val.toSubgroup) :=
      flexFactorTopology hlc W₁.val
  letI : TopologicalSpace (Rep.quotientToInvariants A' W₂.val.toSubgroup) :=
      flexFactorTopology hlc W₂.val
  TopCat.ofHom
    { toFun := fun y =>
        ⟨layerNormTransition (A := A') (Subtype.coe_le_coe.mpr h) y.val,
          preimFibreMap_mem c₀ (Subtype.coe_le_coe.mpr h) y.property⟩
      continuous_toFun :=
        ((continuous_layerNormTransition hlc (Subtype.coe_le_coe.mpr h)).comp
          continuous_induced_dom).subtype_mk _ }

/-- **The single-target fibre inverse-system functor** over the cofiltered index
`{W ≤ V}`. -/
-- blueprint.tex cf:universal-norms-lc (single-target fibre inverse system)
@[implicit_reducible]
noncomputable def preimFibreFunctor (hlc : IsLevelCompact A') (V : OpenNormalSubgroup G)
    (c₀ : invariants A'.ρ) :
    {W : OpenNormalSubgroup G // W ≤ V} ⥤ TopCat.{u} where
  obj Wj := preimFibreObj hlc V c₀ Wj
  map {W₁ W₂} f := preimFibreHom hlc V c₀ (leOfHom f)
  map_id Wj := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    exact layerNormTransition_self y.val
  map_comp {W₁ W₂ W₃} f g := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    exact (layerNormTransition_comp (Subtype.coe_le_coe.mpr (leOfHom f))
      (Subtype.coe_le_coe.mpr (leOfHom g)) y.val).symm

/-- **The fibre object is a compact space**: a closed subset
(`preimFibreSet_isClosed`) of the compact layer `A'^W` (`hlc.compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (single-target fibre compact)
theorem preimFibreObj_compactSpace (hlc : IsLevelCompact A') (V : OpenNormalSubgroup G)
    (c₀ : invariants A'.ρ) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    CompactSpace ((preimFibreFunctor hlc V c₀).obj Wj) := by
  let tW : TopologicalSpace (Rep.quotientToInvariants A' Wj.val.toSubgroup) :=
      flexFactorTopology hlc Wj.val
  have : @CompactSpace _ tW := hlc.compactSpace Wj.val.toOpenSubgroup
  have hcompact : @IsCompact _ tW (preimFibreSet A' Wj.val c₀) :=
    (preimFibreSet_isClosed hlc c₀ Wj.val).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- **The fibre object is Hausdorff**: a subspace of the Hausdorff layer `A'^W`
(`hlc.t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (single-target fibre Hausdorff)
theorem preimFibreObj_t2Space (hlc : IsLevelCompact A') (V : OpenNormalSubgroup G)
    (c₀ : invariants A'.ρ) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    T2Space ((preimFibreFunctor hlc V c₀).obj Wj) := by
  let tW : TopologicalSpace (Rep.quotientToInvariants A' Wj.val.toSubgroup) :=
      flexFactorTopology hlc Wj.val
  have : @T2Space _ tW := hlc.t2Space Wj.val.toOpenSubgroup
  exact inferInstanceAs (T2Space ↥(preimFibreSet A' Wj.val c₀))

/-! ## The Kőnig coherent section and the norm read-off -/

/-- **Coherent section of the single-target fibre system (Kőnig).**  If every
fibre `F_W(c₀)` is nonempty (`hne`), the cofiltered system of nonempty compact
Hausdorff fibres over `{W ≤ V}` admits a coherent section: a family
`s : ∀ Wj, A'^{Wj}` with each `s Wj ∈ F_{Wj}(c₀)` and
`N_{W₂/W₁}(s W₁) = s W₂` for `W₁ ≤ W₂`.  Proved via
`nonempty_sections_of_compact_t2_cofiltered_system`.  (Mirror of
`productFibre_coherent_section`.) -/
-- blueprint.tex cf:universal-norms-lc (cofiltered limit of nonempty compacts, single-target)
theorem preimFibre_coherent_section (hlc : IsLevelCompact A') (V : OpenNormalSubgroup G)
    (c₀ : invariants A'.ρ)
    (hne : ∀ Wj : {W : OpenNormalSubgroup G // W ≤ V},
        (preimFibreSet A' Wj.val c₀).Nonempty) :
    ∃ s : ∀ Wj : {W : OpenNormalSubgroup G // W ≤ V}, Rep.quotientToInvariants A' Wj.val.toSubgroup,
      (∀ Wj, s Wj ∈ preimFibreSet A' Wj.val c₀) ∧
        ∀ {W₁ W₂ : {W : OpenNormalSubgroup G // W ≤ V}}
          (h : (W₁ : OpenNormalSubgroup G) ≤ W₂),
          layerNormTransition (A := A') h (s W₁) = s W₂ := by
  have : IsCofiltered {W : OpenNormalSubgroup G // W ≤ V} :=
    inferInstanceAs (IsCofiltered ↥(Set.Iic V))
  set FF := preimFibreFunctor hlc V c₀ ⋙ forget TopCat with hFF
  have hsec : FF.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system FF
      (fun Wj => (preimFibreFunctor hlc V c₀).obj Wj |>.str)
      (fun Wj => preimFibreObj_compactSpace hlc V c₀ Wj)
      (fun Wj => preimFibreObj_t2Space hlc V c₀ Wj)
      (fun Wj => (hne Wj).to_subtype)
      (fun {_W₁ _W₂} f => ((preimFibreFunctor hlc V c₀).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  refine ⟨fun Wj => (s Wj).val, fun Wj => (s Wj).property, ?_⟩
  intro W₁ W₂ h
  exact congrArg Subtype.val (hs (homOfLE (Subtype.coe_le_coe.mp h)))

/-- **Norm read-off (the conditional descent conclusion).**  If every fibre
`F_W(c₀)` is nonempty, then the target `c₀` is a `V`-level norm of a per-layer
universal norm: there is `w' ∈ layerUniversalNorms A' V` with `N_{G/V}(w') = c₀`
(compared through the underlying `A'`-value; both sides are `G`-invariants).

Mirror of the final `layerUniversalNorms`/norm read-off inside
`productFibre_assembly`: the coordinates of the coherent section at every finer
`W ≤ V` witness `s_V ∈ ⋂_W N_{V/W}(A'^W) = \UN_V(A')`, and the `V`-fibre condition
gives `N_{G/V}(s_V) = c₀`.

This is CONDITIONAL on `hne` — it is NOT the unconditional `c₀ ∈ normImage A' V`,
which would be circular with the top-level `negOneNormImageDescent`; the
nonemptiness hypothesis is the genuine analytic input supplied downstream from
divisibility + the coherent thread. -/
-- blueprint.tex cf:universal-norms-lc (`c₀ = N_{G/V}(w')`, `w' ∈ \UN_V(A')`, conditional)
theorem preimFibre_universalNorm (hlc : IsLevelCompact A') (V : OpenNormalSubgroup G)
    (c₀ : invariants A'.ρ)
    (hne : ∀ Wj : {W : OpenNormalSubgroup G // W ≤ V},
        (preimFibreSet A' Wj.val c₀).Nonempty) :
    ∃ w' ∈ layerUniversalNorms A' V,
      ((layerNorm A' V w' : Rep.quotientToInvariants A' V.toSubgroup) : A'.V) = (c₀ : A'.V) := by
  obtain ⟨s, hfib, hcoh⟩ := preimFibre_coherent_section hlc V c₀ hne
  refine ⟨s ⟨V, le_refl V⟩, ?_, ?_⟩
  · rw [mem_layerUniversalNorms]
    rintro ⟨W, hW⟩
    exact ⟨s ⟨W, hW⟩, hcoh (W₁ := ⟨W, hW⟩) (W₂ := ⟨V, le_refl V⟩) hW⟩
  · have hf := hfib ⟨V, le_refl V⟩
    rw [mem_preimFibreSet] at hf
    rw [hf, invariantsToLayer_coe]

end ClassFieldTheory
