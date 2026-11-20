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
# Part 9: product-space compact-fibre infrastructure for the norm-image descent

This module supplies, for a fixed open normal `V : OpenNormalSubgroup G` and the
finer-level tower `W ≤ V`, the **product-space compact-fibre König
infrastructure** of the blueprint product-space descent step
(blueprint.tex ~7404–7470, `\label{cf:universal-norms-lc}` /
`\label{cf:tate-les-lc-surj}`).  It is the layer that feeds the augmentation
lift `negOneNormImageDescent_cosetLift`
(`CFT/ClassFormations/NegOneNormImageProductDescent.lean`).

## What the blueprint step says

Fix an open normal `V` and an element `a₀ ∈ ⋂_{W ⊆ V} aug_{G/V}(N_{V/W} A^W)`.
For each finer open normal `W ⊆ V` form the compact product
`Ã_W = ∏_{σ ∈ G/V} A^W`, the continuous norm-transition product
`Ñ_{V/W} = ∏_σ N_{V/W} : Ã_W → Ã_V`, and the coset-sum assembly
`f_V : Ã_V → aug_{G/V} A^V`.  The fibre `f_W⁻¹(a₀)` (where
`f_W = f_V ∘ Ñ_{V/W}`) is a nonempty closed subset of the compact `Ã_W`; the
fibres form an inverse system over the cofiltered index `{W ⊆ V}` under the
`Ñ`-transitions, so by `nonempty_sections_of_compact_t2_cofiltered_system` the
cofiltered limit is nonempty.  A coherent section has coordinates in
`⋂_{W ⊆ V} N_{V/W} A^W = \UN{V}{A} = layerUniversalNorms A V`, whence
`a₀ = ∑_σ (σ − 1) a_σ ∈ aug_{G/V}(\UN{V}{A})`.

(The product-space step is genuinely needed — augmentation does not commute with
the intersection over `W`, so the single finer level does not by itself place
the element in one `\UN{V}{A}`.)

## Reuse

The product carrier `Ã_W`, its compact/Hausdorff/topological-group topology, the
maps `f_V`, `Ñ_{V/W}`, `f_V ∘ Ñ_{V/W}` and their continuity, plus the
nonempty/closed/compact fibre lemmas over a *single* finer level are already in
`CFT/ClassFormations/FlexibilityProduct.lean` (there written `flexProd A V W`,
`flexNTilde`, `flexFU`, `flexFV`, `flexFV_fibre_nonempty`, ...).  Here we add the
**finer-tower transition** `productTransition`, the bundled fibre `TopCat`
objects and the inverse-system functor over `{W ≤ V}` (cofiltered via
`Set.Iic V`), run the compact cofiltered-limit Kőnig lemma
`nonempty_sections_of_compact_t2_cofiltered_system`
(`CFT/ProfiniteCohomology/CompactTateLimitExact.lean`), and read off the
blueprint conclusion (`productFibre_assembly`).

The blueprint conclusion is delivered as `productFibre_assembly`: from per-fibre
nonemptiness it produces `(a_σ)` with `a_σ ∈ layerUniversalNorms A V` and
`a₀ = ∑_σ (σ − 1) a_σ`.  A consumer (e.g. `negOneNormImageDescent_cosetLift`)
applies it at the pin `a₀ = ⟨x (OrderDual.toDual V), hx.2 (OrderDual.toDual V)⟩`
for a coherent augmentation-limit element `x ∈ augLimit A`, discharging per-fibre
nonemptiness with `productFibreObj_nonempty`.  (An `augLimit`-component wrapper was
not inlined here because closing the final `augSub`-coercion / `OrderDual`
round-trip defeq at that pin blows past the elaboration budget in this module;
the consumer supplies the pin in its own context.)

Structurally this mirrors `CFT/ClassFormations/FlexibilityEpiFibreSystem.lean`
and `CFT/ClassFormations/FlexibilityUNCarrierSection.lean`.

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
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-! ## The finer-tower transition `Ñ_{W₂/W₁}` on the product `∏_{σ ∈ G/V} A^{·}` -/

/-- **The finer-tower norm-transition product** `Ñ_{W₂/W₁} : Ã_{W₁} → Ã_{W₂}` for
`W₁ ≤ W₂` (both finer than the fixed coarse level `V`), acting coordinatewise by
the layer norm transition `layerNormTransition h : A^{W₁} → A^{W₂}` on the fixed
index set `G/V`.

This generalises `flexNTilde` (whose target is pinned at the coarse level `V`):
`flexNTilde h = productTransition V h` when `W₂ = V`.  It is the transition of
the fibre inverse system over the finer tower `{W ≤ V}`. -/
-- blueprint.tex cf:universal-norms-lc (product transition Ñ_{W₂/W₁}, ~7404–7470)
@[implicit_reducible]
noncomputable def productTransition (V : OpenNormalSubgroup G)
    {W₁ W₂ : OpenNormalSubgroup G} (h : W₁ ≤ W₂) :
    flexProd A V W₁ → flexProd A V W₂ :=
  fun a σ => layerNormTransition (A := A) h (a σ)

/-- **Continuity of the finer-tower transition** `Ñ_{W₂/W₁}`: coordinatewise
`layerNormTransition`, continuous by `continuous_layerNormTransition`, assembled
by `continuous_pi`.  (Mirror of `continuous_flexNTilde`.) -/
-- blueprint.tex cf:universal-norms-lc (continuity of Ñ_{W₂/W₁}, ~7404–7470)
theorem productTransition_continuous (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G)
    {W₁ W₂ : OpenNormalSubgroup G} (h : W₁ ≤ W₂) :
    @Continuous _ _ (flexProdTopology hlc V W₁) (flexProdTopology hlc V W₂)
      (productTransition V h) := by
  let tW₁ : TopologicalSpace (Rep.quotientToInvariants A W₁.toSubgroup) := flexFactorTopology hlc W₁
  let tW₂ : TopologicalSpace (Rep.quotientToInvariants A W₂.toSubgroup) := flexFactorTopology hlc W₂
  change @Continuous (G ⧸ V.toSubgroup → Rep.quotientToInvariants A W₁.toSubgroup)
      (G ⧸ V.toSubgroup → Rep.quotientToInvariants A W₂.toSubgroup)
      (flexProdTopology hlc V W₁) (flexProdTopology hlc V W₂)
      (fun (a : G ⧸ V.toSubgroup → Rep.quotientToInvariants A W₁.toSubgroup) σ =>
        layerNormTransition (A := A) h (a σ))
  refine continuous_pi (fun σ => ?_)
  exact (continuous_layerNormTransition hlc h).comp (continuous_apply σ)

/-- **Compatibility with the coset-sum assembly** `f_W = f_V ∘ Ñ_{V/W}`.  For a
tower `W₁ ≤ W₂ ≤ V` the fibre-pinning map is unchanged by inserting the
intermediate transition: `f_{W₂} ∘ Ñ_{W₂/W₁} = f_{W₁}` on `Ã_{W₁}`, i.e.
`flexFV h₂ ∘ productTransition V h = flexFV (h.trans h₂)`.  This is the norm
transitivity `N_{V/W₂} ∘ N_{W₂/W₁} = N_{V/W₁}` (`layerNormTransition_comp`)
applied coordinatewise; it is what makes the fibre inverse system well defined. -/
-- blueprint.tex cf:universal-norms-lc (f_{W₂} ∘ Ñ = f_{W₁}, ~7404–7470)
theorem flexFV_productTransition {V W₁ W₂ : OpenNormalSubgroup G} (h : W₁ ≤ W₂)
    (h₂ : W₂ ≤ V) (a : flexProd A V W₁) :
    flexFV h₂ (productTransition V h a) = flexFV (h.trans h₂) a := by
  apply Subtype.ext
  rw [flexFV_coe, flexFV_coe]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [productTransition, layerNormTransition_comp h h₂ (a σ)]

/-! ## The fibre objects and the inverse-system functor over `{W ≤ V}` -/

/-- **The product-space fibre object** at a finer level `Wj = ⟨W, W ≤ V⟩`, pinned
by a target `a₀ ∈ aug_{G/V} A^V`: the subspace
`f_W⁻¹(a₀) = {a ∈ Ã_W | f_V(Ñ_{V/W} a) = a₀}` of the compact product `Ã_W`, with
the `flexProdTopology` subspace topology, bundled as a `TopCat`.  (Mirror of
`flexEpiFibreObj`.) -/
-- blueprint.tex cf:universal-norms-lc (product-space fibre object, ~7404–7470)
@[implicit_reducible]
noncomputable def productFibreObj (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G)
    (a₀ : augSub A V) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) : TopCat.{u} :=
  letI : TopologicalSpace (flexProd A V Wj.val) := flexProdTopology hlc V Wj.val
  TopCat.of ↥(flexFV Wj.property ⁻¹' {a₀})

/-- **The fibre is closed** in the compact product `Ã_W`: it is the preimage of
the point `a₀` under the continuous coset-sum assembly `f_W = flexFV h`
(`continuous_flexFV`), pushed to the Hausdorff layer `A^V` through the injection
`Subtype.val` (`isClosed_singleton`).  (Arbitrary-target analogue of
`flexFV_fibre_isClosed`.) -/
-- blueprint.tex cf:universal-norms-lc (product-space fibre closed, ~7404–7470)
theorem productFibreSet_isClosed (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G)
    (a₀ : augSub A V) {W : OpenNormalSubgroup G} (h : W ≤ V) :
    @IsClosed _ (flexProdTopology hlc V W) (flexFV h ⁻¹' {a₀}) := by
  let tD : TopologicalSpace (flexProd A V W) := flexProdTopology hlc V W
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlc V
  have : T2Space (Rep.quotientToInvariants A V.toSubgroup) := hlc.t2Space V.toOpenSubgroup
  have hgcont : @Continuous _ _ (flexProdTopology hlc V W) tV
      (fun a => ((flexFV h a : augSub A V) : Rep.quotientToInvariants A V.toSubgroup)) :=
    (continuous_induced_dom).comp (continuous_flexFV hlc h)
  have hset : (flexFV h ⁻¹' {a₀})
      = (fun a => ((flexFV h a : augSub A V) : Rep.quotientToInvariants A V.toSubgroup)) ⁻¹'
          {(a₀ : Rep.quotientToInvariants A V.toSubgroup)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Subtype.ext_iff
  rw [hset]
  exact (isClosed_singleton).preimage hgcont

/-- **Fibre-preservation of the transition** `Ñ_{W₂/W₁}`: it carries the fibre
`f_{W₁}⁻¹(a₀)` into `f_{W₂}⁻¹(a₀)`.  This is `flexFV_productTransition`. -/
-- blueprint.tex cf:universal-norms-lc (product-space fibre transition well defined, ~7404–7470)
theorem productFibreMap_mem {V : OpenNormalSubgroup G} (a₀ : augSub A V)
    {W₁ W₂ : OpenNormalSubgroup G} (h : W₁ ≤ W₂) (h₂ : W₂ ≤ V) {y : flexProd A V W₁}
    (hy : flexFV (h.trans h₂) y = a₀) :
    productTransition V h y ∈ flexFV h₂ ⁻¹' {a₀} := by
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [flexFV_productTransition h h₂ y]
  exact hy

-- blueprint.tex cf:universal-norms-lc (product-space fibre transition, ~7404–7470)
@[implicit_reducible]
noncomputable def productFibreHom (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G)
    (a₀ : augSub A V) {W₁ W₂ : {W : OpenNormalSubgroup G // W ≤ V}} (h : W₁ ≤ W₂) :
    productFibreObj hlc V a₀ W₁ ⟶ productFibreObj hlc V a₀ W₂ :=
  letI : TopologicalSpace (flexProd A V W₁.val) := flexProdTopology hlc V W₁.val
  letI : TopologicalSpace (flexProd A V W₂.val) := flexProdTopology hlc V W₂.val
  TopCat.ofHom
    { toFun := fun y =>
        ⟨productTransition V (Subtype.coe_le_coe.mpr h) y.val,
          productFibreMap_mem a₀ (Subtype.coe_le_coe.mpr h) W₂.property y.property⟩
      continuous_toFun :=
        ((productTransition_continuous hlc V (Subtype.coe_le_coe.mpr h)).comp
          continuous_induced_dom).subtype_mk _ }

/-- **The product-space fibre inverse-system functor** over the cofiltered index
`{W ≤ V}`. -/
-- blueprint.tex cf:universal-norms-lc (product-space fibre inverse system, ~7404–7470)
@[implicit_reducible]
noncomputable def productFibreFunctor (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G)
    (a₀ : augSub A V) :
    {W : OpenNormalSubgroup G // W ≤ V} ⥤ TopCat.{u} where
  obj Wj := productFibreObj hlc V a₀ Wj
  map {W₁ W₂} f := productFibreHom hlc V a₀ (leOfHom f)
  map_id Wj := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    funext σ
    exact layerNormTransition_self (y.val σ)
  map_comp {W₁ W₂ W₃} f g := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    funext σ
    exact (layerNormTransition_comp (Subtype.coe_le_coe.mpr (leOfHom f))
      (Subtype.coe_le_coe.mpr (leOfHom g)) (y.val σ)).symm

/-- **The fibre object is a compact space**: a closed subset
(`productFibreSet_isClosed`) of the compact product `Ã_W`
(`flexProd_compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (product-space fibre compact, ~7404–7470)
theorem productFibreObj_compactSpace (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G)
    (a₀ : augSub A V) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    CompactSpace ((productFibreFunctor hlc V a₀).obj Wj) := by
  let tD : TopologicalSpace (flexProd A V Wj.val) := flexProdTopology hlc V Wj.val
  have : @CompactSpace _ tD := flexProd_compactSpace hlc V Wj.val
  have hcompact : @IsCompact _ tD (flexFV Wj.property ⁻¹' {a₀}) :=
    (productFibreSet_isClosed hlc V a₀ Wj.property).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- **The fibre object is Hausdorff**: a subspace of the Hausdorff product `Ã_W`
(`flexProd_t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (product-space fibre Hausdorff, ~7404–7470)
theorem productFibreObj_t2Space (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G)
    (a₀ : augSub A V) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    T2Space ((productFibreFunctor hlc V a₀).obj Wj) := by
  let tD : TopologicalSpace (flexProd A V Wj.val) := flexProdTopology hlc V Wj.val
  have : @T2Space _ tD := flexProd_t2Space hlc V Wj.val
  exact inferInstanceAs (T2Space ↥(flexFV Wj.property ⁻¹' {a₀}))

/-! ## Per-fibre nonemptiness (from an augmentation-limit element) -/

/-- **Per-fibre nonemptiness** at each finer level `Wj`, when the pin `a₀` is the
`V`-component of a coherent augmentation-limit element `x ∈ I_G A = augLimit A`.
This is the analytic input of the blueprint step (~7404–7470): because
`a₀ = N_{V/W}(x_W)` with `x_W ∈ aug_{G/W} A^W` (limit coherence,
`augLimit_transition`), `a₀ ∈ aug_{G/V}(N_{V/W} A^W)`, so the fibre `f_W⁻¹(a₀)`
is nonempty.  Reuses the proven `flexFV_fibre_nonempty`. -/
-- blueprint.tex cf:universal-norms-lc (per-fibre nonemptiness, ~7404–7470)
theorem productFibreObj_nonempty (V : OpenNormalSubgroup G)
    {x : ∀ W' : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A
        (OrderDual.ofDual W').toSubgroup}
    (hx : x ∈ augLimit A) (Wj : {W : OpenNormalSubgroup G // W ≤ V}) :
    (flexFV Wj.property ⁻¹'
        {(⟨x (OrderDual.toDual V), hx.2 (OrderDual.toDual V)⟩ : augSub A V)}).Nonempty :=
  flexFV_fibre_nonempty hx Wj.property

/-! ## The Kőnig coherent section and the blueprint conclusion -/

/-- **Coherent section of the product-space fibre system (Kőnig).**  If every
fibre `f_W⁻¹(a₀)` is nonempty (`hne`), the cofiltered system of nonempty compact
Hausdorff fibres over `{W ≤ V}` admits a coherent section: a family
`s : ∀ Wj, Ã_{Wj}` with each `s Wj ∈ f_{Wj}⁻¹(a₀)` and
`Ñ_{W₂/W₁}(s W₁) = s W₂` for `W₁ ≤ W₂`.  Proved via
`nonempty_sections_of_compact_t2_cofiltered_system`.  (Mirror of
`flexibilityLimit_UNcarrier_coherent_section`.) -/
-- blueprint.tex cf:universal-norms-lc (cofiltered limit of nonempty compacts, ~7404–7470)
theorem productFibre_coherent_section (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G)
    (a₀ : augSub A V)
    (hne : ∀ Wj : {W : OpenNormalSubgroup G // W ≤ V},
        (flexFV Wj.property ⁻¹' {a₀}).Nonempty) :
    ∃ s : ∀ Wj : {W : OpenNormalSubgroup G // W ≤ V}, flexProd A V Wj.val,
      (∀ Wj, flexFV Wj.property (s Wj) = a₀) ∧
        ∀ {W₁ W₂ : {W : OpenNormalSubgroup G // W ≤ V}}
          (h : (W₁ : OpenNormalSubgroup G) ≤ W₂),
          productTransition V h (s W₁) = s W₂ := by
  have : IsCofiltered {W : OpenNormalSubgroup G // W ≤ V} :=
    inferInstanceAs (IsCofiltered ↥(Set.Iic V))
  set FF := productFibreFunctor hlc V a₀ ⋙ forget TopCat with hFF
  have hsec : FF.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system FF
      (fun Wj => (productFibreFunctor hlc V a₀).obj Wj |>.str)
      (fun Wj => productFibreObj_compactSpace hlc V a₀ Wj)
      (fun Wj => productFibreObj_t2Space hlc V a₀ Wj)
      (fun Wj => (hne Wj).to_subtype)
      (fun {_W₁ _W₂} f => ((productFibreFunctor hlc V a₀).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  refine ⟨fun Wj => (s Wj).val, fun Wj => (s Wj).property, ?_⟩
  intro W₁ W₂ h
  exact congrArg Subtype.val (hs (homOfLE (Subtype.coe_le_coe.mp h)))


/-- **Product-space assembly (the blueprint conclusion, ~7404–7430).**  If every
fibre `f_W⁻¹(a₀)` is nonempty, then `a₀` is an augmentation of universal norms:
there is a family `(a_σ)_{σ ∈ G/V}` with each `a_σ ∈ layerUniversalNorms A V`
and `a₀ = ∑_σ (σ − 1) a_σ`.  See module header for the proof outline. -/
-- blueprint.tex cf:universal-norms-lc (a₀ ∈ aug_{G/V}(UN), ~7404–7430)
theorem productFibre_assembly (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G)
    (a₀ : augSub A V)
    (hne : ∀ Wj : {W : OpenNormalSubgroup G // W ≤ V},
        (flexFV Wj.property ⁻¹' {a₀}).Nonempty) :
    ∃ a : G ⧸ V.toSubgroup → Rep.quotientToInvariants A V.toSubgroup,
      (∀ σ, a σ ∈ layerUniversalNorms A V) ∧
        (∑ σ : G ⧸ V.toSubgroup, ((Rep.quotientToInvariants A V.toSubgroup).ρ σ (a σ) - a σ))
          = (a₀ : Rep.quotientToInvariants A V.toSubgroup) := by
  classical
  obtain ⟨s, hfib, hcoh⟩ := productFibre_coherent_section hlc V a₀ hne
  refine ⟨s ⟨V, le_refl V⟩, ?_, ?_⟩
  · intro σ
    rw [mem_layerUniversalNorms]
    rintro ⟨W, hW⟩
    exact ⟨(s ⟨W, hW⟩) σ,
      congrArg (fun t : flexProd A V V => t σ)
        (hcoh (W₁ := ⟨W, hW⟩) (W₂ := ⟨V, le_refl V⟩) hW)⟩
  · have hf := congrArg Subtype.val (hfib ⟨V, le_refl V⟩)
    rw [flexFV_coe] at hf
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) hf
    rw [layerNormTransition_self]

end ClassFieldTheory
