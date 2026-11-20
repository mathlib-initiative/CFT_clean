/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Order.LatticeIntervals
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition


/-!
# Part 9: the fibre inverse system for the König step (`i = -1`)

This module assembles the nonempty compact Hausdorff fibres `f_V⁻¹(a_U)` of
`class-formations-5-3-2-2` into a **cofiltered inverse system**
`F_fib : J_U ⥤ TopCat`, ready for the topological Kőnig lemma
`TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system`
(`blueprint.tex` ~7415–7427, `\label{cf:flexibility}`, the `i = -1`
product-space argument).

Fix a level-compact discrete `G`-module `A` (`hlc : IsLevelCompact A`), an open
normal `U`, and a coherent thread `x ∈ augLimit A`; write
`a_U = ⟨x U, hx.2 U⟩ : augSub A U`.

## Contents

* `flexTrans h : flexProd A U V' → flexProd A U V` (for `h : V' ≤ V`) — the
  general layer norm-transition `Ñ_{V/V'}` acting coordinatewise; `flexNTilde`
  is the special case `V = U`. Continuous (`continuous_flexTrans`) and
  compatible with the fibre maps (`flexFV_flexTrans`:
  `f_V ∘ Ñ_{V/V'} = f_{V'}`, from `layerNormTransition_comp`).
* `fibreIndex U := ↥(Set.Iic U)` — the index category `J_U`: open normal
  `V ≤ U`, a `SemilatticeInf` with `OrderTop`, hence `IsCofiltered` (so
  `IsCofilteredOrEmpty`, all König needs). Morphisms `V' ⟶ V` correspond to
  `V' ≤ V`; the meet `V₁ ⊓ V₂` is the common lower bound.
* `fibreFunctor hlc hx : fibreIndex U ⥤ TopCat` — sends `V` to the fibre
  `f_V⁻¹(a_U)` with the subspace topology from `flexProdTopology hlc U V`, and a
  morphism `V' ⟶ V` to the restriction of `flexTrans` (well defined into the
  fibre by `flexFV_flexTrans`, continuous by `continuous_flexTrans`).
* The per-object facts required by König: `fibreFunctor_obj_nonempty`,
  `fibreFunctor_obj_compactSpace`, `fibreFunctor_obj_t2Space`, from
  `flexFV_fibre_nonempty` / `flexFV_fibre_isCompact` / `flexProd_t2Space`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-! ## The general layer transition `Ñ_{V/V'}` on the product -/

section FlexTrans

/-- The general coordinatewise layer norm-transition
`Ñ_{V/V'} : Ã_{V'} → Ã_V`, `a ↦ (σ ↦ N_{V/V'}(a σ))`, for `h : V' ≤ V`. The
ambient coset index `U` (hence the shape `Ã_• = ∏_{σ ∈ G/U} A^•`) is fixed;
`flexNTilde` is the special case `V = U`. Used to wire the fibres over `V' ≤ V`
into an inverse system. -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
@[implicit_reducible]
noncomputable def flexTrans {V' V U : OpenNormalSubgroup G} (h : V' ≤ V) :
    flexProd A U V' → flexProd A U V := fun a σ => layerNormTransition (A := A) h (a σ)

/-- Continuity of the general transition `Ñ_{V/V'}` (coordinatewise
`continuous_layerNormTransition`, assembled by `continuous_pi`). Mirrors
`continuous_flexNTilde` (the `V = U` case). -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
theorem continuous_flexTrans (hlc : IsLevelCompact A) {V' V U : OpenNormalSubgroup G}
    (h : V' ≤ V) :
    @Continuous _ _ (flexProdTopology hlc U V') (flexProdTopology hlc U V) (flexTrans h) := by
  let tV' : TopologicalSpace (Rep.quotientToInvariants A V'.toSubgroup) := flexFactorTopology hlc V'
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlc V
  change @Continuous (G ⧸ U.toSubgroup → Rep.quotientToInvariants A V'.toSubgroup)
      (G ⧸ U.toSubgroup → Rep.quotientToInvariants A V.toSubgroup)
      (flexProdTopology hlc U V') (flexProdTopology hlc U V)
      (fun (a : G ⧸ U.toSubgroup → Rep.quotientToInvariants A V'.toSubgroup) σ =>
        layerNormTransition (A := A) h (a σ))
  refine continuous_pi (fun σ => ?_)
  exact (continuous_layerNormTransition hlc h).comp (continuous_apply σ)

/-- Compatibility of the fibre maps with the transition: `f_V ∘ Ñ_{V/V'} = f_{V'}`,
i.e. `flexFV hVU (flexTrans hVV w) = flexFV (hVV.trans hVU) w`. This is the norm
transitivity `layerNormTransition_comp` propagated through `flexFU`; it makes
`Ñ_{V/V'}` well defined *into the fibre* `f_V⁻¹(a_U)`. -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
theorem flexFV_flexTrans {V' V U : OpenNormalSubgroup G} (hVV : V' ≤ V) (hVU : V ≤ U)
    (w : flexProd A U V') :
    flexFV hVU (flexTrans hVV w) = flexFV (hVV.trans hVU) w := by
  apply Subtype.ext
  rw [flexFV_coe, flexFV_coe]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [flexTrans, layerNormTransition_comp hVV hVU (w σ)]

end FlexTrans

/-! ## The cofiltered index category `J_U` and the fibre functor -/

section FibreSystem

/-- The index category `J_U`: open normal subgroups `V ≤ U`, i.e. `↥(Set.Iic U)`.
As a `SemilatticeInf` with `OrderTop` it is `IsCofiltered` (a morphism `V' ⟶ V`
is `V' ≤ V`, and `V₁ ⊓ V₂` is the common lower bound of `V₁, V₂`), hence
`IsCofilteredOrEmpty` — all the König lemma requires. -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
abbrev fibreIndex (U : OpenNormalSubgroup G) : Type u := ↥(Set.Iic U)

example (U : OpenNormalSubgroup G) : IsCofilteredOrEmpty (fibreIndex U) := inferInstance

variable (hlc : IsLevelCompact A)
  {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A (OrderDual.ofDual W).toSubgroup}
  (hx : x ∈ augLimit A) {U : OpenNormalSubgroup G}

/-- The point `a_U = ⟨x U, hx.2 U⟩ : augSub A U` cut out by the thread `x` at `U`. -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
@[implicit_reducible]
def fibrePoint (hx : x ∈ augLimit A) (U : OpenNormalSubgroup G) : augSub A U :=
  ⟨x (OrderDual.toDual U), hx.2 (OrderDual.toDual U)⟩

/-- The carrier object of the fibre functor at `V ∈ J_U`: the fibre
`f_V⁻¹(a_U)` with the subspace topology of `Ã_V = flexProdTopology hlc U V`. -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
@[implicit_reducible]
noncomputable def fibreObj (V : fibreIndex U) : TopCat.{u} :=
  letI : TopologicalSpace (flexProd A U V.val) := flexProdTopology hlc U V.val
  TopCat.of ↥(flexFV V.property ⁻¹' {fibrePoint hx U})

include hx in
/-- The transition takes the fibre `f_{V'}⁻¹(a_U)` into `f_V⁻¹(a_U)`, by
`flexFV_flexTrans`. -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
theorem fibreMap_mem {V' V : OpenNormalSubgroup G} (hVV : V' ≤ V) (hVU : V ≤ U)
    (a : flexProd A U V') (ha : flexFV (hVV.trans hVU) a = fibrePoint hx U) :
    flexFV hVU (flexTrans hVV a) = fibrePoint hx U := by
  rw [flexFV_flexTrans hVV hVU a]; exact ha

/-- The fibre functor `F_fib : J_U ⥤ TopCat`, sending `V ↦ f_V⁻¹(a_U)` and a
morphism `V' ⟶ V` (`V' ≤ V`) to the restriction of the transition `Ñ_{V/V'}`
(`flexTrans`), well defined into the fibre by `flexFV_flexTrans` and continuous
by `continuous_flexTrans`. -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
@[implicit_reducible]
noncomputable def fibreFunctor : fibreIndex U ⥤ TopCat.{u} where
  obj V := fibreObj hlc hx V
  map {V' V} f :=
    letI tV' : TopologicalSpace (flexProd A U V'.val) := flexProdTopology hlc U V'.val
    letI tV : TopologicalSpace (flexProd A U V.val) := flexProdTopology hlc U V.val
    TopCat.ofHom
      { toFun := fun a =>
          ⟨flexTrans (Subtype.coe_le_coe.mpr (leOfHom f)) a.val,
            fibreMap_mem hx (Subtype.coe_le_coe.mpr (leOfHom f)) V.property a.val a.property⟩
        continuous_toFun :=
          ((continuous_flexTrans hlc (Subtype.coe_le_coe.mpr (leOfHom f))).comp
              continuous_subtypeVal).subtype_mk
            (fun a => fibreMap_mem hx (Subtype.coe_le_coe.mpr (leOfHom f)) V.property a.val
                a.property) }
  map_id V := by
    apply TopCat.ext
    intro a
    apply Subtype.ext
    funext σ
    exact layerNormTransition_self (A := A) _
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro a
    apply Subtype.ext
    funext σ
    exact (layerNormTransition_comp _ _ _).symm

/-! ## Per-object König inputs -/

include hlc hx in
/-- Each fibre object is **nonempty** (`flexFV_fibre_nonempty`). -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
theorem fibreFunctor_obj_nonempty (V : fibreIndex U) :
    Nonempty ((fibreFunctor hlc hx).obj V) := by
  have hne := flexFV_fibre_nonempty (A := A) hx V.property
  exact hne.to_subtype

include hlc hx in
/-- Each fibre object is a **compact space** (`flexFV_fibre_isCompact`). -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
theorem fibreFunctor_obj_compactSpace (V : fibreIndex U) :
    CompactSpace ((fibreFunctor hlc hx).obj V) := by
  let : TopologicalSpace (flexProd A U V.val) := flexProdTopology hlc U V.val
  have hc := flexFV_fibre_isCompact hlc hx V.property
  exact isCompact_iff_compactSpace.mp hc

include hlc hx in
/-- Each fibre object is **Hausdorff** — a subspace of the Hausdorff product
`Ã_V` (`flexProd_t2Space`). -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1)
theorem fibreFunctor_obj_t2Space (V : fibreIndex U) :
    T2Space ((fibreFunctor hlc hx).obj V) := by
  let : TopologicalSpace (flexProd A U V.val) := flexProdTopology hlc U V.val
  have : T2Space (flexProd A U V.val) := flexProd_t2Space hlc U V.val
  exact (inferInstance : T2Space ↥(flexFV V.property ⁻¹' {fibrePoint hx U}))

end FibreSystem

/-! ## Kőnig application and functor-free thread extraction

The fibre functor `fibreFunctor` carries a very heavy `map` field (bundled
topologies + a `Subtype.mk` continuity proof), so `whnf`/`isDefEq` on
`fibreFunctor.obj`/`.map` and on the limit-cone carrier `.pt` is extremely
expensive. Downstream code (augmentation surjectivity) therefore cannot consume
the König thread directly. The lemmas below isolate the single expensive
elaboration here and expose the thread through a **functor-free** interface
(`fibreThread`), whose statement mentions only `flexProd`/`fixedRep`/
`layerNormTransition`, so consumers can `obtain` from it cheaply. -/

section Thread

variable (hlc : IsLevelCompact A)
  {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ, Rep.quotientToInvariants A (OrderDual.ofDual W).toSubgroup}

/-- **Reducible, universe-pinned fibre carrier** `Ã'_{U₀,V} = G ⧸ U₀ → A^V`.

Unlike `flexProd` (a *non-reducible* `def`, so a downstream `obtain` must
`delta`-unfold it and thereby dives into the `Rep.ρ`/`fixedRep` `whnf` loop) and
unlike the *raw* function type `G ⧸ U₀ → Rep.quotientToInvariants A •` (transparent, but with
an unpinned codomain module universe, so the elaborator auto-generalises a
spurious second universe `u₂` and the internal proof's `u₂ =?= u₁` defeq
diverges), this carrier is BOTH:

* **universe-pinned** via the explicit `: Type u` return type — a single
  universe `u`, so `fibreThread'`/`fibreThread'_pack` stay `.{u}` and the
  internal assembly needs no `u₂ =?= u₁` reduction; and
* **reducible** (`abbrev`) — so a fresh downstream `obtain` sees straight
  through it to the function type without any `delta`-unfold, exactly as the
  raw function type did.

This simultaneously makes `fibreThread'` provable (single universe) and
consumable (reducible), resolving the tension recorded on
`class-formations-5-3-2-3-2-2-1-1`. -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1)
abbrev flexFibre (A : Rep k G) (U₀ V : OpenNormalSubgroup G) : Type u :=
  G ⧸ U₀.toSubgroup → Rep.quotientToInvariants A V.toSubgroup

/-- The underlying value of the fibre-functor transition map is the coordinatewise
layer norm-transition `flexTrans`. Definitional; recorded to avoid unfolding the
functor during `whnf`. -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1)
theorem fibreFunctor_map_val (hx : x ∈ augLimit A) {U : OpenNormalSubgroup G}
    {V' V : fibreIndex U} (f : V' ⟶ V) (w : (fibreFunctor hlc hx).obj V') :
    ((((fibreFunctor hlc hx).map f) w).val : flexProd A U V.val)
      = flexTrans (Subtype.coe_le_coe.mpr (leOfHom f)) w.val :=
  rfl

/-- **Kőnig for the fibre system.** The cofiltered limit of the nonempty compact
Hausdorff fibres `f_V⁻¹(a_U)` is nonempty. Isolated as its own lemma so that the
`whnf`-heavy Kőnig application (fibre topology bundling) is elaborated against a
fixed target type once. -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1)
theorem fibreLimitNonempty (hx : x ∈ augLimit A) (U₀ : OpenNormalSubgroup G) :
    Nonempty (TopCat.limitCone (fibreFunctor (U := U₀) hlc hx)).pt :=
  @TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system.{u, u}
    (fibreIndex U₀) _ (fibreFunctor (U := U₀) hlc hx) _
    (fun V => fibreFunctor_obj_nonempty hlc hx V)
    (fun V => fibreFunctor_obj_compactSpace hlc hx V)
    (fun V => fibreFunctor_obj_t2Space hlc hx V)

include hlc in
/-- **Functor-free sections of the fibre system.** Repackages a König thread as a
choice of point `w V hV ∈ Ã_V` in each fibre (`flexFV hV (w V hV) = a_U`)
together with the transition coherence `Ñ_{V/V'}(w V') = w V`, expressed via
`flexTrans`. Crucially the statement uses only the poset order `≤`, the fibre
maps `flexFV`, and the transition `flexTrans` — no `fibreFunctor` object/map and
no category morphisms (`⟶`/`leOfHom`) — so consuming it never triggers the
heavy `fibreFunctor` `whnf`/`isDefEq`, which is confined entirely to this proof. -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1)
theorem fibreSectionsFree (hx : x ∈ augLimit A) (U₀ : OpenNormalSubgroup G) :
    ∃ w : ∀ V : OpenNormalSubgroup G, V ≤ U₀ → flexProd A U₀ V,
      (∀ (V : OpenNormalSubgroup G) (hV : V ≤ U₀),
          ((flexFV hV (w V hV) : augSub A U₀) : Rep.quotientToInvariants A U₀.toSubgroup)
            = x (OrderDual.toDual U₀)) ∧
        ∀ (V' V : OpenNormalSubgroup G) (hV' : V' ≤ V) (hV : V ≤ U₀),
          flexTrans hV' (w V' (hV'.trans hV)) = w V hV := by
  obtain ⟨u⟩ := fibreLimitNonempty hlc hx U₀
  refine ⟨fun V hV => (u.val ⟨V, hV⟩).val,
    fun V hV => congrArg Subtype.val (u.val ⟨V, hV⟩).property, ?_⟩
  intro V' V hV' hV
  have h := congrArg Subtype.val
    (u.property (i := ⟨V', hV'.trans hV⟩) (j := ⟨V, hV⟩)
      (homOfLE (show (⟨V', hV'.trans hV⟩ : fibreIndex U₀) ≤ ⟨V, hV⟩ from hV')))
  rw [fibreFunctor_map_val hlc hx _ (u.val ⟨V', hV'.trans hV⟩)] at h
  exact h

include hlc in
/-- **Functor-free thread extractor for the augmentation surjectivity proof.**
From a coherent thread `x ∈ augLimit A` and an open normal `U₀`, produce the
`U₀`-component `a = ã_{U₀}` of a Kőnig limit thread, together with the two facts
the surjectivity argument needs:

* `∑_{σ ∈ G/U₀} (ρ σ (a σ) - a σ) = x_{U₀}` (the coset-sum map `f_{U₀}` sends `a`
  to the given component `x_{U₀}`), and
* for every open normal `V ≤ U₀`, each coordinate of `a` is an `N_{U₀/V}`-norm
  from `Ã_V` (`∀ σ, N_{U₀/V}(b σ) = a σ`), i.e. `a σ ∈ N_{U₀} A`.

The statement mentions only `flexProd`/`fixedRep`/`layerNormTransition` (its
action `ρ`) — no `fibreFunctor` object/map, no category morphisms — so downstream
code can `obtain` from it cheaply. The witness `a` is bound at the *opaque*
carrier `flexProd A U₀ U₀` (definitionally `G ⧸ U₀ → Rep.quotientToInvariants A U₀`); keeping the
binder opaque is what prevents the consumer's `isDefEq`/`whnf` from unfolding
the fibre carrier down to `fixedRep`/`invariants` and diverging (the heavy
`fibreFunctor` reductions stay confined to `fibreSectionsFree`'s proof). -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1)
theorem fibreThread (hx : x ∈ augLimit A) (U₀ : OpenNormalSubgroup G) :
    ∃ a : flexProd A U₀ U₀,
      (∑ σ : G ⧸ U₀.toSubgroup, ((Rep.quotientToInvariants A U₀.toSubgroup).ρ σ (a σ) - a σ))
          = x (OrderDual.toDual U₀) ∧
        ∀ (V : OpenNormalSubgroup G) (hV : V ≤ U₀),
          ∃ b : flexProd A U₀ V,
            ∀ σ, layerNormTransition (A := A) hV (b σ) = a σ := by
  obtain ⟨w, hmem, hcoh⟩ := fibreSectionsFree hlc hx U₀
  refine ⟨w U₀ (le_refl U₀), ?_, ?_⟩
  · have h := hmem U₀ (le_refl U₀)
    rw [flexFV_coe] at h
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
    rw [layerNormTransition_self]
  · intro V hV
    refine ⟨w V hV, fun σ => ?_⟩
    have h := congrFun (hcoh V U₀ hV (le_refl U₀)) σ
    simpa only [flexTrans] using h

include hlc in
/-- The `V`-layer section of a chosen Kőnig thread over `U₀`, presented at the
*function* carrier `G ⧸ U₀ → A^V` (η-expanded so its declared type is literally
the function type, never `flexProd`). This is the witness family assembled by
`fibreThread'`; keeping it a named `def` (rather than an inline lambda) makes the
conjunct lemmas below and the final assembly refer to *syntactically the same*
term, so no `flexProd`↔function or beta unification is ever forced against the
`fixedRep`-heavy existential. -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1)
-- `irreducible`: assembling `fibreThread'` in term mode forces the elaborator
-- to check the returned `∃` against the `fixedRep`-heavy goal by `isDefEq`; if
-- this witness could delta-unfold to `(fibreSectionsFree …).choose`, that check
-- dives into `fibreSectionsFree`'s proof and hits the `Rep.ρ`/`fixedRep` `whnf`
-- loop. Sealing the def keeps the witness opaque during defeq while the
-- conjunct lemmas still unfold it explicitly via their equation lemma.
@[irreducible] noncomputable def flexThreadWitness (hx : x ∈ augLimit A)
    (U₀ V : OpenNormalSubgroup G) (hV : V ≤ U₀) :
    G ⧸ U₀.toSubgroup → Rep.quotientToInvariants A V.toSubgroup :=
  fun σ => (fibreSectionsFree hlc hx U₀).choose V hV σ

include hlc in
/-- Coset-sum conjunct for `fibreThread'`, stated directly about the `U₀`-diagonal
section `flexThreadWitness … U₀ U₀ (le_refl U₀)` of a Kőnig thread. The goal is a
plain equality — crucially it does **not** mention `flexFV`, so its elaboration
never triggers the diverging `flexFV`/`fixedRep` coercion `whnf`; that coercion
appears only inside the already-typed `choose_spec.1`, consumed by `simpa`. Same
content as `fibreThread`'s first conjunct. -/
-- blueprint.tex cf:flexibility (map f_U on the fibre section, i = -1)
theorem flexThreadWitness_sum (hx : x ∈ augLimit A) (U₀ : OpenNormalSubgroup G) :
    (∑ σ : G ⧸ U₀.toSubgroup, ((Rep.quotientToInvariants A U₀.toSubgroup).ρ σ
          (flexThreadWitness hlc hx U₀ U₀ (le_refl U₀) σ)
        - flexThreadWitness hlc hx U₀ U₀ (le_refl U₀) σ))
      = x (OrderDual.toDual U₀) := by
  -- Reduce to `fibreThread`'s working proof by generalising the (opaque) chosen
  -- section family `w := (fibreSectionsFree …).choose` to a *plain fvar*: the
  -- `flexNTilde`/`layerNormTransition_self` rewrites match cheaply on an fvar,
  -- whereas leaving the `.choose` term in place sends the defeq check into the
  -- `Rep.ρ`/`fixedRep` `whnf` loop documented on this task.
  simp only [flexThreadWitness]
  have hmem := (fibreSectionsFree hlc hx U₀).choose_spec.1
  generalize hw : (fibreSectionsFree hlc hx U₀).choose = w at hmem ⊢
  have h := hmem U₀ (le_refl U₀)
  rw [flexFV_coe] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [layerNormTransition_self]

include hlc in
/-- Per-layer coherence conjunct for `fibreThread'`, about the sections
`flexThreadWitness … U₀ V hV`. Plain per-coordinate equality (no function-typed
`∃`, no `flexFV`); the `flexTrans` coherence from `choose_spec.2` is consumed by
`simpa`. Same content as `fibreThread`'s second conjunct. -/
-- blueprint.tex cf:flexibility (transition Ñ_{U₀/V} on the fibre section, i = -1)
theorem flexThreadWitness_coh (hx : x ∈ augLimit A) {V U₀ : OpenNormalSubgroup G}
    (hV : V ≤ U₀) (σ : G ⧸ U₀.toSubgroup) :
    layerNormTransition (A := A) hV (flexThreadWitness hlc hx U₀ V hV σ)
      = flexThreadWitness hlc hx U₀ U₀ (le_refl U₀) σ := by
  -- Same generalisation trick as `flexThreadWitness_sum`: replace the opaque
  -- `.choose` section family by a plain fvar `w`, then this is verbatim
  -- `fibreThread`'s per-layer coherence proof (`flexTrans` + `congrFun`).
  simp only [flexThreadWitness]
  have hcoh := (fibreSectionsFree hlc hx U₀).choose_spec.2
  generalize hw : (fibreSectionsFree hlc hx U₀).choose = w at hcoh ⊢
  have h := congrFun (hcoh V U₀ hV (le_refl U₀)) σ
  simpa only [flexTrans] using h

/- **Consumable functor-free thread extractor** (design note for `fibreThread'`).
Identical in mathematical content to `fibreThread`, but its statement writes the
fibre carriers via the reducible, universe-pinned `flexFibre A U₀ •`
(= `G ⧸ U₀ → Rep.quotientToInvariants A •`) instead of the non-reducible `flexProd A U₀ •`.

This resolves the provability-vs-consumability tension recorded on
`class-formations-5-3-2-3-2-2-1-1`:

* **Provability.** `flexFibre`'s explicit `: Type u` return type pins the fibre
  carrier's module universe to the single `u`, so `fibreThread'` is
  universe-monomorphic (`.{u}`). The internal assembly then never has to decide
  a rigid `u₂ =?= u₁` between `Rep.V.{u₂}`/`Rep.V.{u₁}` (the documented
  `Rep.ρ`/`fixedRep`/`invariants` `whnf` loop that made the earlier
  module-universe-polymorphic statement unprovable). The proof is the direct
  term-mode assembly `fibreThread'_pack … (flexThreadWitness …) …`.
* **Consumability.** `flexFibre` is a `@[reducible] abbrev`, so a downstream
  `obtain` sees straight through it to the function type with no `delta`-unfold
  (unlike the non-reducible `flexProd`, whose unfold dived into the `whnf`
  loop). Provided the consumer keeps `A` in the same single universe `u` — which
  the entire `i = -1` König construction already forces via
  `flexProd`/`TopCat.{u}`, and which `FlexibilityAugSurj.lean` now pins on its
  `A` — the application needs no `u₂ =?= u₁` reduction and both regression
  `example`s `obtain` within the default heartbeat budget.

The mathematics is carried by three merged helpers: `flexThreadWitness` (the
function-typed witness family), `flexThreadWitness_sum`/`flexThreadWitness_coh`
(the two conjuncts), and `fibreThread'_pack` (the `∃`-assembly). `fibreThread'`
is now fully PROVEN with no `sorry`. -/
/-- Pure packaging step for `fibreThread'`, with **every** witness abstracted as
an opaque fvar hypothesis (`a`, the section family `b`, and the two facts
`h1`/`h2`). Because the anonymous constructor here only ever pairs *fvars* into
the `fixedRep`-heavy nested `∃`, the elaborator never has to `whnf` a concrete
`fixedRep`/`Rep.ρ`-laden witness against the existential motive — which is the
reduction loop that makes a direct `⟨flexThreadWitness …, …⟩` assembly diverge
(verified: term-mode, `refine`, backward inference and an `irreducible` witness
all time out even at 1M heartbeats). `fibreThread'` then just *applies* this
lemma to the concrete data; the application matches by parameter type (per
component) rather than forcing the whole `∃` through `isDefEq`. -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1)
theorem fibreThread'_pack (U₀ : OpenNormalSubgroup G)
    (a : flexFibre A U₀ U₀)
    (h1 : (∑ σ : G ⧸ U₀.toSubgroup, ((Rep.quotientToInvariants A U₀.toSubgroup).ρ σ (a σ) - a σ))
        = x (OrderDual.toDual U₀))
    (b : ∀ (V : OpenNormalSubgroup G), V ≤ U₀ → flexFibre A U₀ V)
    (h2 : ∀ (V : OpenNormalSubgroup G) (hV : V ≤ U₀) (σ : G ⧸ U₀.toSubgroup),
          layerNormTransition (A := A) hV (b V hV σ) = a σ) :
    ∃ a' : flexFibre A U₀ U₀,
      (∑ σ : G ⧸ U₀.toSubgroup, ((Rep.quotientToInvariants A U₀.toSubgroup).ρ σ (a' σ) - a' σ))
          = x (OrderDual.toDual U₀) ∧
        ∀ (V : OpenNormalSubgroup G) (hV : V ≤ U₀),
          ∃ b' : flexFibre A U₀ V,
            ∀ σ, layerNormTransition (A := A) hV (b' σ) = a' σ :=
  ⟨a, h1, fun V hV => ⟨b V hV, h2 V hV⟩⟩

include hlc in
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1)
theorem fibreThread' (hx : x ∈ augLimit A) (U₀ : OpenNormalSubgroup G) :
    ∃ a : flexFibre A U₀ U₀,
      (∑ σ : G ⧸ U₀.toSubgroup, ((Rep.quotientToInvariants A U₀.toSubgroup).ρ σ (a σ) - a σ))
          = x (OrderDual.toDual U₀) ∧
        ∀ (V : OpenNormalSubgroup G) (hV : V ≤ U₀),
          ∃ b : flexFibre A U₀ V,
            ∀ σ, layerNormTransition (A := A) hV (b σ) = a σ :=
  -- With the fibre carrier universe-pinned to a single `u` (via `flexFibre`'s
  -- explicit `Type u`), the internal assembly no longer forces the diverging
  -- `u₂ =?= u₁` reduction, so the direct term-mode assembly from the three
  -- merged helpers compiles immediately. `flexFibre` is reducible, so the
  -- witness family `flexThreadWitness …` (a raw function-typed `def`) fits the
  -- `flexFibre`-typed binders definitionally.
  fibreThread'_pack U₀
    (flexThreadWitness hlc hx U₀ U₀ (le_refl U₀))
    (flexThreadWitness_sum hlc hx U₀)
    (fun V hV => flexThreadWitness hlc hx U₀ V hV)
    (fun _V hV σ => flexThreadWitness_coh hlc hx hV σ)

end Thread

end ClassFieldTheory
