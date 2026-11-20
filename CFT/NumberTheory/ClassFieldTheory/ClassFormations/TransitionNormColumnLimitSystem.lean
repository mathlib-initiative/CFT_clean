/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransitionNormColumnDeltaMap


/-!
# The cofinal `{W ≤ V}` residual-Tate inverse system (part (a), system-setup)

Task `…-steering-3-1-2-1-4-1`, part (a) of the parent R¹lim-engine deliverable
`…-steering-3-1-2-1-4`.  This module builds, as reusable infrastructure, the
OBJECTS that the limit-level vanishing (part (b), sibling `…-4-2`) is stated
against.  There is NO vanishing proof here.

Fix `V U : OpenNormalSubgroup G` with `hVU : V ≤ U`.  Over the cofinal down-set
`{W : OpenNormalSubgroup G // W ≤ V} = ↥(Set.Iic V)` we build the two residual
Tate inverse systems whose limit connecting map refines the fixed-level
`transitionDelta`:

* **Index category** `residualLimitIndex V := ↥(Set.Iic V)` — a `SemilatticeInf`,
  hence `IsCofilteredOrEmpty` (all the compact-cofiltered König engine
  `nonempty_sections_of_compact_t2_cofiltered_system` requires).  This is the
  same `↥(Set.Iic …)` indexing used by `fibreIndex`
  (`FlexibilityFibreSystem.lean`); we do NOT reinvent it.

* **The `A'`-column inverse system** `transitionColumnZeroSystem A' hVU`
  (this module): the functor
  `W ↦ Ĥ⁰(Γ_W, (A')^W) = (A')^U / N_{U/W}(A')^W`
  `= Rep.quotientToInvariants A' U.toSubgroup ⧸ transitionNormImage A' (W.2.trans hVU)`,
  the codomain of `transitionDelta … (W.2.trans hVU) …`.  Its level maps for
  `W' ≤ W` are the quotient projections induced by the norm-image monotonicity
  `transitionNormImage_mono` (which is just `layerNormTransition_comp`).  This
  is the level-pair analogue of `tateZeroTransition`/`tateZeroLimit`
  (`UniversalNormLimits.lean`) with the *upper* level `U` fixed and the *lower*
  level `W` varying over `{W ≤ V}`; both `map_id` and `map_comp` are proved
  here (the `A'`-column transitions are genuine quotient projections, so the
  functor laws are `Submodule.mapQ_id`/`Submodule.mapQ_comp`).

The `A''`-column inverse system (part 3) and the limit connecting map `δ_lim`
with its `transitionDelta`-refinement statement (part 4) are landed by the two
follow-up children `…-4-1-1` and `…-4-1-2` (they consume the objects and the
index category defined here).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The cofinal `{W ≤ V}` index category -/

/-- The **cofinal down-set index category** `{W : OpenNormalSubgroup G // W ≤ V}`
of the residual-Tate inverse systems, realised as the order interval
`↥(Set.Iic V)`.  A morphism `W' ⟶ W` is `W' ≤ W`; the common lower bound of any
two objects `W₁, W₂` is `W₁ ⊓ W₂ ∈ Set.Iic V`, so as a `SemilatticeInf` it is
`IsCofilteredOrEmpty` — exactly what the compact-cofiltered König engine
`nonempty_sections_of_compact_t2_cofiltered_system` requires (part (b)).

This is the same `↥(Set.Iic …)` indexing as `fibreIndex`
(`FlexibilityFibreSystem.lean`); we reuse it rather than reinventing it. -/
-- blueprint.tex cf:universal-norms-lc (cofinal `{W ≤ V}` residual inverse system)
abbrev residualLimitIndex (V : OpenNormalSubgroup G) : Type u := ↥(Set.Iic V)

/-- The index category `{W ≤ V}` is `IsCofilteredOrEmpty` (`SemilatticeInf`),
confirming the sole categorical hypothesis of the compact-cofiltered König engine
`nonempty_sections_of_compact_t2_cofiltered_system` that part (b) consumes. -/
example (V : OpenNormalSubgroup G) : IsCofilteredOrEmpty (residualLimitIndex V) :=
  inferInstance

/-! ## Monotonicity of the partial norm image over `{W ≤ V}` -/

variable {A' : Rep k G}

/-- **Monotonicity of the partial norm image over the lower level.**  For a nested
chain `W' ≤ W ≤ U` of open normal subgroups, the deeper norm image is contained in
the shallower one:
`N_{U/W'}(A')^{W'} ⊆ N_{U/W}(A')^W`, i.e.
`transitionNormImage A' hW'U ≤ transitionNormImage A' hWU`.

This is the norm-transitivity `layerNormTransition_comp`
`N_{U/W} ∘ N_{W/W'} = N_{U/W'}`: every `N_{U/W'}`-norm is an `N_{U/W}`-norm (of an
`N_{W/W'}`-norm), so `range (N_{U/W'}) ⊆ range (N_{U/W})`.  It is the level-pair
(fixed-`U`, varying-`W`) analogue of `normImage_mono`, and is what makes the
`A'`-column quotient projections well defined. -/
-- blueprint.tex cf:universal-norms (`N_{U/W'} = N_{U/W} ∘ N_{W/W'}` ⇒ image monotone)
theorem transitionNormImage_mono {W' W U : OpenNormalSubgroup G}
    (hW'W : W' ≤ W) (hWU : W ≤ U) :
    transitionNormImage A' (hW'W.trans hWU) ≤ transitionNormImage A' hWU := by
  rintro y ⟨a, rfl⟩
  exact ⟨layerNormTransition (A := A') hW'W a,
    layerNormTransition_comp (A := A') hW'W hWU a⟩

/-! ## The `A'`-column inverse system `W ↦ Ĥ⁰(Γ_W, (A')^W)` -/

variable {V U : OpenNormalSubgroup G} (hVU : V ≤ U)

/-- **The `A'`-column level transition map** for `W' ≤ W` (both `≤ V ≤ U`), the
quotient projection
`Ĥ⁰(Γ_{W'}, (A')^{W'}) = (A')^U / N_{U/W'}(A')^{W'}`
`⟶ Ĥ⁰(Γ_W, (A')^W) = (A')^U / N_{U/W}(A')^W`
induced by the identity on the fixed numerator `(A')^U`, well defined by
`transitionNormImage_mono` (`N_{U/W'} ⊆ N_{U/W}`).  As the lower level `W`
shrinks the norm image grows, so this is the *deflation* direction of the
inverse system (from the finer level `W'` to the coarser level `W`), matching
the `W' ⟶ W` order morphism. -/
-- blueprint.tex cf:universal-norms-lc (degree-`0` residual Tate deflation, fixed `U`)
noncomputable def transitionColumnZeroLevelMap {W' W : OpenNormalSubgroup G}
    (hW'W : W' ≤ W) (hWV : W ≤ V) :
    (Rep.quotientToInvariants A' U.toSubgroup ⧸ transitionNormImage A' ((hW'W.trans hWV).trans hVU))
      →ₗ[k] (Rep.quotientToInvariants A' U.toSubgroup ⧸ transitionNormImage A' (hWV.trans hVU)) :=
  Submodule.mapQ _ _ LinearMap.id (by
    rw [Submodule.comap_id]
    exact transitionNormImage_mono hW'W (hWV.trans hVU))

/-- **The `A'`-column residual-Tate inverse system** over `{W ≤ V}`:
the functor
`W ↦ Ĥ⁰(Γ_W, (A')^W) = (A')^U / N_{U/W}(A')^W`,
which is the codomain of `transitionDelta … (W.2.trans hVU) …`.  Level maps are
the quotient projections `transitionColumnZeroLevelMap`; the functor laws are the
quotient-projection identities `Submodule.mapQ_id`/`Submodule.mapQ_comp`.

This is the level-pair analogue of `tateZeroLimit` (`UniversalNormLimits.lean`)
with the upper level `U` fixed and the lower level `W` varying over `{W ≤ V}`. -/
-- blueprint.tex cf:universal-norms-lc (degree-`0` residual inverse system over `{W ≤ V}`)
noncomputable def transitionColumnZeroSystem :
    residualLimitIndex V ⥤ ModuleCat.{u} k where
  obj W := ModuleCat.of k
    (Rep.quotientToInvariants A' U.toSubgroup ⧸ transitionNormImage A' (W.property.trans hVU))
  map {W' W} f := ModuleCat.ofHom
    (transitionColumnZeroLevelMap (A' := A') hVU (leOfHom f) W.property)
  map_id W := by
    apply ModuleCat.hom_ext
    exact Submodule.mapQ_id _
  map_comp {W₁ W₂ W₃} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      transitionColumnZeroLevelMap, Submodule.mapQ_apply, LinearMap.id_coe, id_eq]

/-- The object of the `A'`-column system at `W ∈ {W ≤ V}` is the degree-`0`
residual Tate quotient `Ĥ⁰(Γ_W, (A')^W) = (A')^U / N_{U/W}(A')^W`. -/
@[simp] theorem transitionColumnZeroSystem_obj (W : residualLimitIndex V) :
    (transitionColumnZeroSystem (A' := A') hVU).obj W
      = ModuleCat.of k
          (Rep.quotientToInvariants A' U.toSubgroup ⧸ transitionNormImage A' (W.property.trans hVU))
              :=
  rfl

/-! ## The `A''`-column residual-Tate inverse system `W ↦ Ĥ⁻¹(Γ_W, (A'')^W)` -/

variable {A'' : Rep k G}

/-- **Trivial-layer norm transition is the identity** (local reproof, to keep
this module's import chain firewall-clean — the identical statement
`layerNormTransition_self` lives in the restricted-deflation module
`RestrictedDeflationTransition.lean`, which we do not import here).  For the
trivial layer `W = W` the deck group `W/(W ∩ W) = W/W` is trivial
(`Subgroup.subgroupOf_self`), so `N_{W/W}`, a sum over that one-element deck
group, is the identity on `(A'')^W`. -/
-- blueprint.tex cf:universal-norms (`N_{W/W} = 𝟙` on the trivial layer)
private theorem layerNormTransition_refl {W : OpenNormalSubgroup G}
    (a : Rep.quotientToInvariants A'' W.toSubgroup) :
    layerNormTransition (A := A'') (le_refl W) a = a := by
  have hss : Subsingleton (W.toSubgroup ⧸ W.toSubgroup.subgroupOf W.toSubgroup) :=
    Subgroup.subgroupOf_self W.toSubgroup ▸ QuotientGroup.subsingleton_quotient_top
  have : Unique (W.toSubgroup ⧸ W.toSubgroup.subgroupOf W.toSubgroup) :=
    uniqueOfSubsingleton 1
  apply Subtype.ext
  rw [layerNormTransition_coe]
  have hnorm : (Representation.norm (resQuotRep A'' W W)) a = a := by
    rw [Representation.norm, LinearMap.sum_apply,
      Finset.sum_eq_single (1 : W.toSubgroup ⧸ W.toSubgroup.subgroupOf W.toSubgroup)]
    · rw [map_one]; rfl
    · intro b _ hb
      exact absurd (Subsingleton.elim b 1) hb
    · intro h
      exact absurd (Finset.mem_univ 1) h
  rw [hnorm]

/-- **Residual equivariance of the norm transition** `N_{W/W'}` for the tower
`W' ≤ W` inside the fixed top `U`.  The transition intertwines the residual deck
actions `resQuotRep A'' W' U` (of `Γ_{W'} = U/W'`) and `resQuotRep A'' W U` (of
`Γ_W = U/W`) through the projection `U/W' ↠ U/W`:
`N_{W/W'}(σ·y) = (π σ)·N_{W/W'}(y)`.  This is the residual analogue of
`layerNormTransition_ρ` (which handles the FULL-group action `G/W' ↠ G/W`); it
reduces to `layerNormTransition_ρ` at the lift `σ = ⟦u⟧`, `u ∈ U`, since
`quotInclHom` sends `⟦u⟧` to `⟦↑u⟧ ∈ G/W'`. -/
-- blueprint.tex cf:universal-norms (residual norm equivariance, `Γ = U/W`)
theorem resQuotRep_layerNormTransition {W' W U : OpenNormalSubgroup G}
    (hW'W : W' ≤ W)
    (σ : U.toSubgroup ⧸ W'.toSubgroup.subgroupOf U.toSubgroup)
    (y : Rep.quotientToInvariants A'' W'.toSubgroup) :
    layerNormTransition (A := A'') hW'W (resQuotRep A'' W' U σ y)
      = resQuotRep A'' W U
          (QuotientGroup.map (W'.toSubgroup.subgroupOf U.toSubgroup)
            (W.toSubgroup.subgroupOf U.toSubgroup) (MonoidHom.id U.toSubgroup)
            (Subgroup.comap_mono hW'W) σ)
          (layerNormTransition (A := A'') hW'W y) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective σ
  simp only [resQuotRep, MonoidHom.coe_comp,
    Function.comp_apply, quotInclHom, QuotientGroup.map_mk,
    Subgroup.coe_subtype]
  exact layerNormTransition_ρ hW'W (↑u) y

/-- **The norm-kernel membership criterion** for the residual layer.  A layer
element `x : (A'')^W` lies in `ₙ(A'')^W = repNormKer (transitionLayerRep A'' W U)`
(the kernel of the residual norm `N_{U/W}`) iff its image under the norm
transition `N_{U/W} = layerNormTransition hWU` vanishes in `A''`. -/
-- blueprint.tex foundations:tate-def (`ₙM = ker N`, residual `Γ = U/W`)
theorem mem_repNormKer_transitionLayerRep {W U : OpenNormalSubgroup G} (hWU : W ≤ U)
    (x : transitionLayerRep A'' W U) :
    x ∈ repNormKer (transitionLayerRep A'' W U)
      ↔ (layerNormTransition (A := A'') hWU
          (x : Rep.quotientToInvariants A'' W.toSubgroup) : A'') = 0 := by
  -- `repNormKer M` is defeq to `ker (Representation.norm (resQuotRep A'' W U))`, a
  -- submodule of the *genuine* subtype `(A'')^W`, so `mem_ker`/`coe_eq_zero`
  -- fire once we phrase membership at that carrier (`↑(transitionLayerRep)` is the
  -- `ModuleCat`-wrapped carrier, on which `SetLike`/`Subtype` lemmas do not fire).
  have h1 : (x ∈ repNormKer (transitionLayerRep A'' W U))
      ↔ (Representation.norm (resQuotRep A'' W U)
          (x : Rep.quotientToInvariants A'' W.toSubgroup) = 0) :=
    LinearMap.mem_ker
  rw [h1, ← ZeroMemClass.coe_eq_zero,
    ← layerNormTransition_coe hWU (x : Rep.quotientToInvariants A'' W.toSubgroup)]

/-- **The residual norm transition preserves the augmentation submodule.**  For
the tower `W' ≤ W ≤ U`, `N_{W/W'}(I_{U/W'}(A'')^{W'}) ⊆ I_{U/W}(A'')^W`, by the
residual equivariance `transitionLayerRep_ρ_layerNormTransition` on the
generators `σ·y - y` of the residual augmentation submodule.  This is the
residual analogue of `layerNormTransition_augSub_le` (which is for the full deck
group `G/W'`). -/
-- blueprint.tex cf:universal-norms (`N_{W/W'}(I_{U/W'}) ⊆ I_{U/W}`, residual)
theorem transitionLayerRep_augSub_le {W' W U : OpenNormalSubgroup G}
    (hW'W : W' ≤ W) (_hWU : W ≤ U) :
    ∀ a ∈ Representation.Coinvariants.ker (resQuotRep A'' W' U),
      layerNormTransition (A := A'') hW'W a
        ∈ Representation.Coinvariants.ker (resQuotRep A'' W U) := by
  intro a ha
  rw [Representation.Coinvariants.ker] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨⟨σ, y⟩, rfl⟩ := hx
      rw [map_sub, resQuotRep_layerNormTransition hW'W σ y]
      exact Representation.Coinvariants.sub_mem_ker _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- **The `A''`-column norm-kernel transition** for `W' ≤ W ≤ U`: the restriction
of the norm transition `N_{W/W'} = layerNormTransition hW'W` to the residual norm
kernels `ₙ(A'')^{W'} → ₙ(A'')^W`.  It is well defined because
`N_{U/W'} = N_{U/W} ∘ N_{W/W'}` (`layerNormTransition_comp`), so an
`N_{U/W'}`-norm-kernel element maps to an `N_{U/W}`-norm-kernel element.  This is
the level-pair (fixed-`U`, varying-`W`) analogue of `normKerTransition`
(`UniversalNormLimits.lean`). -/
-- blueprint.tex cf:universal-norms-lc (residual degree-`(-1)` norm-kernel transition)
noncomputable def transitionColumnNegOneNormKerMap {W' W U : OpenNormalSubgroup G}
    (hW'W : W' ≤ W) (hWU : W ≤ U) :
    repNormKer (transitionLayerRep A'' W' U) →ₗ[k]
      repNormKer (transitionLayerRep A'' W U) where
  toFun x := ⟨layerNormTransition (A := A'') hW'W x.val, by
    rw [mem_repNormKer_transitionLayerRep hWU, layerNormTransition_comp hW'W hWU x.val,
      ← mem_repNormKer_transitionLayerRep (hW'W.trans hWU)]
    exact x.property⟩
  map_add' x y := Subtype.ext (map_add (layerNormTransition (A := A'') hW'W) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (layerNormTransition (A := A'') hW'W) c x.val)

@[simp] theorem transitionColumnNegOneNormKerMap_val {W' W U : OpenNormalSubgroup G}
    (hW'W : W' ≤ W) (hWU : W ≤ U) (x : repNormKer (transitionLayerRep A'' W' U)) :
    (transitionColumnNegOneNormKerMap (A'' := A'') hW'W hWU x).val
      = layerNormTransition (A := A'') hW'W x.val :=
  rfl

/-- **The `A''`-column level transition map** for `W' ≤ W` (both `≤ V ≤ U`): the
induced `k`-linear map on the residual degree-`(-1)` Tate quotients
`Ĥ⁻¹(Γ_{W'}, (A'')^{W'}) ⟶ Ĥ⁻¹(Γ_W, (A'')^W)`, i.e.
`ₙ(A'')^{W'}/I_{U/W'} ⟶ ₙ(A'')^W/I_{U/W}`, induced by the norm transition
`N_{W/W'}` on the norm kernels modulo the augmentation submodules
(`transitionColumnNegOne_repAugInNormKer_le`).  This is the level-pair analogue
of `tateNegOneTransition` (`UniversalNormLimits.lean`) with the upper level `U`
fixed and the lower level `W` varying over `{W ≤ V}`. -/
-- blueprint.tex cf:universal-norms-lc (degree-`(-1)` residual Tate deflation, fixed `U`)
noncomputable def transitionColumnNegOneLevelMap {W' W : OpenNormalSubgroup G}
    (hW'W : W' ≤ W) (hWV : W ≤ V) :
    (repNormKerRep (transitionLayerRep A'' W' U) ⧸
        repAugInNormKer (transitionLayerRep A'' W' U))
      →ₗ[k] (repNormKerRep (transitionLayerRep A'' W U) ⧸
          repAugInNormKer (transitionLayerRep A'' W U)) :=
  Submodule.mapQ _ _ (transitionColumnNegOneNormKerMap (A'' := A'') hW'W (hWV.trans hVU))
    (by
      -- `N_{W/W'}` sends `I_{U/W'}(A'')^{W'}` into `I_{U/W}(A'')^W`
      -- (`transitionLayerRep_augSub_le` transported to the norm-kernel subrep).
      -- `x'' ∈ repAugInNormKer T` unfolds (defeq) to `x''.val ∈ repAugSub T`, and
      -- `(map x'').val = N_{W/W'}(x''.val)` on the norm-kernel values.
      intro x'' hx''
      have hmem : (x''.val : Rep.quotientToInvariants A'' W'.toSubgroup)
          ∈ Representation.Coinvariants.ker (resQuotRep A'' W' U) := hx''
      exact transitionLayerRep_augSub_le hW'W (hWV.trans hVU) x''.val hmem)

-- `repNormKerRep`'s carrier (the `Rep.subrepresentation` object) vs the `repNormKer` subtype that
-- `transitionColumnNegOneNormKerMap` is typed on: `Submodule.mapQ_apply` only matches with the
-- pre-v4.35 defeq check on implicit-argument types (`Rep.subrepresentation` is Mathlib's).
set_option backward.isDefEq.respectTransparency.types false in
/-- **The `A''`-column residual-Tate inverse system** over `{W ≤ V}`: the functor
`W ↦ Ĥ⁻¹(Γ_W, (A'')^W) = ₙ(A'')^W / I_{U/W}(A'')^W`, which is the DOMAIN of
`transitionDelta … (W.2.trans hVU) …`.  Level maps are the residual Tate
deflations `transitionColumnNegOneLevelMap`; functoriality reduces on
norm-kernel values to `layerNormTransition_refl` (`map_id`) and
`layerNormTransition_comp` (`map_comp`).

This is the level-pair analogue of `tateNegOneLimit` (`UniversalNormLimits.lean`)
with the upper level `U` fixed and the lower level `W` varying over `{W ≤ V}`. -/
-- blueprint.tex cf:universal-norms-lc (degree-`(-1)` residual inverse system over `{W ≤ V}`)
noncomputable def transitionColumnNegOneSystem :
    residualLimitIndex V ⥤ ModuleCat.{u} k where
  obj W := ModuleCat.of k
    (repNormKerRep (transitionLayerRep A'' W.val U) ⧸
      repAugInNormKer (transitionLayerRep A'' W.val U))
  map {W' W} f := ModuleCat.ofHom
    (transitionColumnNegOneLevelMap (A'' := A'') hVU (leOfHom f) W.property)
  map_id W := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_coe, id_eq,
      transitionColumnNegOneLevelMap, Submodule.mapQ_apply]
    congr 1
    exact Subtype.ext (layerNormTransition_refl y.val)
  map_comp {W₁ W₂ W₃} f g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      transitionColumnNegOneLevelMap, Submodule.mapQ_apply]
    congr 1
    exact Subtype.ext
      (layerNormTransition_comp (leOfHom f) (leOfHom g) y.val).symm

/-- The object of the `A''`-column system at `W ∈ {W ≤ V}` is the residual
degree-`(-1)` Tate quotient `Ĥ⁻¹(Γ_W, (A'')^W) = ₙ(A'')^W / I_{U/W}(A'')^W`, the
domain of `transitionDelta … (W.2.trans hVU) …`. -/
@[simp] theorem transitionColumnNegOneSystem_obj (W : residualLimitIndex V) :
    (transitionColumnNegOneSystem (A'' := A'') hVU).obj W
      = ModuleCat.of k
          (repNormKerRep (transitionLayerRep A'' W.val U) ⧸
            repAugInNormKer (transitionLayerRep A'' W.val U)) :=
  rfl

end ClassFieldTheory
