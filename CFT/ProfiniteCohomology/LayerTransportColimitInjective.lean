/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.LayerTransportNaturality
import CFT.ProfiniteCohomology.LayerTransportTermKernel
import CFT.ProfiniteCohomology.LayerTransportCokerCochainColim

/-!
# Part 7: injectivity of the layer-transport colimit map

This module STATES the **injectivity** half of the colimit-iso crux
(`triviality:sylow` clause (2), citing `prop:colim-finite`), i.e. the task
`triviality-2-3-2-2-4-2-1`:

> the colimit-induced map `colimMap (layerTransportNatTrans A H hHc n)` is
> **injective** on underlying `k`-modules.

Together with the surjectivity half (`triviality-2-3-2-2-4-2-2`,
`layerTransport_colimMap_surjective`) this feeds the `bijective ⇒ IsIso`
assembly (`triviality-2-3-2-2-4-2-3`) that discharges
`layerTransport_colimMap_isIso`.

## Why the naive term-wise kernel-chase does NOT work (and the correct route)

Injectivity of the colimit map is **true** (both colimits compute the same
continuous cohomology `Hⁿ_cont(H, res A)`), but it does **not** follow from a
term-wise-injective transport as one might first guess.  The term-wise transport
`continuousLayerTransportMap A H U n`
factors, via the layer-group iso `layerGroupEquiv`, as an isomorphism on
cohomology followed by the map `Hⁿ(Q, A^U) ⟶ Hⁿ(Q, (res A)^{H∩U})` induced by the
coefficient **mono** `coeffComparison` (`Q := H/(H∩U)` finite).  For `n ≥ 1` the
functor `Hⁿ(Q, -)` does **not** preserve monomorphisms — the long exact sequence
gives a generally non-zero kernel `image(Hⁿ⁻¹(Q, M'/M) ⟶ Hⁿ(Q, M))` — so the
term-wise transport is **not** injective and no term-wise kernel-chase closes.

The correct route is the coefficient-colimit route already isolated for
surjectivity:

* the coefficient comparison `A^U ↪ (res A)^{H∩U}` becomes an **isomorphism after
  the filtered colimit over `U`** (`triviality-2-3-2-2-4-2-2-1`; both colimits are
  `res A` by `isColimit_fixedModuleCocone`), so in particular the induced map on
  the colimit of coefficients has **zero kernel**;
* the finite-layer continuous cohomology commutes with the filtered colimit over
  `U`, so the kernel of the colimit transport is the colimit of the term-wise
  kernels, each of which dies at a deeper layer — hence the colimit map is
  injective.

## Main statement (proof deferred)

* `CFT.ProfiniteCohomology.layerTransport_colimMap_injective` — the underlying
  `k`-linear map of `colimMap (layerTransportNatTrans A H hHc n)` is injective,
  under the sole hypotheses `IsDiscrete A` and `H` closed.

The substance is deferred to `triviality-2-3-2-2-4-2-1-1`, which carries out the
coefficient-colimit route above (reusing the coefficient colimit-iso
`triviality-2-3-2-2-4-2-2-1`).
-/

open CategoryTheory CategoryTheory.Limits Rep

namespace CFT.ProfiniteCohomology

universe u

section Injective

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Degree-0 group-cohomology layer transport is a mono.** In degree `0` the
transport `layerTransportMap A H U 0` is `H⁰` of the coefficient mono
`transportCoeff A H U` (`= coeffComparison A H U`, `A^U ↪ (res A)^{H∩U}`): via
`groupCohomology.map_H0Iso_hom_f` it is intertwined with the invariants map of
that mono, and `H⁰(Q, -)` is left exact (preserves monos). -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (degree-0 term transport is mono)
theorem layerTransportMap_zero_mono (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
    Mono (layerTransportMap A H U 0) := by
  have : (U : Subgroup G).Normal := U.isNormal'
  have : ((U : Subgroup G).subgroupOf H).Normal := U.isNormal'.subgroupOf H
  -- The coefficient morphism `transportCoeff` is a mono (`Submodule.inclusion`).
  have hφ : Mono (transportCoeff A H U) :=
    (Rep.mono_iff_injective _).mpr (Submodule.inclusion_injective invariants_le_res)
  have htm : Mono (transportCoeff A H U).toModuleCatHom := inferInstance
  -- Injectivity of the three intertwining pieces of `map_H0Iso_hom_f`.
  have hh : Function.Injective
      ⇑(groupCohomology.H0Iso
        (res (layerHom H U).range.subtype (Rep.quotientToInvariants A (U : Subgroup G)))).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hg : Function.Injective
      ⇑(groupCohomology.shortComplexH0
        (res (layerHom H U).range.subtype (Rep.quotientToInvariants A (U : Subgroup G)))).f :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hf : Function.Injective ⇑(transportCoeff A H U).toModuleCatHom :=
    (ModuleCat.mono_iff_injective _).mp htm
  -- The RHS composite of `map_H0Iso_hom_f` is injective (composite of injectives).
  have heq := groupCohomology.map_H0Iso_hom_f
    (f := (layerGroupEquiv H U).toMonoidHom) (φ := transportCoeff A H U)
  have hrhs : Function.Injective ⇑(ConcreteCategory.hom
      ((groupCohomology.H0Iso
          (res (layerHom H U).range.subtype (Rep.quotientToInvariants A (U : Subgroup G)))).hom ≫
        (groupCohomology.shortComplexH0
          (res (layerHom H U).range.subtype (Rep.quotientToInvariants A (U : Subgroup G)))).f ≫
        (transportCoeff A H U).toModuleCatHom)) := by
    intro a b hab
    simp only [ConcreteCategory.comp_apply] at hab
    exact hh (hg (hf hab))
  -- `map … 0` is a mono: reduce to injectivity via `map_H0Iso_hom_f`.
  change Mono (groupCohomology.map (layerGroupEquiv H U).toMonoidHom (transportCoeff A H U) 0)
  rw [ModuleCat.mono_iff_injective]
  -- `hom (map ≫ rest)` is injective (= RHS composite via `heq`); peel off `rest`.
  have hfun : Function.Injective ⇑(ConcreteCategory.hom
      (groupCohomology.map (layerGroupEquiv H U).toMonoidHom (transportCoeff A H U) 0 ≫
        (groupCohomology.H0Iso
            (Rep.quotientToInvariants (res H.subtype A) ((U : Subgroup G).subgroupOf H))).hom ≫
          (groupCohomology.shortComplexH0
            (Rep.quotientToInvariants (res H.subtype A) ((U : Subgroup G).subgroupOf H))).f)) := by
    rw [heq]; exact hrhs
  have hcomp : ⇑(ConcreteCategory.hom
      (groupCohomology.map (layerGroupEquiv H U).toMonoidHom (transportCoeff A H U) 0 ≫
        (groupCohomology.H0Iso
            (Rep.quotientToInvariants (res H.subtype A) ((U : Subgroup G).subgroupOf H))).hom ≫
          (groupCohomology.shortComplexH0
            (Rep.quotientToInvariants (res H.subtype A) ((U : Subgroup G).subgroupOf H))).f))
      = (⇑(ConcreteCategory.hom
          ((groupCohomology.H0Iso
              (Rep.quotientToInvariants (res H.subtype A) ((U : Subgroup G).subgroupOf H))).hom ≫
            (groupCohomology.shortComplexH0
              (Rep.quotientToInvariants (res H.subtype A) ((U : Subgroup G).subgroupOf H))).f)))
        ∘ ⇑(ConcreteCategory.hom
          (groupCohomology.map (layerGroupEquiv H U).toMonoidHom (transportCoeff A H U) 0)) := rfl
  rw [hcomp] at hfun
  exact hfun.of_comp

omit [TotallyDisconnectedSpace G] in
/-- **Degree-0 continuous layer transport is a mono.** The continuous transport
is the group-cohomology transport conjugated by the finite-group identification
`finiteGroupCohomologyIso`, so it inherits the degree-0 mono. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (degree-0 continuous transport is mono)
theorem continuousLayerTransportMap_zero_mono (U : OpenNormalSubgroup G) :
    Mono (continuousLayerTransportMap A H U 0) := by
  have := layerTransportMap_zero_mono A H U
  unfold continuousLayerTransportMap
  infer_instance

/-- **Degree-0 term-kernel death.** In degree `0` the layer-transport LES has no
connecting map (`H⁻¹ = 0`): the term transport `τ_U` is a term-wise mono, being
the invariants of the coefficient mono `A^U ↪ (res A)^{H∩U}`, and a class killed
by `τ_U` is already `0`, hence dies in the domain colimit. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (degree-0 term-kernel death)
theorem layerTransport_termKernel_dies_deg0 (hA : IsDiscrete A) (hHc : IsClosed (H : Set G))
    {U : (OpenNormalSubgroup G)ᵒᵖ} (a : (uSideLayerSystem A H 0).obj U)
    (ha : (layerTransportNatTrans A H hHc 0).app U a = 0) :
    colimit.ι (uSideLayerSystem A H 0) U a = 0 := by
  -- `hA` is part of the `port-source` statement but unused in degree `0`; kept (binder
  -- names are statement text) and silenced with a use (TechDebt.md Part II §21).
  have _ := hA
  have := continuousLayerTransportMap_zero_mono A H U.unop
  have hinj : Function.Injective (continuousLayerTransportMap A H U.unop 0) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [layerTransportNatTrans_app, ConcreteCategory.comp_apply] at ha
  have ha' : continuousLayerTransportMap A H U.unop 0 a = 0 := by
    simpa using congrArg (ConcreteCategory.hom (hSideCoeffIso A H hHc 0 U).inv) ha
  have haz : a = 0 := (map_eq_zero_iff _ hinj).mp ha'
  rw [haz, map_zero]

/-- **Term-wise kernel-death lemma** (coefficient-colimit route, `prop:colim-finite`).

If a class `a : Hⁿ_cont(HU/U, A^U)` is killed by the term-wise transport
`continuousLayerTransportMap A H U n` (= `layerTransportNatTrans`'s degree-`U`
component), then it already **dies in the colimit** of the domain system
`uSideLayerSystem`: `colimit.ι _ U a = 0`.

This is the heart of the (correct) injectivity route: the term-wise transport is
*not* injective for `n ≥ 1` (`Hⁿ(Q,-)` does not preserve the coefficient mono
`coeffComparison`), but its kernel dies in the colimit because the coefficient
comparison `A^U ↪ (res A)^{H∩U}` becomes an isomorphism after the filtered colimit
over `U` (`triviality-2-3-2-2-4-2-2-1`) and finite-layer continuous cohomology
commutes with that colimit.  The substance is deferred to the focused child
`triviality-2-3-2-2-4-2-1-1-1`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (term transport kernel dies in the colimit)
theorem layerTransport_termKernel_dies (hA : IsDiscrete A) (hHc : IsClosed (H : Set G))
    (n : ℕ)
    {U : (OpenNormalSubgroup G)ᵒᵖ} (a : (uSideLayerSystem A H n).obj U)
    (ha : (layerTransportNatTrans A H hHc n).app U a = 0) :
    colimit.ι (uSideLayerSystem A H n) U a = 0 := by
  -- We show `colim τ` is injective by exactness of the AB5 colimit short complex
  -- `colim δ → colim τ` at its middle term, whose left term `colim coker_{n-1}` is
  -- zero.  This needs the predecessor degree `m` with `m + 1 = n`; degree `0` (no
  -- connecting map) is deferred to a focused child task.
  cases n with
  | zero =>
    exact layerTransport_termKernel_dies_deg0 A H hA hHc a ha
  | succ m =>
    -- `colim τ` kills `x := ι_U a`, since `colimMap τ (ι_U a) = ι_U (τ_U a) = ι_U 0 = 0`.
    have hx : (colimMap (layerTransportNatTrans A H hHc (m + 1))).hom
        (colimit.ι (uSideLayerSystem A H (m + 1)) U a) = 0 := by
      have h := ConcreteCategory.congr_hom (ι_colimMap (layerTransportNatTrans A H hHc (m + 1)) U) a
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
      rw [h, ha, map_zero]
    -- The colimit short complex
    --   `colim coeffCoker m --colim δ--> colim uSide (m+1) --colim τ--> colim hSide (m+1)`.
    set S := layerTransportTermShortComplex A H hHc m (m + 1) rfl with hS
    have hexact := layerTransportTermShortComplex_colim_exact A H hHc m (m + 1) rfl
    rw [ShortComplex.moduleCat_exact_iff] at hexact
    -- `x = ι_U a` lies in `ker (colim τ)`, hence in `im (colim δ)`.
    obtain ⟨y, hy⟩ := hexact (colimit.ι (uSideLayerSystem A H (m + 1)) U a) hx
    -- But the source `colim coeffCoker m` is the zero object, so `colim δ = 0`.
    have hz : IsZero ((S.map (colim (J := (OpenNormalSubgroup G)ᵒᵖ)
        (C := ModuleCat.{u} k))).X₁) :=
      colim_coeffCokerLayerSystem_isZero A H hA hHc m
    have hf0 : (S.map (colim (J := (OpenNormalSubgroup G)ᵒᵖ)
        (C := ModuleCat.{u} k))).f = 0 := hz.eq_of_src _ _
    rw [← hy, hf0]
    rfl

/-- **Injectivity half** of the layer-transport colimit-iso crux
(`triviality:sylow` clause (2), citing `prop:colim-finite`).

For a **closed** subgroup `H ⊆ G` of a profinite group and a **discrete**
`G`-module `A`, the colimit-induced map
`colimMap (layerTransportNatTrans A H hHc n)` is **injective** on the underlying
`k`-modules.

This is proved via the coefficient-colimit route (see the module docstring):
the coefficient comparison `A^U ↪ (res A)^{H∩U}` becomes an iso after the
filtered colimit over `U`, so the colimit transport has zero kernel — the naive
term-wise kernel-chase does *not* work because `Hⁿ(Q, -)` (`n ≥ 1`) does not
preserve monomorphisms. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite (injectivity of the colim transport)
theorem layerTransport_colimMap_injective (hA : IsDiscrete A)
    (hHc : IsClosed (H : Set G)) (n : ℕ) :
    Function.Injective (colimMap (layerTransportNatTrans A H hHc n)).hom := by
  set F := uSideLayerSystem A H n with hFdef
  set G' := hSideLayerSystem A H hHc n with hGdef
  set τ := layerTransportNatTrans A H hHc n with hτdef
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨U, a, rfl⟩ := Concrete.colimit_exists_rep F x
  -- Rewrite `hx` through the colimit-map/leg naturality `ι_colimMap`.
  have hmap : (colimMap τ).hom (colimit.ι F U a) = colimit.ι G' U (τ.app U a) := by
    have h := ConcreteCategory.congr_hom (ι_colimMap τ U) a
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h
    exact h
  rw [hmap] at hx
  -- The image of `a` under the term transport dies in the codomain colimit.
  have hx0 : colimit.ι G' U (τ.app U a) = colimit.ι G' U (0 : G'.obj U) := by
    rw [hx, map_zero]
  obtain ⟨V, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq G'
    (colimit.isColimit G') (τ.app U a) (0 : G'.obj U) hx0
  -- `G'.map g 0 = 0`, so the refined equality says `G'.map f (τ_U a) = 0`.
  rw [map_zero] at hfg
  -- Transport naturality: `G'.map f (τ_U a) = τ_V (F.map f a)`.
  have hnat := ConcreteCategory.congr_hom (τ.naturality f) a
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hnat
  -- Hence the term transport kills `F.map f a` at level `V`.
  have hker : (τ.app V) (F.map f a) = 0 := by rw [hnat, hfg]
  -- Kernel-death: `F.map f a` dies in the domain colimit at level `V`.
  have hdead := layerTransport_termKernel_dies A H hA hHc n (U := V) (F.map f a) hker
  -- And `x = ι_U a = ι_V (F.map f a)` by cocone compatibility.
  have hleg : colimit.ι F U a = colimit.ι F V (F.map f a) := by
    have hw := ConcreteCategory.congr_hom (colimit.w F f) a
    rw [ModuleCat.comp_apply] at hw
    exact hw.symm
  rw [hleg]; exact hdead

end Injective

end CFT.ProfiniteCohomology
