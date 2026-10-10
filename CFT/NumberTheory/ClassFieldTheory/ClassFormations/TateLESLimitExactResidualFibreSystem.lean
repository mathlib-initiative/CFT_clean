/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactResidualFibre


/-!
# LIMIT-LEVEL (a2-2): cofiltered packaging + functor-free residual thread extractor

Task `dual-abstract-htate-flexibility-reroute-…-1-1-2-2` (child a2-2), the second
module of the a2 split, building on a2-1
(`TateLESLimitExactResidualFibre.lean`).  It assembles the per-level residual
fibre object of a2-1 into the cofiltered inverse system whose sections are the
coherent `A'`-norm-family threads, and exposes the *functor-free* thread
extractor whose coordinates land in the residual family
`A'(U) = unResidualSub A' A A'' i j U`.

## Reuse route (recorded on the a2 parent)

The generic `flexProd`/`flexFV`/`flexTrans`/`fibreFunctor`/`fibreThread'`
machinery of `FlexibilityProduct.lean` + `FlexibilityFibreSystem.lean` is written
for a *bare* `Rep` and its `augLimit`/`layerUniversalNorms`, NOT tied to a
`FlexibleFamily`.  Since `A'` is a `Rep`, all of it INSTANTIATES at `A := A'`
directly: the cofiltered index `fibreIndex U`, its `IsCofilteredOrEmpty`
instance, the residual fibre functor, its per-object König inputs, and the
functor-free thread extractor `fibreThread'` are the generic constructions at
`A := A'`.  The residual `FlexibleFamily A'` packaging of a2-1 enters ONLY to
conclude the extracted thread's coordinates land in the residual
`A'(U) = unResidualSub …` — exactly as `augLimit_le_augLimitSub`
(`FlexibilityAugSurj.lean:96`) uses `F.layerUniversalNorms_le` to land in
`F.sub`.

## What this delivers

* `ClassFieldTheory.residualFibreFunctor hlc' hx U` — the residual fibre
  functor `A'(U)`-analogue of `fibreFunctor` (`FlexibilityFibreSystem.lean`) into
  `TopCat.{u}`, over the cofiltered index `fibreIndex U`, sending `V ↦ f_V⁻¹(a_U)`
  with the subspace topology from `flexProdTopology (A := A') U V` and a morphism
  `V' ⟶ V` to the restriction of `flexTrans`.  Definitionally the generic
  `fibreFunctor` at `A := A'`.
* `residualFibreFunctor_obj_nonempty` / `_compactSpace` / `_t2Space` — the
  per-object König inputs for the residual system (the a2-1 fibre
  nonempty/closed/compact facts, exposed through the generic König-input lemmas
  at `A := A'`).
* `ClassFieldTheory.residualFibreThread hlc' hij hx U₀` — the **functor-free
  residual thread extractor**, the `A'(U)`-analogue of `fibreThread'`
  (`FlexibilityFibreSystem.lean`) fused with the residual-anchoring bridge
  `residualFlexibleFamily_layerUniversalNorms_le_sub` (a2-1).  From a coherent
  `A'`-augmentation thread `x ∈ augLimit A'` it produces the `U₀`-component of a
  König limit thread whose coordinates lie in the residual
  `A'(U₀) = unResidualSub A' A A'' i j U₀`.  Its statement mentions only
  `flexFibre`/`Rep.quotientToInvariants`/`layerNormTransition`/`unResidualSub` — no
  `fibreFunctor` object/map — so child (b) can `obtain` from it cheaply, exactly
  the whnf-avoidance design of `fibreThread'`.

## Firewall

This host imports only `FlexibilityFibreSystem`, `LayerUniversalNorms`, and the
a2-1 module `TateLESLimitExactResidualFibre` — all verified CLEAN of the seven
forbidden negative-range descent modules (`TateLESThreadSourceVanish`,
`UNRelNegOneFibreCofinal`, `NegOneNormImageProductDescent`,
`NegOneUniversalNormDescentML`, `NegOneNormPreimageASubStep2`,
`NegOneNormKernelMLCore`, `NegOneFibreNonemptyBelowBarrier`); re-verified by a
transitive-import grep.

-- blueprint.tex cf:flexibility (~7378–7400: flexible family + product-space fibre)
-- blueprint.tex cf:tate-les-lc-surj (~7404–7470: level surjectivity input)
-/

@[expose] public section

open Representation ContinuousCohomology CategoryTheory

namespace ClassFieldTheory

universe u

-- The whole `i = -1` König construction lives in a single universe `u`
-- (`flexProd`/`fibreObj`/`TopCat.{u}` all pin the module universe to `u`), so we
-- fix the module universes of `A' A A''` to `u`, matching `FlexibilityAugSurj`.
-- This lets the universe-monomorphic `fibreThread'` be consumed without an
-- `isDefEq` loop.
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A' A A'' : Rep.{u, u, u} k G} {i : A' ⟶ A} {j : A ⟶ A''}

variable {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ,
  Rep.quotientToInvariants A' (OrderDual.ofDual W).toSubgroup}

/-! ## Items 1 & 2: the residual fibre functor and its König inputs

Instantiations of `fibreFunctor` and its per-object certificates at `A := A'`. -/

/-- **The residual fibre functor** `F_fib^{A'} : J_U ⥤ TopCat`, the `A'(U)`-analogue
of `fibreFunctor` (`FlexibilityFibreSystem.lean`).  Over the cofiltered index
`fibreIndex U = ↥(Set.Iic U)` (`IsCofilteredOrEmpty`), it sends `V ↦ f_V⁻¹(a_U)`
with the subspace topology from `flexProdTopology (A := A') U V`, and a morphism
`V' ⟶ V` to the restriction of `flexTrans` (well defined into the fibre by
`flexFV_flexTrans`, continuous by `continuous_flexTrans`).  Definitionally the
generic `fibreFunctor` at `A := A'`; `A'` is a `Rep`, so the generic
construction applies verbatim (a2 reconnaissance route). -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1, residual family A'(U))
noncomputable def residualFibreFunctor (hlc' : IsLevelCompact A')
    (hx : x ∈ augLimit A') (U : OpenNormalSubgroup G) : fibreIndex U ⥤ TopCat.{u} :=
  fibreFunctor (A := A') (U := U) hlc' hx

/-- Each residual fibre object is **nonempty** — the generic König nonempty input
`fibreFunctor_obj_nonempty` at `A := A'` (which rests on `flexFV_fibre_nonempty`,
mirrored for the residual family by `residualFlexFibre_nonempty` in a2-1). -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1, residual family A'(U))
theorem residualFibreFunctor_obj_nonempty (hlc' : IsLevelCompact A')
    (hx : x ∈ augLimit A') {U : OpenNormalSubgroup G} (V : fibreIndex U) :
    Nonempty ((residualFibreFunctor hlc' hx U).obj V) :=
  fibreFunctor_obj_nonempty hlc' hx V

/-- Each residual fibre object is a **compact space** — the generic König compact
input `fibreFunctor_obj_compactSpace` at `A := A'` (which rests on
`flexFV_fibre_isCompact`, mirrored by `residualFlexFibre_isCompact` in a2-1). -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1, residual family A'(U))
theorem residualFibreFunctor_obj_compactSpace (hlc' : IsLevelCompact A')
    (hx : x ∈ augLimit A') {U : OpenNormalSubgroup G} (V : fibreIndex U) :
    CompactSpace ((residualFibreFunctor hlc' hx U).obj V) :=
  fibreFunctor_obj_compactSpace hlc' hx V

/-- Each residual fibre object is **Hausdorff** — the generic König `T2Space` input
`fibreFunctor_obj_t2Space` at `A := A'` (a subspace of the Hausdorff product
`Ã'_V`). -/
-- blueprint.tex cf:flexibility (fibre inverse system, i = -1, residual family A'(U))
theorem residualFibreFunctor_obj_t2Space (hlc' : IsLevelCompact A')
    (hx : x ∈ augLimit A') {U : OpenNormalSubgroup G} (V : fibreIndex U) :
    T2Space ((residualFibreFunctor hlc' hx U).obj V) :=
  fibreFunctor_obj_t2Space hlc' hx V

/-! ## Item 3: the functor-free residual thread extractor -/

/-- Pure packaging step for `residualFibreThread`, with **every** witness
abstracted as an opaque fvar hypothesis (the diagonal section `a`, its coset-sum
`h1`, the residual-membership `hsub`, and the per-layer coherence `h3`).  As with
`fibreThread'_pack` (`FlexibilityFibreSystem.lean`), the anonymous constructor
here only ever pairs *fvars* into the `Rep.quotientToInvariants`-heavy nested existential, so the
elaborator never has to `whnf` a concrete `Rep.quotientToInvariants`/`Rep.rho`-laden witness
against the existential motive.  `residualFibreThread` then simply *applies* it. -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1, family A'(U))
theorem residualFibreThread_pack (U0 : OpenNormalSubgroup G)
    (a : flexFibre A' U0 U0)
    (h1 : (∑ σ : G ⧸ U0.toSubgroup,
        ((Rep.quotientToInvariants A' U0.toSubgroup).ρ σ (a σ) - a σ))
        = x (OrderDual.toDual U0))
    (hsub : ∀ σ, a σ ∈ unResidualSub A' A A'' i j U0)
    (h3 : ∀ (V : OpenNormalSubgroup G) (hV : V ≤ U0),
        ∃ b : flexFibre A' U0 V, ∀ σ, layerNormTransition (A := A') hV (b σ) = a σ) :
    ∃ a' : flexFibre A' U0 U0,
      (∑ σ : G ⧸ U0.toSubgroup,
        ((Rep.quotientToInvariants A' U0.toSubgroup).ρ σ (a' σ) - a' σ))
          = x (OrderDual.toDual U0) ∧
        (∀ σ, a' σ ∈ unResidualSub A' A A'' i j U0) ∧
        ∀ (V : OpenNormalSubgroup G) (hV : V ≤ U0),
          ∃ b : flexFibre A' U0 V,
            ∀ σ, layerNormTransition (A := A') hV (b σ) = a' σ :=
  ⟨a, h1, hsub, h3⟩

/-- **Functor-free residual thread extractor.**  The `A'(U)`-analogue of
`fibreThread'` (`FlexibilityFibreSystem.lean`) fused with the residual-anchoring
bridge `residualFlexibleFamily_layerUniversalNorms_le_sub` (a2-1).  From a
coherent `A'`-augmentation thread `x ∈ augLimit A'` and an open normal `U₀`,
apply König to the residual fibre system and extract the `U₀`-component `a` of a
limit thread, together with the three facts child (b) needs:

* the coset-sum `∑_{σ ∈ G/U₀} (ρ σ (a σ) - a σ) = x_{U₀}` (the fibre map `f_{U₀}`
  sends `a` to the given component);
* **the residual anchoring** `∀ σ, a σ ∈ A'(U₀) = unResidualSub A' A A'' i j U₀`;
  each coordinate is a per-layer universal norm `∈ \UN_{U₀}(A')` (from the
  per-layer coherence), which the flexibility field `\UN_{U₀}(A') ⊆ A'(U₀)` of
  a2-1 (`residualFlexibleFamily_layerUniversalNorms_le_sub`, needs `hij`) lands
  in the residual submodule; and
* the per-layer coherence: each coordinate is an `N_{U₀/V}`-norm from `Ã'_V` for
  every open normal `V ≤ U₀`.

The statement mentions only `flexFibre`/`Rep.quotientToInvariants`/`layerNormTransition`/
`unResidualSub` (no `fibreFunctor` object/map, no category morphisms), so child
(b) can `obtain` from it cheaply, per the `fibreThread'` whnf-avoidance design. -/
-- blueprint.tex cf:flexibility (augmentation product-space argument, i = -1, family A'(U))
-- blueprint.tex cf:tate-les-lc-surj (thread coordinates land in A'(U) via ⊆ field)
theorem residualFibreThread (hlc' : IsLevelCompact A') (hij : i ≫ j = 0)
    (hx : x ∈ augLimit A') (U₀ : OpenNormalSubgroup G) :
    ∃ a : flexFibre A' U₀ U₀,
      (∑ σ : G ⧸ U₀.toSubgroup,
        ((Rep.quotientToInvariants A' U₀.toSubgroup).ρ σ (a σ) - a σ))
          = x (OrderDual.toDual U₀) ∧
        (∀ σ, a σ ∈ unResidualSub A' A A'' i j U₀) ∧
        ∀ (V : OpenNormalSubgroup G) (hV : V ≤ U₀),
          ∃ b : flexFibre A' U₀ V,
            ∀ σ, layerNormTransition (A := A') hV (b σ) = a σ := by
  -- König thread for the bare `Rep` `A'` (generic construction at `A := A'`).
  obtain ⟨a, hsum, hcoh⟩ := fibreThread' hlc' hx U₀
  -- Residual anchoring: each coordinate is a per-layer universal norm, landed in
  -- `A'(U₀)` by the flexibility field of a2-1.
  have hsub : ∀ σ, a σ ∈ unResidualSub A' A A'' i j U₀ := by
    intro σ
    have huniv : a σ ∈ layerUniversalNorms A' U₀ := by
      rw [mem_layerUniversalNorms]
      rintro ⟨V, hV⟩
      obtain ⟨b, hb⟩ := hcoh V hV
      exact ⟨b σ, hb σ⟩
    exact residualFlexibleFamily_layerUniversalNorms_le_sub hij U₀ huniv
  -- Assemble via the fvar-only packaging lemma (whnf-avoidance, per `fibreThread'_pack`).
  exact residualFibreThread_pack U₀ a hsum hsub hcoh

end ClassFieldTheory
