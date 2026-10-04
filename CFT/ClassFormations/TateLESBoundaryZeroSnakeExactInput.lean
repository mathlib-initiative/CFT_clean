/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateProfiniteZeroSnakeTargetProjection
import CFT.ClassFormations.TateLESCompositeZero

/-!
# Part 9: the terminal degree-`0` snake-model engine ALGEBRAIC inputs — the
A-side snake-target codomain diagram `F₃`

Task `class-formations-6-2-4-3-2-3-3-1` (deliverable (a) of ROUTE 3): the
codomain inverse system `F₃` over `OpenNormalSubgroup G` for the degree-`0`
coefficient natural transformation `β` on the identity/quotient-transition snake
model.  Its objects are the honest A-side layer cokernels
`A^G / N_{G/U} A(U) = cokernel (ofHom (unLayerNorm A U))` — the codomain of the
shared `i`-induced snake-target cokernel-row map
`snakeTargetInducedMap` (`TateProfiniteZeroSnakeTargetProjection.lean`), i.e. of
each component of the future `β`.

## What this delivers

* `unSnakeTargetATransition A h : A^G/N_{G/V}A(V) ⟶ A^G/N_{G/U}A(U)` — the
  `cokernel.map` norm transition of the A-side layer norm `unLayerNorm A`,
  induced by the `\UN`-layer norm transition `N_{U/V}` (`unLayerTransition A h`)
  and the identity on the level-independent full invariants `A^G`.  This is the
  A-side mirror of `unSnakeTargetTransition` (which lives on the residual left leg
  `unResidualNorm`); here the vertical leg is `unLayerNorm A` (whose cokernel is
  the codomain of `snakeTargetInducedMap`).
* `unSnakeTargetATransition_self` / `unSnakeTargetATransition_comp` — the
  identity/composition functoriality laws (mirrors
  `unSnakeTargetTransition_self` / `_comp`).
* `unSnakeTargetADiagram A : OpenNormalSubgroup G ⥤ ModuleCat.{u} k` — the
  cofiltered inverse system `U ↦ A^G/N_{G/U}A(U)` with transitions
  `unSnakeTargetATransition`.  Restricted (whiskered) to the cofinal index
  `J := (unNormImageSurjProperty A A'' j).FullSubcategory` this is the codomain
  diagram `F₃` of the ROUTE-3 coefficient natural transformation `β`.

Functoriality holds for the same reason as the A'-side target diagram: the target
leg of each `cokernel.map` is the identity on the level-independent invariants
`A^G`, so `cokernel.map_id` / `cokernel.π_desc` close the laws.

The remaining ROUTE-3 deliverables of `-3-3-1` — the coefficient nat-trans `β`
(via `snakeTargetInducedMap`) with its transition-naturality, the per-object
exactness `unSnakeZeroResExact`, and the A-side limit reconcile — build on this
diagram.  See the task `notes:` for the split.

-- blueprint.tex cf:tate-les-lc(i) (A-side snake-target codomain inverse system `F₃` at Θ⁰)
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The A-side honest layer-cokernel carrier `A^G/N_{G/U}A(U) =
cokernel (ofHom (unLayerNorm A U))`, wrapped as a `def` (mirroring the A'-side
`unSnakeTarget`) so that the inverse-system functoriality fields match the
transition types *syntactically* and never re-`whnf` the `HasCokernel` instance
over the `layerUniversalNorms`/`invariants` carrier (the measured multi-million
`isDefEq`/`whnf` offender documented in ELABORATION.md and the `-3-2-3-1` notes).
It is definitionally the codomain of `snakeTargetInducedMap`. -/
-- blueprint.tex cf:tate-les-lc(i) (A-side snake-target carrier `A^G/N_{G/U}A(U)`)
@[implicit_reducible]
noncomputable def unSnakeTargetA (A : Rep k G) (U : OpenNormalSubgroup G) :
    ModuleCat.{u} k :=
  cokernel (ModuleCat.ofHom (unLayerNorm A U))

/-- **A-side snake-target level-transition** `A^G/N_{G/V}A(V) ⟶ A^G/N_{G/U}A(U)`,
the `cokernel.map` of the A-side layer norm leg `unLayerNorm A` induced by the
`\UN`-layer norm transition `N_{U/V}` (`unLayerTransition A h`) and the identity on
the level-independent full invariants `A^G`.  Well-defined because
`N_{G/U} ∘ N_{U/V} = N_{G/V}` on the layer (`unLayerNorm_unLayerTransition`).

This is the codomain-side (A) mirror of `unSnakeTargetTransition` (whose vertical
leg is the residual `unResidualNorm`); the cokernel here is exactly the codomain
`cokernel (ofHom (unLayerNorm A U))` of `snakeTargetInducedMap`. -/
-- blueprint.tex cf:tate-les-lc(i) (level transition of the A-side snake target `A^G/N_{G/·}A(·)`)
@[implicit_reducible]
noncomputable def unSnakeTargetATransition (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    unSnakeTargetA A V ⟶ unSnakeTargetA A U :=
  cokernel.map (ModuleCat.ofHom (unLayerNorm A V)) (ModuleCat.ofHom (unLayerNorm A U))
    (ModuleCat.ofHom (unLayerTransition A h)) (𝟙 _)
    (by
      rw [Category.comp_id, ← ModuleCat.ofHom_comp]
      refine congrArg ModuleCat.ofHom (LinearMap.ext fun x => ?_)
      exact (unLayerNorm_unLayerTransition A h x).symm)

omit [TotallyDisconnectedSpace G] in
/-- **A-side target level-transition is identity at `le_refl`.** After unfolding
the `cokernel.map` transition, the vertical (`\UN`-layer) leg is the identity
(`unLayerTransition_self`) and `cokernel.map_id` closes it. -/
-- blueprint.tex cf:tate-les-lc(i) (A-side target system `map_id`)
theorem unSnakeTargetATransition_self (A : Rep k G) (U : OpenNormalSubgroup G) :
    unSnakeTargetATransition A (le_refl U)
      = 𝟙 (unSnakeTargetA A U) := by
  have hid : ModuleCat.ofHom (unLayerTransition A (le_refl U)) = 𝟙 _ := by
    rw [unLayerTransition_self]; rfl
  simp only [unSnakeTargetA, unSnakeTargetATransition, hid, cokernel.map_id]

omit [TotallyDisconnectedSpace G] in
/-- **A-side target level-transition composes.** For `V ≤ U ≤ W`, the transition
`A^G/N_{G/V}A(V) ⟶ A^G/N_{G/W}A(W)` factors through the `U`-stage.  Cancelling the
epi `cokernel.π` and reducing along `cokernel.π_desc`, both routes agree because
the target leg is `𝟙` on `A^G` at every stage (the vertical `\UN`-layer legs
compose by `unLayerTransition_comp`, packaged inside `cokernel.map`). -/
-- blueprint.tex cf:tate-les-lc(i) (A-side target system `map_comp`)
theorem unSnakeTargetATransition_comp (A : Rep k G) {V U W : OpenNormalSubgroup G}
    (hVU : V ≤ U) (hUW : U ≤ W) :
    unSnakeTargetATransition A (hVU.trans hUW)
      = unSnakeTargetATransition A hVU ≫ unSnakeTargetATransition A hUW := by
  have hp : ModuleCat.ofHom (unLayerTransition A hVU)
        ≫ ModuleCat.ofHom (unLayerTransition A hUW)
      = ModuleCat.ofHom (unLayerTransition A (hVU.trans hUW)) := by
    rw [← ModuleCat.ofHom_comp, unLayerTransition_comp]
  simp only [unSnakeTargetA, unSnakeTargetATransition]
  refine (cancel_epi (cokernel.π (ModuleCat.ofHom (unLayerNorm A V)))).1 ?_
  simp only [cokernel.map]
  simp [cokernel.π_desc, cokernel.π_desc_assoc]

/-- **The A-side snake-target codomain inverse system `F₃`** `U ↦ A^G/N_{G/U}A(U)`
with transitions `unSnakeTargetATransition`.  Objects are the honest layer
cokernels `cokernel (ofHom (unLayerNorm A U))` — the codomain of
`snakeTargetInducedMap` — so this is the codomain diagram of the ROUTE-3
coefficient nat-trans `β` (whiskered to the cofinal index `J`).  Functoriality
holds because the target leg of each `cokernel.map` is the identity on the
level-independent invariants `A^G`. -/
-- blueprint.tex cf:tate-les-lc(i) (A-side snake-target inverse system `A^G/N_{G/·}A(·)`)
noncomputable def unSnakeTargetADiagram (A : Rep k G) :
    OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj U := unSnakeTargetA A U
  map {_V _U} φ := unSnakeTargetATransition A (leOfHom φ)
  map_id U := unSnakeTargetATransition_self A U
  map_comp φ ψ := unSnakeTargetATransition_comp A (leOfHom φ) (leOfHom ψ)

/-! ## Deliverable (1)/(b): the degree-`0` snake-target coefficient nat-trans `β` -/

omit [TotallyDisconnectedSpace G] in
/-- **Element form of the A-side snake-target transition on layer classes.**  The
`cokernel.map` transition `unSnakeTargetATransition A h` sends the layer class
`[x]_V = cokernel.π (ofHom (unLayerNorm A V)) x` of an invariant `x ∈ A^G` to the
layer class `[x]_U` in `A^G/N_{G/U}A(U)`, because its target leg is the identity
on the level-independent invariants `A^G` (`cokernel.π_desc`).  A-side mirror of
`unSnakeTargetTransition_cokernelπ`. -/
-- blueprint.tex cf:tate-les-lc(i) (A-side constant family is coherent)
theorem unSnakeTargetATransition_cokernelπ (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (x : invariants A.ρ) :
    (unSnakeTargetATransition A h).hom
        ((cokernel.π (ModuleCat.ofHom (unLayerNorm A V))).hom x)
      = (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom x := by
  have hc : cokernel.π (ModuleCat.ofHom (unLayerNorm A V))
        ≫ unSnakeTargetATransition A h
      = cokernel.π (ModuleCat.ofHom (unLayerNorm A U)) := by
    simp only [unSnakeTargetA, unSnakeTargetATransition, cokernel.map, Category.id_comp]
    exact cokernel.π_desc _ _ _
  have hcomp := congrArg (fun m => m.hom x) hc
  -- BUMP (A.1): `rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp` no longer finds
  -- `Hom.hom (?f ≫ ?g)` at `implicit` transparency; the two sides are `default`-defeq.
  exact hcomp

/-- **The A-side-ascribed `i`-induced snake-target cokernel-row map.**  It is
`snakeTargetInducedMap`, reascribed with codomain the wrapper `unSnakeTargetA A U`
(the F₃ object) rather than the raw `cokernel (ofHom (unLayerNorm A U))`.  This
ascription is definitional (`unSnakeTargetA` is a `def` unfolding to that cokernel)
but essential: it makes each `β`-component's codomain match the target-diagram
object *syntactically*, so composites `β.app V ≫ (F₃).map φ` split under
`ModuleCat.hom_comp` without forcing the `unSnakeTargetA ≟ cokernel (…)` defeq. -/
-- blueprint.tex cf:tate-les-lc(i) (i-induced cokernel-row map, F₃-ascribed β component)
noncomputable def snakeTargetInducedMapA (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    unSnakeTarget A' A A'' i j hij hexact hmono U ⟶ unSnakeTargetA A U :=
  snakeTargetInducedMap A' A A'' i j hij hexact hmono U hsurj

omit [TotallyDisconnectedSpace G] in
/-- Layer-class characterisation of `snakeTargetInducedMapA` (same content as
`snakeTargetInducedMap_layerQuotMap_mk`, transported across the definitional
reascription): it sends the honest layer class `q'_U [c'] = unSnakeTargetLayerQuotMap
[c']` to the `U`-layer class `[i.hom c']_U = cokernel.π (ofHom (unLayerNorm A U))
(coeffInvariantsMapG i c')`. -/
-- blueprint.tex cf:tate-les-lc(i) (F₃-ascribed i-induced cokernel-row map, layer-class form)
theorem snakeTargetInducedMapA_layerQuotMap_mk
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) (hsurj : UNNormImageSurjAt A A'' j U)
    (c' : invariants A'.ρ) :
    (snakeTargetInducedMapA A' A A'' i j hij hexact hmono U hsurj).hom
        ((unSnakeTargetLayerQuotMap A' A A'' i j hij hexact hmono hA' U).hom
          (Submodule.Quotient.mk c'))
      = (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom
          (coeffInvariantsMapG A' A i c') :=
  snakeTargetInducedMap_layerQuotMap_mk A' A A'' i j hij hexact hmono hA' U hsurj c'

omit [TotallyDisconnectedSpace G] in
-- 400000 heartbeats: the elementwise diagram chase composes the residual/layer
-- `cokernel.map` transitions with `snakeTargetInducedMap` over the heavy `invariants`
-- carriers; the layer-class `rw` chain stays type-correct but the two `cokernel.π`
-- surjectivity + layer-quotient reductions exceed the 200000 default at `whnf`.  No
-- transport-API case applies (this is a bespoke snake-target cokernel reconcile, not a
-- shift/seam transport); mirrors the 400000 override on the sibling
-- `tateδZeroSnakeTargetIso_hom_comp_tateProfiniteMap_comp_projA_U`.
/-- **Transition-naturality of the F₃-ascribed `i`-induced snake-target cokernel-row
map.**  For `V ≤ U` (both in the `\UN`-surjectivity index), `snakeTargetInducedMapA`
commutes with the residual (`unResidualNorm`) level transition on the source
`(A')^G/N_{G/·}A'(·)` and the A-side layer (`unLayerNorm A`) level transition on the
target `A^G/N_{G/·}A(·)`:

    `unSnakeTargetTransition A' … h ≫ snakeTargetInducedMapA … U
       = snakeTargetInducedMapA … V ≫ unSnakeTargetATransition A h`.

Elementwise diagram chase on layer classes: both routes send `[c']_V ↦ [i.hom c']_U`.
An arbitrary source element is presented as a residual-cokernel layer class via the
source epi `cokernel.π (ofHom (unResidualNorm A' … V))`; the two transitions are
computed on layer classes via `unSnakeTargetTransition_cokernelπ` /
`unSnakeTargetATransition_cokernelπ`, and the `i`-induced map via its layer-class
characterisation `snakeTargetInducedMapA_layerQuotMap_mk` (never through
`cokernel.desc` on the carriers — see the ELABORATION warnings in the task notes).
The F₃-ascribed codomain of `snakeTargetInducedMapA` is what lets both composites
split under `ModuleCat.hom_comp`. -/
-- blueprint.tex cf:tate-les-lc(i) (naturality of the i-induced cokernel-row map `β`)
theorem snakeTargetInducedMapA_naturality (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hsurjV : UNNormImageSurjAt A A'' j V) (hsurjU : UNNormImageSurjAt A A'' j U) :
    unSnakeTargetTransition A' A A'' i j hij hexact hmono h
        ≫ snakeTargetInducedMapA A' A A'' i j hij hexact hmono U hsurjU
      = snakeTargetInducedMapA A' A A'' i j hij hexact hmono V hsurjV
        ≫ unSnakeTargetATransition A h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (cokernel.π (ModuleCat.ofHom
    (unResidualNorm A' A A'' i j hij hexact hmono V)))).1 inferInstance z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- LHS: transport `[c']_V` along the residual transition to `[c']_U`, then apply the
  -- `i`-induced map on the `U`-layer class.
  have hLHS_trans := unSnakeTargetTransition_cokernelπ A' A A'' i j hij hexact hmono h c
  have hqc_U : (cokernel.π (ModuleCat.ofHom
        (unResidualNorm A' A A'' i j hij hexact hmono U))).hom c
      = (unSnakeTargetLayerQuotMap A' A A'' i j hij hexact hmono hA' U).hom
          (Submodule.Quotient.mk c) :=
    (unSnakeTargetLayerQuotMap_mk A' A A'' i j hij hexact hmono hA' U c).symm
  have hSTU := snakeTargetInducedMapA_layerQuotMap_mk A' A A'' i j hij hexact hmono hA' U hsurjU c
  -- RHS: apply the `i`-induced map on the `V`-layer class, then transport along the
  -- A-side layer transition to the `U`-layer.
  have hqc_V : (cokernel.π (ModuleCat.ofHom
        (unResidualNorm A' A A'' i j hij hexact hmono V))).hom c
      = (unSnakeTargetLayerQuotMap A' A A'' i j hij hexact hmono hA' V).hom
          (Submodule.Quotient.mk c) :=
    (unSnakeTargetLayerQuotMap_mk A' A A'' i j hij hexact hmono hA' V c).symm
  have hSTV := snakeTargetInducedMapA_layerQuotMap_mk A' A A'' i j hij hexact hmono hA' V hsurjV c
  have hA_trans := unSnakeTargetATransition_cokernelπ A h (coeffInvariantsMapG A' A i c)
  rw [hLHS_trans, hqc_U, hSTU, hqc_V, hSTV, hA_trans]

/-- **Deliverable (1)/(b): the `J`-level degree-`0` snake-target coefficient natural
transformation `β`.**  On the cofinal `\UN`-surjectivity index
`J := (unNormImageSurjProperty A A'' j).ι`, its component at `V` is the honest
`i`-induced snake-target cokernel-row map (F₃-ascribed)
`snakeTargetInducedMapA … V.obj V.2 : (A')^G/N_{G/V}A'(V) ⟶ A^G/N_{G/V}A(V)`, from the
A'-side snake-target diagram `unSnakeTargetDiagram A'` to the A-side codomain
diagram `F₃ = unSnakeTargetADiagram A` (whiskered by `ι`).  Naturality is
`snakeTargetInducedMapA_naturality`.  This is the coefficient nat-trans `β` the
compact cofiltered-limit engine consumes alongside the δ-leg
`unSnakeδFactoredNatTrans` (α); it carries NO continuity obligation. -/
-- blueprint.tex cf:tate-les-lc(i) (J-level degree-0 snake-target coefficient nat-trans β)
noncomputable def unSnakeZeroCoeffNatTrans (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A') :
    (unNormImageSurjProperty A A'' j).ι ⋙
        unSnakeTargetDiagram A' A A'' i j hij hexact hmono ⟶
      (unNormImageSurjProperty A A'' j).ι ⋙ unSnakeTargetADiagram A where
  app V := snakeTargetInducedMapA A' A A'' i j hij hexact hmono V.obj V.2
  naturality X Y f := by
    have h : X.obj ≤ Y.obj := leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)
    exact snakeTargetInducedMapA_naturality A' A A'' i j hij hexact hmono hA' h X.2 Y.2

/-! ## Deliverable (3)/(c): per-object exactness of the terminal deg-`0` snake SC -/

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Deliverable (3)/(c): per-object exactness of the terminal degree-`0` snake short
complex.**  For each cofinal layer `V : J`, the short complex `mk δ̄_V β_V` — the
factored terminal snake connecting map `unSnakeδFactored_U` (α, `unSnakeδFactoredNatTrans`)
followed by the `i`-induced snake-target cokernel-row map (β, `unSnakeZeroCoeffNatTrans`)
— is exact at the snake target `(A')^G/N_{G/V}A'(V)`.  This is the ALGEBRAIC engine input
the compact cofiltered-limit engine consumes alongside the snake δ-leg.

Transported from the finite snake-lemma exactness `S.L₂'_exact`
(`ShortComplex.SnakeInput.L₂'_exact`) of the honest layer snake input
`S := normSnakeInputUN … V`, whose `L₂' = mk S.δ S.L₃.f` is exact at `S.L₃.X₁`.  The
transport is via `ShortComplex.exact_iff_of_epi_of_isIso_of_mono` along the short-complex
morphism `φ : S.L₂' ⟶ (mk δ̄_V β_V)` whose components are:

* `τ₁ := unSnakeL₀X₃Iso.hom ≫ unSnakeQ` — an epi (iso ∘ the source quotient epi `q_V`),
  realising the δ-kills-Y factoring `q_V ≫ δ̄_V = δ_V` (`unSnakeδFactored_q_comp`), so
  `S.δ` and the factored `δ̄_V` have the same image;
* `τ₂ := unSnakeL₃X₁Iso.hom` — the iso `S.L₃.X₁ ≅ (A')^G/N_{G/V}A'(V)`;
* `τ₃ := snakeTargetπ₂Iso.hom` — the iso `S.L₃.X₂ ≅ A^G/N_{G/V}A(V)` (hence mono).

Square 1 holds by the definition of `unSnakeδ_U` (via `unSnakeδFactored_q_comp` and the
`unSnakeL₀X₃Iso` `hom ≫ inv` cancellation, mirroring `unSnakeδ_U_comp_L₃_f`); square 2
by the definition of `snakeTargetInducedMap` (the `unSnakeL₃X₁Iso` cancellation). -/
-- blueprint.tex cf:tate-les-lc(i) (per-object exactness of the terminal deg-0 snake SC, raw form)
theorem unSnakeZeroResExactRaw (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (hU : UNNormImageSurjAt A A'' j U) :
    (ShortComplex.mk
        (unSnakeδFactored_U A' A A'' i j hij hexact hmono U hU)
        (snakeTargetInducedMap A' A A'' i j hij hexact hmono U hU)
        (unSnakeδFactored_U_comp_snakeTargetInducedMap i j hij hexact hmono
          U hU)).Exact := by
  -- The short-complex morphism `φ : S.L₂' ⟶ (target SC)`, with S = normSnakeInputUN.
  let φ : (normSnakeInputUN A' A A'' i j hij hexact hmono U hU).L₂' ⟶
      ShortComplex.mk
        (unSnakeδFactored_U A' A A'' i j hij hexact hmono U hU)
        (snakeTargetInducedMap A' A A'' i j hij hexact hmono U hU)
        (unSnakeδFactored_U_comp_snakeTargetInducedMap i j hij hexact hmono U hU) :=
    { τ₁ := (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hU).hom
              ≫ unSnakeQ A'' U
      τ₂ := (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hU).hom
      τ₃ := (snakeTargetπ₂Iso A' A A'' i j hij hexact hmono U hU).hom
      comm₁₂ := by
        change ((unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hU).hom
                ≫ unSnakeQ A'' U)
              ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono U hU
            = (normSnakeInputUN A' A A'' i j hij hexact hmono U hU).δ
              ≫ (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hU).hom
        have hraw : (normSnakeInputUN A' A A'' i j hij hexact hmono U hU).δ
            = unSnakeδRaw A' A A'' i j hij hexact hmono U hU := rfl
        rw [Category.assoc,
          unSnakeδFactored_q_comp A' A A'' i j hij hexact hmono U hU, hraw]
        simp only [unSnakeδ_U, Iso.hom_inv_id_assoc]
      comm₂₃ := by
        change (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hU).hom
              ≫ snakeTargetInducedMap A' A A'' i j hij hexact hmono U hU
            = (normSnakeInputUN A' A A'' i j hij hexact hmono U hU).L₃.f
              ≫ (snakeTargetπ₂Iso A' A A'' i j hij hexact hmono U hU).hom
        simp only [snakeTargetInducedMap, Iso.hom_inv_id_assoc] }
  have : Epi φ.τ₁ := by dsimp only [φ]; infer_instance
  have : IsIso φ.τ₂ := by dsimp only [φ]; infer_instance
  have : Mono φ.τ₃ := by dsimp only [φ]; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hU).L₂'_exact

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex cf:tate-les-lc(i) (per-object exactness of the terminal deg-0 snake SC)
/-- **Deliverable (3)/(c): per-object exactness of the terminal degree-`0` snake short
complex.**  For each cofinal layer `V : J`, the short complex `mk δ̄_V β_V` — the
factored terminal snake connecting map `unSnakeδFactored_U` (α, `unSnakeδFactoredNatTrans`)
followed by the `i`-induced snake-target cokernel-row map (β, `unSnakeZeroCoeffNatTrans`)
— is exact at the snake target `(A')^G/N_{G/V}A'(V)`.  This is the ALGEBRAIC engine input
the compact cofiltered-limit engine consumes alongside the snake δ-leg.  It is the
`unSnakeZeroCoeffNatTrans`/`unSnakeTargetADiagram` (F₃-ascribed) restatement of
`unSnakeZeroResExactRaw`, which the two forms share by definitional unfolding of the
nat-trans components and the `unSnakeTargetA` codomain alias. -/
theorem unSnakeZeroResExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (ShortComplex.mk
        ((unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono).app V)
        ((unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hA').app V)
        (unSnakeδFactored_U_comp_snakeTargetInducedMap i j hij hexact hmono
          V.obj V.2)).Exact :=
  unSnakeZeroResExactRaw A' A A'' i j hij hexact hmono V.obj V.2

end CFT.ClassFormations
