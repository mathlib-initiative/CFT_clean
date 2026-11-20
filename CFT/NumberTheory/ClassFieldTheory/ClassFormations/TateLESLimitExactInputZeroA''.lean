/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESCompositeZero


/-!
# Part 9: the terminal-snake A''-node per-layer exact-segment input (degree `-1`)

Task `class-formations-6-2-3-2-1-1`.  This module supplies the **per-object
(finite-layer) exact-segment input** for the terminal (`n = -1`) branch of the
A''-node of `cf:tate-les-lc`(i): the terminal-degree, snake-target analogue of
`unTateQuotExact` (`TateLESLimitExactInputDelta.lean`, degrees `n ≤ -2`).

Over the cofinal `UNNormImageSurjAt` subcategory
`J := (unNormImageSurjProperty A A'' j).FullSubcategory` it provides the input the
compact cofiltered-limit engine `shortComplex_limit_exact_of_compact` consumes for
the terminal A''-node (assembled by the sibling task
`class-formations-6-2-3-2-1-2`):

* `unTateA''ZeroF₁` / `unTateA''ZeroF₂` — the left / middle degree-`(-1)`
  flexibility diagrams over the cofinal `J`.  `F₂` is the **domain of**
  `unSnakeδFactoredNatTrans`, i.e. the plain `FlexibleFamily` `univNormFamily A''`
  degree-`(-1)` flexibility diagram (NOT the `UNFlexibleFamily unUnivNormFamily A''`
  — the two share `residualRep`/`transition` definitionally, so the coefficient leg
  and its naturality transport across without a bridge morphism).
* `unTateA''Zeroα` — the coefficient `j`-leg `α : F₁ ⟶ F₂`, layerwise
  `Θ⁻¹(unNormImageRepHom A A'' j V.obj) = Θ⁻¹((unSurjColumn A A'' j V.obj).g)`, with
  naturality `unNormImageRepHom_comm_transition`.
* `unTateA''Zero_comp_zero` — `α ≫ unSnakeδFactoredNatTrans = 0`, layerwise the
  composite-zero `gmap_comp_unSnakeδFactored` (`TateLESCompositeZero.lean`).
* `unTateA''ZeroExact` — per-object exactness of
  `Θ⁻¹(\UN_V(A)) →ᵅ Θ⁻¹(\UN_V(A'')) →ᵟ̄ unSnakeTarget`.  Unlike the `n ≤ -2` node
  (which uses the *ordinary* Tate LES exactness `tate_exact₃`), the terminal exactness
  is the **snake-lemma exactness** `ShortComplex.SnakeInput.L₁'_exact` of
  `normSnakeInputUN` (exactness of `L₁' = mk L₀.g δ`), transported through the
  objectwise kernel presentations `unSnakeL₀X₂Iso`/`unSnakeL₀X₃Iso`/`unSnakeL₃X₁Iso`
  (giving the honest-kernel exactness at `unSnakeSource A'' V`), then descended
  across the augmentation-quotient epi `unSnakeQ` (via `unSnakeQ_comp_gmap`,
  `unSnakeδFactored_q_comp`).

-- blueprint.tex cf:tate-les-lc (i) (terminal-snake A''-node finite-layer exact input)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The left / middle degree-`(-1)` diagrams over the cofinal subcategory -/

/-- `F₁` — the left `\UN_V(A)` layers `Θ⁻¹(G/V, \UN_V(A))`, restricted to the
cofinal `UNNormImageSurjAt` subcategory. -/
-- blueprint.tex cf:tate-les-lc (i) (F₁: left `\UN` layers, degree -1)
-- `@[implicit_reducible]`: a transparent wrapper — the functor composite
-- `ι ⋙ flexibilityDiagram (-1)`, which consumers (`unSnakeδFactoredNatTrans`) state unfolded.
@[implicit_reducible]
noncomputable def unTateA''ZeroF₁ (A A'' : Rep k G) (j : A ⟶ A'') :
    (unNormImageSurjProperty A A'' j).FullSubcategory ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙
    (univNormFamily A).flexibilityDiagram (-1) (le_refl (-1))

/-- `F₂` — the middle `\UN_V(A'')` layers `Θ⁻¹(G/V, \UN_V(A''))`, restricted to the
cofinal subcategory.  **Definitionally the domain of `unSnakeδFactoredNatTrans`**
(`= (unNormImageSurjProperty A A'' j).ι ⋙ (univNormFamily A'').flexibilityDiagram
(-1) (le_refl (-1))`), so `unTateA''Zeroα ≫ unSnakeδFactoredNatTrans` type-checks. -/
-- blueprint.tex cf:tate-les-lc (i) (F₂: middle `\UN` layers, degree -1, snake source)
-- `@[implicit_reducible]`: a transparent wrapper — the functor composite
-- `ι ⋙ flexibilityDiagram (-1)`, which consumers (`unSnakeδFactoredNatTrans`) state unfolded.
@[implicit_reducible]
noncomputable def unTateA''ZeroF₂ (A A'' : Rep k G) (j : A ⟶ A'') :
    (unNormImageSurjProperty A A'' j).FullSubcategory ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙
    (univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1))

/-! ## The coefficient `j`-leg `α : F₁ ⟶ F₂` -/

/-- `α : F₁ ⟶ F₂` — the source-side coefficient `j`-leg on the residual layers,
layerwise `Θ⁻¹(unNormImageRepHom A A'' j V.obj)` (`= Θ⁻¹((unSurjColumn A A'' j
V.obj).g)`).  Its naturality with respect to the modified-deflation transitions is
`unNormImageRepHom_comm_transition` — stated for the `UNFlexibleFamily`
`unUnivNormFamily` transitions, which are *definitionally* the `univNormFamily`
transitions used by `F₁`/`F₂` (both `= restrictedDeflationTransition` at the
`layerUniversalNorms` submodules), so it applies directly. -/
-- blueprint.tex cf:tate-les-lc (i) (α = j on layers, degree -1)
noncomputable def unTateA''Zeroα (A A'' : Rep k G) (j : A ⟶ A'') :
    unTateA''ZeroF₁ A A'' j ⟶ unTateA''ZeroF₂ A A'' j where
  app V := (tateCohomologyFunctor (-1)).map (unNormImageRepHom A A'' j V.obj)
  naturality {X Y} f :=
    unNormImageRepHom_comm_transition A A'' j
      (leOfHom ((unNormImageSurjProperty A A'' j).ι.map f)) (-1) (by norm_num)

omit [TotallyDisconnectedSpace G] in
/-- The leg of `α` at `V` is the layer coefficient map (`rfl`). -/
theorem unTateA''Zeroα_app (A A'' : Rep k G) (j : A ⟶ A'')
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unTateA''Zeroα A A'' j).app V
      = (tateCohomologyFunctor (-1)).map (unNormImageRepHom A A'' j V.obj) :=
  rfl

/-! ## Composite-zero `α ≫ unSnakeδFactoredNatTrans = 0` -/

omit [TotallyDisconnectedSpace G] in
/-- **The composite `α ≫ β` is zero** (`β = unSnakeδFactoredNatTrans`).  Layerwise
this is `gmap_comp_unSnakeδFactored`: `Θ⁻¹((unSurjColumn A A'' j V.obj).g) ≫
δ̄_V = 0` (`.g = unNormImageRepHom` definitionally). -/
-- blueprint.tex cf:tate-les-lc (i) (α ≫ β = 0, terminal snake)
theorem unTateA''Zero_comp_zero (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    unTateA''Zeroα A A'' j
        ≫ unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  rw [NatTrans.comp_app, Limits.zero_app, unTateA''Zeroα_app]
  exact gmap_comp_unSnakeδFactored i j hij hexact hmono V.obj V.property

/-! ## The honest-kernel snake short complex is exact -/

-- The snake-lemma exactness `L₁'_exact` of `normSnakeInputUN` (exactness of `L₁' = mk L₀.g δ`)
-- transported across the three objectwise presentation isos to the honest-kernel short complex.
omit [TotallyDisconnectedSpace G] in
/-- **The honest-kernel terminal-snake short complex is exact.**  The short complex
`unSnakeSource A U →ᵍ unSnakeSource A'' U →ᵟ unSnakeTarget` (`g = unSnakeSourceGMap`,
`δ = unSnakeδ_U`) is exact.  It is the snake-input short complex
`L₁' = mk L₀.g δ` (exact by `ShortComplex.SnakeInput.L₁'_exact`) conjugated by the
objectwise kernel/cokernel presentation isos `unSnakeL₀X₂Iso`, `unSnakeL₀X₃Iso`,
`unSnakeL₃X₁Iso` — the same conjugation that defines `unSnakeSourceGMap`
(`= unSnakeL₀X₂Iso.inv ≫ L₀.g ≫ unSnakeL₀X₃Iso.hom`) and `unSnakeδ_U`. -/
-- blueprint.tex cf:tate-les-lc (i) (honest-kernel snake exactness at `X(A'',U)`)
theorem unSnakeHonest_exact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    (ShortComplex.mk (unSnakeSourceGMap A' A A'' i j hij hexact hmono U hsurj)
      (unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj)
      (unSnakeSourceGMap_comp_unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj)).Exact := by
  -- `L₁'` is Mathlib's `ShortComplex.mk S.L₀.g S.δ S.L₀_g_δ` (`@[simps]`, not reducible):
  -- restate its exactness on the explicit `mk`, so the presentation isos below are typed
  -- against `L₀.X₂`/`L₀.X₃`/`L₃.X₁` themselves.
  have hL₁' : (ShortComplex.mk _ _
      (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₀_g_δ).Exact :=
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁'_exact
  refine ShortComplex.exact_of_iso ?_ hL₁'
  -- `unSnakeSourceGMap`/`unSnakeδ_U` are the conjugates of `L₀.g`/`δ` by exactly these isos.
  refine ShortComplex.isoMk
    (unSnakeL₀X₂Iso A' A A'' i j hij hexact hmono U hsurj)
    (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurj)
    (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurj) ?_ ?_
  · dsimp only
    rw [unSnakeSourceGMap, unSnakeSourceFromL₀, Iso.hom_inv_id_assoc]
  · dsimp only
    rw [unSnakeδ_U, unSnakeδRaw, Iso.hom_inv_id_assoc]

/-! ## Epi-descent of exactness across the augmentation quotient -/

-- The abstract module-theoretic epi-descent used for the terminal exactness: given an
-- exact segment `X₂ →ᵍ X₃ →ᵟ T` and surjections `qA`, `q` onto `Y₂`, `Y₃` intertwining
-- `g`/`g'` and `δ`/`δ'`, the descended segment `Y₂ →ᵍ' Y₃ →ᵟ' T` is exact.
private theorem unTateA''Zero_exact_descent {X₂ X₃ T Y₂ Y₃ : ModuleCat.{u} k}
    (g : X₂ ⟶ X₃) (δ : X₃ ⟶ T) (g' : Y₂ ⟶ Y₃) (δ' : Y₃ ⟶ T)
    (qA : X₂ ⟶ Y₂) (q : X₃ ⟶ Y₃)
    (hq : Function.Surjective q)
    (hnat : g ≫ q = qA ≫ g')
    (hδ : q ≫ δ' = δ)
    (hgδ : g ≫ δ = 0)
    (htop : (ShortComplex.mk g δ hgδ).Exact)
    (hbot : g' ≫ δ' = 0) :
    (ShortComplex.mk g' δ' hbot).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at htop ⊢
  intro y3 hy3
  obtain ⟨x3, rfl⟩ := hq y3
  have hδx : δ x3 = 0 := by
    rw [← hδ, ModuleCat.comp_apply]
    exact hy3
  obtain ⟨x2, hx2⟩ := htop x3 hδx
  refine ⟨qA x2, ?_⟩
  have hcompat : (g ≫ q) x2 = (qA ≫ g') x2 := by rw [hnat]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hx2] at hcompat
  exact hcompat.symm

/-! ## Per-object terminal exactness -/

omit [TotallyDisconnectedSpace G] in
/-- **Per-layer terminal exactness.**  For a layer `U` with `\UN`-surjectivity
(`UNNormImageSurjAt`), the short complex
`Θ⁻¹(\UN_U(A)) →ᵅ Θ⁻¹(\UN_U(A'')) →ᵟ̄ unSnakeTarget` is exact, where `α` is the
coefficient `j`-leg `Θ⁻¹((unSurjColumn A A'' j U).g)` and `δ̄ = unSnakeδFactored_U`.

The honest-kernel exactness `unSnakeHonest_exact` (`X(A,U) →ᵍ X(A'',U) →ᵟ
unSnakeTarget`) descends across the augmentation-quotient epis `unSnakeQ A U`,
`unSnakeQ A'' U`, which intertwine `unSnakeSourceGMap` with the coefficient leg
(`unSnakeQ_comp_gmap`) and `unSnakeδ_U` with `unSnakeδFactored_U`
(`unSnakeδFactored_q_comp`). -/
-- blueprint.tex cf:tate-les-lc (i) (per-layer terminal exactness, snake target)
theorem unTateA''Zero_leg_exact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    (ShortComplex.mk
      ((tateCohomologyFunctor (-1)).map (unNormImageRepHom A A'' j U))
      (unSnakeδFactored_U A' A A'' i j hij hexact hmono U hsurj)
      (gmap_comp_unSnakeδFactored i j hij hexact hmono U hsurj)).Exact :=
  unTateA''Zero_exact_descent
    (unSnakeSourceGMap A' A A'' i j hij hexact hmono U hsurj)
    (unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj)
    ((tateCohomologyFunctor (-1)).map (unNormImageRepHom A A'' j U))
    (unSnakeδFactored_U A' A A'' i j hij hexact hmono U hsurj)
    (unSnakeQ A U) (unSnakeQ A'' U)
    ((ModuleCat.epi_iff_surjective _).1 (unSnakeQ_epi A'' U))
    (unSnakeQ_comp_gmap A' A A'' i j hij hexact hmono U hsurj).symm
    (unSnakeδFactored_q_comp A' A A'' i j hij hexact hmono U hsurj)
    (unSnakeSourceGMap_comp_unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj)
    (unSnakeHonest_exact A' A A'' i j hij hexact hmono U hsurj)
    (gmap_comp_unSnakeδFactored i j hij hexact hmono U hsurj)

omit [TotallyDisconnectedSpace G] in
/-- **Per-object terminal exactness.**  For every object `V` of the cofinal
`UNNormImageSurjAt` subcategory, the short complex
`(unTateA''Zeroα).app V →` `(unSnakeδFactoredNatTrans).app V` is exact.  This is the
per-object exact-segment input consumed by the compact cofiltered-limit engine in
the sibling task `class-formations-6-2-3-2-1-2`. -/
-- blueprint.tex cf:tate-les-lc (i) (per-object terminal exactness, snake target)
theorem unTateA''ZeroExact (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (ShortComplex.mk ((unTateA''Zeroα A A'' j).app V)
      ((unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono).app V)
      (by
        have h := unTateA''Zero_comp_zero A' A A'' i j hij hexact hmono
        have hV := NatTrans.congr_app h V
        simpa using hV)).Exact :=
  unTateA''Zero_leg_exact A' A A'' i j hij hexact hmono V.obj V.property

end ClassFieldTheory
