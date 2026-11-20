/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuotNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryCone

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer


/-!
# Part 9: the degree-`0` **UN-NORM-quotient** per-layer input model over `J`

Task `class-formations-6-2-2-2-2-2-1-3-1` (build the CORRECT degree-`0`
per-layer model feeding the middle-node exactness route
`tateLESQuotZeroLimitExact`, after the two refuted models — see
`class-formations-6-2-2-2-2-2-1-3` and its evidence files).

⚠ **CRITICAL MODEL DISTINCTION.**  The per-layer middle object here is

    `A^G / range (unLayerNorm A V)`   (= `A^G / N_{G/V}\UN_V(A)`)

with **numerator the FULL whole-group invariants `A^G = invariants A.ρ`** and
**denominator the image of the residual/UN norm map
`unLayerNorm A V : \UN_V(A) → A^G`** (`TateLESBoundaryZeroSnakeLayer.lean:80`).
It is NEITHER:

* the refuted `layerTateZero A V = A^G / N_{G/V}A^V` model (numerator `A^G` but
  denominator the SINGLE-LAYER norm `N_{G/V}A^V`, whose PER-LAYER middle
  exactness is FALSE — `class-formations-6-2-2-2-2-1-1-1`), NOR
* the refuted UN-residual `Θ⁰(G/V,\UN_V(A))` model (numerator only
  `\UN_V A ∩ A^G`, whose `J`-limit is `0` — `class-formations-6-2-2-2-2-2-1-3`).

The correct model keeps the full numerator `A^G` (so its limit is `A^G/N_G A`,
correct) AND uses the norm-of-universal-norms denominator (so per-layer middle
exactness genuinely follows from the finite-group Tate snake on the SES
`0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`, `unSurjColumn_shortExact`).

## What this delivers (this module)

* `unNormDenom A V : Submodule k (invariants A.ρ)` — the denominator
  `N_{G/V}\UN_V(A) = range (unLayerNorm A V)`, and its monotonicity
  `unNormDenom_mono` in `V` (norms of universal norms shrink as `V` shrinks).
* `unNormTateZero A V = A^G / N_{G/V}\UN_V(A)`, the identity-numerator transition
  `unNormTateTransition`, its functoriality, and the `J`-indexed **middle** and
  **right** diagrams `unNormQuotDiagram A`, `unNormQuotF₂`, `unNormQuotF₃`.
* the coefficient map `unNormTateCoeffMap` / natural transformation
  `unNormQuotCoeffNatTrans` induced by `coeffInvariantsMapG` on the full
  numerators, and the `J`-restricted right leg `unNormQuotβ : F₂ ⟶ F₃`.

## Deferred (see child tasks)

* the LEFT / residual leading term `F₁ = V ↦ A'^G / N_{G/V}A'(V)` (needs the
  left-column norm leg `N_{G/V} : A'(V) → A'^G`, only partially built in
  `TateLESBoundaryZeroSnakeLayer.lean`), the coefficient nat-trans
  `α : F₁ ⟶ F₂` induced by `i`, and the composite-zero `α ≫ β = 0`
  (`class-formations-6-2-2-2-2-2-1-3-1-1`);
* **per-layer middle exactness** `ShortComplex.mk (α.app V) (β.app V) _` exact at
  the middle, via the finite-group Tate snake on `unSurjColumn_shortExact`
  (`class-formations-6-2-2-2-2-2-1-3-1-2`).

## Reuse

`unLayerNorm`, `unLayerNorm_coe`, `unLayerNorm_hom_norm`
(`TateLESBoundaryZeroSnakeLayer.lean`), `unNormImageMap`, `unNormImageMap_coe`,
`unNormImageSurjProperty` (`UNSurjectivityColumn*`), `coeffInvariantsMapG`
(`TateProfiniteZeroIsoQuotNaturality.lean`), `layerUniversalNorms_transition_le`
(`LayerUniversalNorms.lean`), `layerNorm_comp_normTransition`
(`UniversalNormLimits.lean`).

-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-norm-quotient middle/right input over J)
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The UN-norm denominator `N_{G/V}\UN_V(A) = range (unLayerNorm A V)` -/

/-- **The UN-norm denominator** `N_{G/V}\UN_V(A) ⊆ A^G`, the image in the full
whole-group invariants `A^G = invariants A.ρ` of the residual/UN norm map
`unLayerNorm A V : \UN_V(A) → A^G`.  This is the correct degree-`0` denominator
(norm of universal norms), distinct from the single-layer `normImage A V`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/V}\UN_V(A) = range (unLayerNorm A V)`)
@[implicit_reducible]
noncomputable def unNormDenom (A : Rep k G) (V : OpenNormalSubgroup G) :
    Submodule k (invariants A.ρ) :=
  LinearMap.range (unLayerNorm A V)

omit [TotallyDisconnectedSpace G] in
/-- **Monotonicity of the UN-norm denominator** in `V`: for `V ≤ W`,
`N_{G/V}\UN_V(A) ⊆ N_{G/W}\UN_W(A)`.  Given `x ∈ \UN_V(A)`, its transition
`N_{W/V}(x) ∈ \UN_W(A)` (`layerUniversalNorms_transition_le`) has
`N_{G/W}(N_{W/V} x) = N_{G/V}(x)` (`layerNorm_comp_normTransition`), so the norm
`N_{G/V}(x)` is also a `N_{G/W}\UN_W(A)`-norm. -/
-- blueprint.tex cf:tate-les-lc(i) (denominator ranges monotone in `V`)
theorem unNormDenom_mono (A : Rep k G) {V W : OpenNormalSubgroup G} (h : V ≤ W) :
    unNormDenom A V ≤ unNormDenom A W := by
  intro _ hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  refine LinearMap.mem_range.mpr
    ⟨⟨layerNormTransition (A := A) h (x : Rep.quotientToInvariants A V.toSubgroup),
    layerUniversalNorms_transition_le h (Submodule.mem_map_of_mem x.property)⟩, ?_⟩
  apply Subtype.ext
  rw [unLayerNorm_coe, unLayerNorm_coe]
  exact layerNorm_comp_normTransition h (x : Rep.quotientToInvariants A V.toSubgroup)

/-! ## The UN-norm-quotient layer object `A^G / N_{G/V}\UN_V(A)` and its transition -/

/-- **The degree-`0` UN-norm-quotient layer** `A^G / N_{G/V}\UN_V(A)`.  Numerator
the FULL `A^G = invariants A.ρ`; denominator `unNormDenom A V`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A^G / N_{G/V}\UN_V(A)`)
noncomputable abbrev unNormTateZero (A : Rep k G) (V : OpenNormalSubgroup G) : Type u :=
  invariants A.ρ ⧸ unNormDenom A V

/-- **The degree-`0` UN-norm-quotient transition** `A^G/N_{G/V}\UN_V(A) →
A^G/N_{G/W}\UN_W(A)` for `V ≤ W`, the identity-numerator quotient map, well
defined by `unNormDenom_mono`. -/
-- blueprint.tex cf:tate-les-lc(i) (identity-numerator UN-norm-quotient transition)
noncomputable def unNormTateTransition (A : Rep k G) {V W : OpenNormalSubgroup G}
    (h : V ≤ W) : unNormTateZero A V →ₗ[k] unNormTateZero A W :=
  Submodule.mapQ _ _ LinearMap.id (by
    rw [Submodule.comap_id]
    exact unNormDenom_mono A h)

omit [TotallyDisconnectedSpace G] in
/-- `unNormTateTransition (le_refl V)` is the identity. -/
theorem unNormTateTransition_self (A : Rep k G) (V : OpenNormalSubgroup G) :
    unNormTateTransition (A := A) (le_refl V) = LinearMap.id := by
  refine Submodule.linearMap_qext _ ?_
  rw [unNormTateTransition, Submodule.mapQ_mkQ, LinearMap.comp_id, LinearMap.id_comp]

omit [TotallyDisconnectedSpace G] in
/-- Composition law for `unNormTateTransition`: `V ≤ U ≤ W` composes to `V ≤ W`. -/
theorem unNormTateTransition_comp (A : Rep k G) {V U W : OpenNormalSubgroup G}
    (h₁ : V ≤ U) (h₂ : U ≤ W) :
    (unNormTateTransition (A := A) h₂).comp (unNormTateTransition (A := A) h₁)
      = unNormTateTransition (A := A) (h₁.trans h₂) := by
  rw [unNormTateTransition, unNormTateTransition, unNormTateTransition, ← Submodule.mapQ_comp]
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.mapQ_mkQ, Submodule.mapQ_mkQ, LinearMap.id_comp]

/-- **The degree-`0` UN-norm-quotient inverse system** `V ↦ A^G / N_{G/V}\UN_V(A)`,
with identity-numerator transitions.  (Its limit is reconciled with
`tateZeroLimitSub A = A^G/N_G A` in child `-3-3`.) -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 UN-norm-quotient inverse system)
@[implicit_reducible]
noncomputable def unNormQuotDiagram (A : Rep k G) :
    OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj V := ModuleCat.of k (unNormTateZero A V)
  map {_V _W} f := ModuleCat.ofHom (unNormTateTransition (A := A) (leOfHom f))
  map_id V := by
    rw [unNormTateTransition_self]
    rfl
  map_comp {_V _U _W} f g := by
    rw [← ModuleCat.ofHom_comp, unNormTateTransition_comp]

/-! ## The coefficient natural transformation on the UN-norm quotients -/

section Coeff

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')

omit [TotallyDisconnectedSpace G] in
/-- **Coefficient well-definedness containment.**  `coeffInvariantsMapG j` carries
`N_{G/V}\UN_V(A)` into `N_{G/V}\UN_V(A'')`: for `x ∈ \UN_V(A)`,
`j.hom (N_{G/V} x) = N_{G/V}(N_V(j) x)` (`unLayerNorm_hom_norm`) with
`N_V(j) x ∈ \UN_V(A'')` (`unNormImageMap`). -/
-- blueprint.tex cf:tate-les-lc(i) (functoriality of the UN-norm denominator along `j`)
theorem coeffInvariantsMapG_unNormDenom_le (V : OpenNormalSubgroup G) :
    unNormDenom A V ≤ (unNormDenom A'' V).comap (coeffInvariantsMapG A A'' j) := by
  intro _ hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  rw [Submodule.mem_comap]
  refine LinearMap.mem_range.mpr ⟨unNormImageMap A A'' j V x, ?_⟩
  apply Subtype.ext
  rw [coeffInvariantsMapG_coe, unLayerNorm_coe, unLayerNorm_coe, unNormImageMap_coe]
  exact unLayerNorm_hom_norm A A'' j V (x : Rep.quotientToInvariants A V.toSubgroup)

/-- **The degree-`0` UN-norm-quotient coefficient map** `A^G/N_{G/V}\UN_V(A) →
A''^G/N_{G/V}\UN_V(A'')` induced by `coeffInvariantsMapG j` on the full numerators
(well defined by `coeffInvariantsMapG_unNormDenom_le`). -/
-- blueprint.tex cf:tate-les-lc(i) (UN-norm-quotient coefficient map along `j`)
@[implicit_reducible]
noncomputable def unNormTateCoeffMap (V : OpenNormalSubgroup G) :
    unNormTateZero A V →ₗ[k] unNormTateZero A'' V :=
  Submodule.mapQ _ _ (coeffInvariantsMapG A A'' j)
    (coeffInvariantsMapG_unNormDenom_le A A'' j V)

omit [TotallyDisconnectedSpace G] in
/-- Naturality square of `unNormTateCoeffMap` against `unNormTateTransition`: both
identity-numerator transitions commute with `coeffInvariantsMapG j`. -/
-- blueprint.tex cf:tate-les-lc(i) (coefficient naturality of the UN-norm-quotient maps)
theorem unNormTateCoeffMap_naturality {V W : OpenNormalSubgroup G} (h : V ≤ W) :
    (unNormTateCoeffMap A A'' j W).comp (unNormTateTransition (A := A) h)
      = (unNormTateTransition (A := A'') h).comp (unNormTateCoeffMap A A'' j V) := by
  rw [unNormTateCoeffMap, unNormTateCoeffMap, unNormTateTransition, unNormTateTransition,
    ← Submodule.mapQ_comp, ← Submodule.mapQ_comp]
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.mapQ_mkQ, Submodule.mapQ_mkQ, LinearMap.id_comp, LinearMap.comp_id]

/-- **The degree-`0` UN-norm-quotient coefficient natural transformation**
`unNormQuotDiagram A ⟶ unNormQuotDiagram A''` induced by `j`. -/
-- blueprint.tex cf:tate-les-lc(i) (UN-norm-quotient coefficient nat-trans along `j`)
@[implicit_reducible]
noncomputable def unNormQuotCoeffNatTrans :
    unNormQuotDiagram A ⟶ unNormQuotDiagram A'' where
  app V := ModuleCat.ofHom (unNormTateCoeffMap A A'' j V)
  naturality {V W} f := by
    simp only [unNormQuotDiagram, ← ModuleCat.ofHom_comp]
    rw [unNormTateCoeffMap_naturality]

end Coeff

/-! ## The `J`-indexed restricted system -/

section JSystem

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')

/-- The cofinal index category `J := (unNormImageSurjProperty A A'' j).FullSubcategory`
where the faithful `\UN`-map `N_V(j)` is surjective. -/
-- blueprint.tex cf:tate-les-lc-surj (cofinal UNNormImageSurjAt index)
abbrev unNormQuotJ (A A'' : Rep k G) (j : A ⟶ A'') : Type u :=
  (unNormImageSurjProperty A A'' j).FullSubcategory

/-- `F₂ = unNormQuotDiagram A` (middle) restricted to `J`. -/
@[implicit_reducible]
noncomputable def unNormQuotF₂ (A A'' : Rep k G) (j : A ⟶ A'') :
    unNormQuotJ A A'' j ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram A

/-- `F₃ = unNormQuotDiagram A''` (right) restricted to `J`. -/
@[implicit_reducible]
noncomputable def unNormQuotF₃ (A A'' : Rep k G) (j : A ⟶ A'') :
    unNormQuotJ A A'' j ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram A''

/-- `β : F₂ ⟶ F₃`, the `J`-restricted degree-`0` UN-norm-quotient coefficient
nat-trans for `j`. -/
-- blueprint.tex cf:tate-les-lc(i) (right leg `β = N(j)` of the degree-0 UN-norm-quot complex)
@[implicit_reducible]
noncomputable def unNormQuotβ (A A'' : Rep k G) (j : A ⟶ A'') :
    unNormQuotF₂ A A'' j ⟶ unNormQuotF₃ A A'' j :=
  Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (unNormQuotCoeffNatTrans A A'' j)

end JSystem

/-! ## The LEFT / residual leading term `F₁ = V ↦ A'^G / N_{G/V}A'(V)`

The residual term uses the **LEFT-column norm leg**
`unResidualNorm A' A A'' i j hij hexact hmono V : A'(V) → (A')^G` built in
`TateLESBoundaryZeroSnakeLayer.lean` (via the unique `i`-preimage `x' ∈ A'` of
`(x : A)`, using `hexact : im i = ker j` and `hmono` for uniqueness).  Its image
in the full invariants `(A')^G` is the denominator `N_{G/V}A'(V)`; monotonicity in
`V` (via the residual transition `unResidualTransition` and its norm-transitivity
`unResidualNorm_unResidualTransition`) makes the identity-numerator transition on
`A'^G / N_{G/V}A'(V)` well defined.  The coefficient nat-trans `α : F₁ ⟶ F₂` is
induced by `coeffInvariantsMapG A' A i` on the full numerator, with the left
commuting square `unResidualNorm_ihom_coe` giving the denominator inclusion; and
`α ≫ β = 0` follows from `i ≫ j = 0` and functoriality of `coeffInvariantsMapG`. -/

section Residual

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)

/-- **The residual denominator** `N_{G/V}A'(V) ⊆ (A')^G`, the image in the full
invariants `(A')^G = invariants A'.ρ` of the LEFT-column residual norm leg
`unResidualNorm A' A A'' i j hij hexact hmono V : A'(V) → (A')^G`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/V}A'(V) = range (unResidualNorm …)`, left column)
@[implicit_reducible]
noncomputable def unResidualDenom (V : OpenNormalSubgroup G) :
    Submodule k (invariants A'.ρ) :=
  LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono V)

omit [TotallyDisconnectedSpace G] in
/-- **Monotonicity of the residual denominator** in `V`: for `V ≤ W`,
`N_{G/V}A'(V) ⊆ N_{G/W}A'(W)`.  Given `x ∈ A'(V)`, its residual transition
`unResidualTransition h x ∈ A'(W)` has `N_{G/W}(unResidualTransition h x)
= N_{G/V}(x)` (`unResidualNorm_unResidualTransition`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual denominator ranges monotone in `V`)
theorem unResidualDenom_mono {V W : OpenNormalSubgroup G} (h : V ≤ W) :
    unResidualDenom A' A A'' i j hij hexact hmono V
      ≤ unResidualDenom A' A A'' i j hij hexact hmono W := by
  intro _ hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  exact LinearMap.mem_range.mpr ⟨unResidualTransition A A'' j h x,
    unResidualNorm_unResidualTransition A' A A'' i j hij hexact hmono h x⟩

/-- **The residual leading layer** `A'^G / N_{G/V}A'(V)`.  Numerator the FULL
`(A')^G = invariants A'.ρ`; denominator `unResidualDenom`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'^G / N_{G/V}A'(V)`, left/leading residual term)
noncomputable abbrev unResidualTateZero (V : OpenNormalSubgroup G) : Type u :=
  invariants A'.ρ ⧸ unResidualDenom A' A A'' i j hij hexact hmono V

/-- **The residual transition** `A'^G/N_{G/V}A'(V) → A'^G/N_{G/W}A'(W)` for
`V ≤ W`, the identity-numerator quotient map, well defined by
`unResidualDenom_mono`. -/
-- blueprint.tex cf:tate-les-lc(i) (identity-numerator residual transition)
noncomputable def unResidualTateTransition {V W : OpenNormalSubgroup G} (h : V ≤ W) :
    unResidualTateZero A' A A'' i j hij hexact hmono V
      →ₗ[k] unResidualTateZero A' A A'' i j hij hexact hmono W :=
  Submodule.mapQ _ _ LinearMap.id (by
    rw [Submodule.comap_id]
    exact unResidualDenom_mono A' A A'' i j hij hexact hmono h)

omit [TotallyDisconnectedSpace G] in
/-- `unResidualTateTransition (le_refl V)` is the identity. -/
theorem unResidualTateTransition_self (V : OpenNormalSubgroup G) :
    unResidualTateTransition A' A A'' i j hij hexact hmono (le_refl V) = LinearMap.id := by
  refine Submodule.linearMap_qext _ ?_
  rw [unResidualTateTransition, Submodule.mapQ_mkQ, LinearMap.comp_id, LinearMap.id_comp]

omit [TotallyDisconnectedSpace G] in
/-- Composition law for `unResidualTateTransition`: `V ≤ U ≤ W`. -/
theorem unResidualTateTransition_comp {V U W : OpenNormalSubgroup G}
    (h₁ : V ≤ U) (h₂ : U ≤ W) :
    (unResidualTateTransition A' A A'' i j hij hexact hmono h₂).comp
        (unResidualTateTransition A' A A'' i j hij hexact hmono h₁)
      = unResidualTateTransition A' A A'' i j hij hexact hmono (h₁.trans h₂) := by
  rw [unResidualTateTransition, unResidualTateTransition, unResidualTateTransition,
    ← Submodule.mapQ_comp]
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.mapQ_mkQ, Submodule.mapQ_mkQ, LinearMap.id_comp]

/-- **The residual leading inverse system** `V ↦ A'^G / N_{G/V}A'(V)`, with
identity-numerator transitions. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 residual leading inverse system)
@[implicit_reducible]
noncomputable def unResidualQuotDiagram :
    OpenNormalSubgroup G ⥤ ModuleCat.{u} k where
  obj V := ModuleCat.of k (unResidualTateZero A' A A'' i j hij hexact hmono V)
  map {_V _W} f := ModuleCat.ofHom
    (unResidualTateTransition A' A A'' i j hij hexact hmono (leOfHom f))
  map_id V := by
    rw [unResidualTateTransition_self]
    rfl
  map_comp {_V _U _W} f g := by
    rw [← ModuleCat.ofHom_comp, unResidualTateTransition_comp]

/-! ### The coefficient nat-trans `α : F₁ ⟶ F₂` induced by `i` -/

omit [TotallyDisconnectedSpace G] in
/-- **Coefficient well-definedness containment.**  `coeffInvariantsMapG i` carries
`N_{G/V}A'(V)` into `N_{G/V}\UN_V(A)`: for `x ∈ A'(V)`,
`coeffInvariantsMapG i (N_{G/V} x) = N_{G/V}(x : \UN_V(A))` (`unResidualNorm_ihom_coe`,
the left commuting square), which is a `range (unLayerNorm A V)`-element. -/
-- blueprint.tex cf:tate-les-lc(i) (left square: residual norm along `i` lands in `unLayerNorm`)
theorem coeffInvariantsMapG_unResidualDenom_le (V : OpenNormalSubgroup G) :
    unResidualDenom A' A A'' i j hij hexact hmono V
      ≤ (unNormDenom A V).comap (coeffInvariantsMapG A' A i) := by
  intro _ hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  rw [Submodule.mem_comap]
  refine LinearMap.mem_range.mpr ⟨(x : layerUniversalNorms A V), ?_⟩
  apply Subtype.ext
  rw [coeffInvariantsMapG_coe, unResidualNorm_ihom_coe]

/-- **The residual coefficient map** `A'^G/N_{G/V}A'(V) → A^G/N_{G/V}\UN_V(A)`
induced by `coeffInvariantsMapG i` on the full numerators (well defined by
`coeffInvariantsMapG_unResidualDenom_le`). -/
-- blueprint.tex cf:tate-les-lc(i) (residual coefficient map along `i`)
@[implicit_reducible]
noncomputable def unResidualCoeffMap (V : OpenNormalSubgroup G) :
    unResidualTateZero A' A A'' i j hij hexact hmono V →ₗ[k] unNormTateZero A V :=
  Submodule.mapQ _ _ (coeffInvariantsMapG A' A i)
    (coeffInvariantsMapG_unResidualDenom_le A' A A'' i j hij hexact hmono V)

omit [TotallyDisconnectedSpace G] in
/-- Naturality square of `unResidualCoeffMap` against the identity-numerator
transitions: both commute with `coeffInvariantsMapG i`. -/
-- blueprint.tex cf:tate-les-lc(i) (coefficient naturality of the residual map)
theorem unResidualCoeffMap_naturality {V W : OpenNormalSubgroup G} (h : V ≤ W) :
    (unResidualCoeffMap A' A A'' i j hij hexact hmono W).comp
        (unResidualTateTransition A' A A'' i j hij hexact hmono h)
      = (unNormTateTransition (A := A) h).comp
        (unResidualCoeffMap A' A A'' i j hij hexact hmono V) := by
  rw [unResidualCoeffMap, unResidualCoeffMap, unResidualTateTransition,
    unNormTateTransition, ← Submodule.mapQ_comp, ← Submodule.mapQ_comp]
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.mapQ_mkQ, Submodule.mapQ_mkQ, LinearMap.id_comp, LinearMap.comp_id]

/-- **The residual coefficient natural transformation** `α : F₁ ⟶ F₂`
(`unResidualQuotDiagram ⟶ unNormQuotDiagram A`) induced by `i`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual coefficient nat-trans `α` along `i`)
@[implicit_reducible]
noncomputable def unResidualQuotCoeffNatTrans :
    unResidualQuotDiagram A' A A'' i j hij hexact hmono ⟶ unNormQuotDiagram A where
  app V := ModuleCat.ofHom (unResidualCoeffMap A' A A'' i j hij hexact hmono V)
  naturality {V W} f := by
    simp only [unResidualQuotDiagram, unNormQuotDiagram, ← ModuleCat.ofHom_comp]
    rw [unResidualCoeffMap_naturality]

omit [TotallyDisconnectedSpace G] in
/-- **Composite-zero** `unNormTateCoeffMap j ∘ unResidualCoeffMap i = 0`, from
`i ≫ j = 0` and functoriality of `coeffInvariantsMapG`. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 residual `α ≫ β = 0`)
theorem unNormTateCoeffMap_comp_unResidualCoeffMap_zero (V : OpenNormalSubgroup G) :
    (unNormTateCoeffMap A A'' j V).comp
        (unResidualCoeffMap A' A A'' i j hij hexact hmono V) = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, unResidualCoeffMap,
    unNormTateCoeffMap, Submodule.mapQ_apply, LinearMap.zero_comp, LinearMap.zero_apply]
  have hz : coeffInvariantsMapG A A'' j (coeffInvariantsMapG A' A i x) = 0 := by
    apply Subtype.ext
    rw [coeffInvariantsMapG_coe, coeffInvariantsMapG_coe]
    have hcomp : j.hom (i.hom (x : A')) = (i ≫ j).hom (x : A') := by
      rw [Rep.hom_comp]; rfl
    rw [hcomp, hij]
    rfl
  rw [hz]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Composite-zero of the coefficient nat-transs** `α ≫ β = 0` at the diagram
level (`unResidualQuotCoeffNatTrans ≫ unNormQuotCoeffNatTrans j = 0`). -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 residual `α ≫ β = 0`, diagram level)
theorem unResidualQuotCoeffNatTrans_comp_zero :
    unResidualQuotCoeffNatTrans A' A A'' i j hij hexact hmono
        ≫ unNormQuotCoeffNatTrans A A'' j = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  rw [NatTrans.comp_app, Limits.zero_app]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun q => ?_
  have hc := congrArg
    (fun m : unResidualTateZero A' A A'' i j hij hexact hmono V →ₗ[k]
        unNormTateZero A'' V => m q)
    (unNormTateCoeffMap_comp_unResidualCoeffMap_zero A' A A'' i j hij hexact hmono V)
  exact hc

/-! ### The `J`-restricted residual term `F₁`, `α`, and `α ≫ β = 0` -/

/-- `F₁ = unResidualQuotDiagram` (left / leading residual term) restricted to `J`. -/
@[implicit_reducible]
noncomputable def unNormQuotF₁ :
    unNormQuotJ A A'' j ⥤ ModuleCat.{u} k :=
  (unNormImageSurjProperty A A'' j).ι
    ⋙ unResidualQuotDiagram A' A A'' i j hij hexact hmono

/-- `α : F₁ ⟶ F₂`, the `J`-restricted residual coefficient nat-trans for `i`. -/
-- blueprint.tex cf:tate-les-lc(i) (left leg `α` of the degree-0 UN-norm-quot complex)
@[implicit_reducible]
noncomputable def unNormQuotα :
    unNormQuotF₁ A' A A'' i j hij hexact hmono ⟶ unNormQuotF₂ A A'' j :=
  Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (unResidualQuotCoeffNatTrans A' A A'' i j hij hexact hmono)

omit [TotallyDisconnectedSpace G] in
/-- **Composite-zero over `J`**: `α ≫ β = 0`. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 residual `α ≫ β = 0` over J)
theorem unNormQuotα_comp_β_zero :
    unNormQuotα A' A A'' i j hij hexact hmono ≫ unNormQuotβ A A'' j = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  rw [NatTrans.comp_app, Limits.zero_app]
  exact NatTrans.congr_app
    (unResidualQuotCoeffNatTrans_comp_zero A' A A'' i j hij hexact hmono) V.obj

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem unNormQuotα_app (V : unNormQuotJ A A'' j) :
    (unNormQuotα A' A A'' i j hij hexact hmono).app V
      = ModuleCat.ofHom (unResidualCoeffMap A' A A'' i j hij hexact hmono V.obj) := rfl

/-! ### Per-layer middle exactness (the crux): `ShortComplex.mk (α V) (β V)` exact -/

omit [TotallyDisconnectedSpace G] in
/-- **Norm–coefficient compatibility.**  `coeffInvariantsMapG j` carries the
UN-norm `N_{G/V}\UN_V(A)`-element `unLayerNorm A V x` to the corresponding
`N_{G/V}\UN_V(A'')`-element `unLayerNorm A'' V (N_V(j) x)`: this is
`unLayerNorm_hom_norm` on underlying values.  It is the norm-square of the
terminal deg-0 snake on `0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`. -/
-- blueprint.tex cf:tate-les-lc(i) (`j ∘ N_{G/V} = N_{G/V} ∘ N_V(j)` on \UN)
theorem coeffInvariantsMapG_unLayerNorm (V : OpenNormalSubgroup G)
    (x : layerUniversalNorms A V) :
    coeffInvariantsMapG A A'' j (unLayerNorm A V x)
      = unLayerNorm A'' V (unNormImageMap A A'' j V x) := by
  apply Subtype.ext
  rw [coeffInvariantsMapG_coe, unLayerNorm_coe, unLayerNorm_coe, unNormImageMap_coe]
  exact (unLayerNorm_hom_norm A A'' j V (x : Rep.quotientToInvariants A V.toSubgroup)).symm

include hexact hmono in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Whole-group invariants middle exactness.**  If `z ∈ A^G` maps to `0` in
`A''^G` under `coeffInvariantsMapG j`, then `z = coeffInvariantsMapG i w` for some
`w ∈ (A')^G`.  Diagram chase: `j.hom (z : A) = 0`, so exactness `im i = ker j`
(`hexact`) gives `w₀ ∈ A'` with `i.hom w₀ = (z : A)`; `w₀` is `G`-invariant since
`i.hom` is `G`-equivariant injective (`hmono`) and `(z : A)` is `G`-invariant. -/
-- blueprint.tex cf:tate-les-lc(i) (left exactness of `·^G` at the middle `A^G`)
theorem coeffInvariantsMapG_middle_surjective (z : invariants A.ρ)
    (hz : coeffInvariantsMapG A A'' j z = 0) :
    ∃ w : invariants A'.ρ, coeffInvariantsMapG A' A i w = z := by
  have hj : j.hom (z : A) = 0 := by
    have h := congrArg (Subtype.val) hz
    rw [coeffInvariantsMapG_coe] at h
    simpa using h
  have hmem : (z : A) ∈ Set.range i.hom.toLinearMap := (hexact _).mp hj
  obtain ⟨w₀, hw₀⟩ := hmem
  have hw₀' : i.hom w₀ = (z : A) := hw₀
  have hwinv : w₀ ∈ invariants A'.ρ := by
    rw [mem_invariants]
    intro g
    apply hmono
    change i.hom (A'.ρ g w₀) = i.hom w₀
    rw [Rep.hom_comm_apply i, hw₀']
    exact (mem_invariants A.ρ (z : A)).mp z.property g
  refine ⟨⟨w₀, hwinv⟩, ?_⟩
  apply Subtype.ext
  rw [coeffInvariantsMapG_coe]
  exact hw₀

/-- **The degree-`0` UN-norm-quotient per-layer short complex**
`A'^G/N_{G/V}A'(V) → A^G/N_{G/V}\UN_V(A) → A''^G/N_{G/V}\UN_V(A'')`
(`ShortComplex.mk (α.app V) (β.app V) _`) at `V : J`. -/
-- blueprint.tex cf:tate-les-lc(i) (per-layer degree-0 UN-norm-quotient short complex)
@[implicit_reducible]
noncomputable def unNormQuotShortComplex (V : unNormQuotJ A A'' j) :
    ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk ((unNormQuotα A' A A'' i j hij hexact hmono).app V)
    ((unNormQuotβ A A'' j).app V)
    (by rw [← NatTrans.comp_app, unNormQuotα_comp_β_zero, Limits.zero_app])

omit [TotallyDisconnectedSpace G] in
/-- **Per-layer middle exactness (the crux).**  For every `V : J`, the degree-`0`
UN-norm-quotient short complex `unNormQuotShortComplex … V` is exact at the middle
`A^G/N_{G/V}\UN_V(A)`.  ROUTE (the finite-group Tate LES terminal segment on the
SES `0 → A'(V) → \UN_V(A) → \UN_V(A'') → 0`, `unSurjColumn_shortExact`): given
`[a] ∈ ker β̄`, i.e. `j(a) = N_{G/V}(y'')` with `y'' ∈ \UN_V(A'')`, surjectivity of
`N_V(j)` at `V ∈ J` (`V.property`) lifts `y'' = N_V(j) y`; then
`j(N_{G/V} y) = N_{G/V}(N_V(j) y) = j(a)` (`coeffInvariantsMapG_unLayerNorm`), so
`z := a - N_{G/V} y ∈ A^G` has `j(z) = 0`, and whole-group middle exactness
(`coeffInvariantsMapG_middle_surjective`) gives `w ∈ (A')^G` with `i(w) = z`; hence
`ᾱ[w] = [z] = [a]`.  Middle exactness holds here (unlike the refuted single-layer
`layerTateZero`) precisely because the SES is genuinely short exact. -/
-- blueprint.tex cf:tate-les-lc(i) (per-layer middle exactness, terminal snake segment)
theorem unNormQuotShortComplex_exact (V : unNormQuotJ A A'' j) :
    (unNormQuotShortComplex A' A A'' i j hij hexact hmono V).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x₂ hx₂
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (unNormDenom A V.obj) x₂
  have hβ : coeffInvariantsMapG A A'' j a ∈ unNormDenom A'' V.obj := by
    have h : unNormTateCoeffMap A A'' j V.obj (Submodule.Quotient.mk a) = 0 := hx₂
    simp only [unNormTateCoeffMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact h
  obtain ⟨y'', hy''⟩ := LinearMap.mem_range.mp hβ
  have hV := V.property
  rw [unNormImageSurjProperty, UNNormImageSurjAt] at hV
  obtain ⟨y, hy⟩ := hV y''
  have hjz : coeffInvariantsMapG A A'' j (a - unLayerNorm A V.obj y) = 0 := by
    rw [map_sub, coeffInvariantsMapG_unLayerNorm, hy, hy'', sub_self]
  obtain ⟨w, hw⟩ :=
    coeffInvariantsMapG_middle_surjective A' A A'' i j hexact hmono _ hjz
  refine ⟨Submodule.Quotient.mk w, ?_⟩
  change unResidualCoeffMap A' A A'' i j hij hexact hmono V.obj (Submodule.Quotient.mk w)
      = Submodule.Quotient.mk a
  simp only [unResidualCoeffMap, Submodule.mapQ_apply, hw]
  apply (Submodule.Quotient.eq _).2
  have hsub : (a - unLayerNorm A V.obj y) - a = -(unLayerNorm A V.obj y) := by abel
  rw [hsub]
  exact (unNormDenom A V.obj).neg_mem (LinearMap.mem_range_self (unLayerNorm A V.obj) y)

end Residual

end ClassFieldTheory
