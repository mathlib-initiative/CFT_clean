/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn


/-!
# Part 9: the level-`U` norm vertical `N_{G/U} : \UN_U(·) → (·)^G` and the terminal deg-0 snake

This module builds the *genuine* terminal snake vertical of the level-compact
Tate long exact sequence (proof of `\label{cf:tate-les-lc}`(i), terminal segment,
blueprint.tex ~7440–7470).  It is the vertical morphism of short complexes

    top (\UN-column, over `G/U`)     A'(U)  →  \UN_U(A)  →  \UN_U(A'')
        │ N_{G/U}                       │           │            │
        ▼                               ▼           ▼            ▼
    bottom (FULL G-invariants row)    (A')^G  →    A^G   →    (A'')^G

whose top row is `unSurjColumn A A'' j U` (the SES
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` of `G/U`-representations,
`UNSurjectivityColumn.lean`) pushed to `ModuleCat k` along
`forget₂ (Rep k (G ⧸ U)) (ModuleCat k)`, whose bottom row is the image of the
`G`-SES `0 → A' → A → A'' → 0` under `Rep.invariantsFunctor k G` (i.e. the
**full** `G`-invariants row `(A')^G → A^G → (A'')^G`, NOT the residual
`A'(U)^{G/U}` object of the false flexibility-limit route), and whose vertical
legs are the level-`U` norm maps `N_{G/U}`.

Because the top row is right exact + epi (`unSurjColumn_shortExact`) and the
bottom row is left exact + mono (left-exactness of `invariantsFunctor` on the
`G`-SES), this datum is a `CategoryTheory.ShortComplex.SnakeInput` over
`ModuleCat k`; its connecting map is the terminal deg-0 boundary of the Tate LES.
It mirrors `ContinuousCohomology.normSnakeInput` (`NormSnake.lean`) in shape,
but with the **full-invariants** bottom row of the `G`-SES.

## Main definitions

* `ClassFieldTheory.unLayerNorm M U : layerUniversalNorms M U →ₗ[k] invariants M.ρ`
  — the per-rep level-`U` norm `N_{G/U} : \UN_U(M) → M^G` sending
  `x ↦ N_{G/U}(x) = layerNorm M U x`, landing in the **full** `G`-invariants
  `invariants M.ρ = M^G`.  Its value is a finite-group norm image, hence
  `G`-invariant (`normImage_mem_invariants`).
  -- blueprint.tex cf:tate-les-lc(i) (`N_{G/U} : \UN_U(M) → M^G`)

## Deferred (see child tasks)

* the LEFT-column leg `N_{G/U} : A'(U) → (A')^G` (through the unique preimage
  `x = i.hom x'`, `x' ∈ (A')^U`, using the SES data), the morphism of short
  complexes `normVertUN` (with the two commuting squares) and the
  `ShortComplex.SnakeInput` `normSnakeInputUN`.  The middle/right verticals
  (`unLayerNorm A U`, `unLayerNorm A'' U`) and the underlying-value naturality
  identities (`unLayerNorm_hom_norm`) that the two squares reduce to are proved
  here.

## Reuse

We reuse `unLayerRep`, `unResidualRep`, `unSurjColumn`, `unSurjColumn_shortExact`
(`UNSurjectivityColumn.lean`), `layerNorm`, `invariants`, `normImage`,
`normImage_mem_invariants` (`UniversalNorms.lean`/`FlexibleFamilyResidual.lean`),
and `hom_norm_apply`, `fixedRepMap_val` (`UniversalNormColumns.lean`).
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The per-rep level-`U` norm `N_{G/U} : \UN_U(M) → M^G` -/

/-- **The level-`U` norm into the full invariants** `N_{G/U} : \UN_U(M) → M^G`.
For `x ∈ \UN_U(M) = layerUniversalNorms M U ⊆ M^U`, its finite-group norm
`N_{G/U}(x) = layerNorm M U x` is a norm image over `G/U`, hence pointwise
`G`-invariant: it lies in `M^G = invariants M.ρ` (`normImage_mem_invariants`).
This is the middle/right vertical leg of the terminal deg-0 snake. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/U} : \UN_U(M) → M^G`, terminal snake vertical)
noncomputable def unLayerNorm (M : Rep k G) (U : OpenNormalSubgroup G) :
    layerUniversalNorms M U →ₗ[k] invariants M.ρ :=
  LinearMap.codRestrict (invariants M.ρ)
    ((invariants (M.ρ.comp U.toSubgroup.subtype)).subtype.comp
      ((layerNorm M U).comp (layerUniversalNorms M U).subtype))
    (fun _ => normImage_mem_invariants M U
      (Submodule.mem_map_of_mem (LinearMap.mem_range_self (layerNorm M U) _)))

@[simp]
theorem unLayerNorm_coe (M : Rep k G) (U : OpenNormalSubgroup G)
    (x : layerUniversalNorms M U) :
    ((unLayerNorm M U x : invariants M.ρ) : M)
      = ((layerNorm M U (x : Rep.quotientToInvariants M U.toSubgroup) :
          Rep.quotientToInvariants M U.toSubgroup) : M) :=
  rfl

/-! ## Underlying-value naturality of `N_{G/U}` (the content of the two squares)

The two commuting squares of the vertical morphism reduce, on underlying `M`- and
`M''`-values, to the naturality of the finite-group norm with respect to the
coefficient map `f.hom` (`hom_norm_apply` applied to `fixedRepMap`).  We record
here the right-square identity (`f = j`); the left-square identity (`f = i`) is
identical in shape and is used by the deferred left leg. -/

/-- **Underlying naturality of `N_{G/U}` w.r.t. a coefficient morphism.**
For `f : M ⟶ N` a morphism of `G`-modules and `y ∈ M^U`, the finite-group norm
commutes with `f`: `f.hom (N_{G/U} y) = N_{G/U} (fixedRepMap f y)`, i.e. the
underlying `N`-value of `layerNorm N U (fixedRepMap f y)` equals `f.hom` of the
underlying `M`-value of `layerNorm M U y`.  This is `hom_norm_apply` for the
`G/U`-representations `M^U, N^U` and the coefficient map `fixedRepMap f`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/U}` natural in the coefficient module, ~7440)
theorem unLayerNorm_hom_norm (M N : Rep k G) (f : M ⟶ N) (U : OpenNormalSubgroup G)
    (y : Rep.quotientToInvariants M U.toSubgroup) :
    ((layerNorm N U ((fixedRepMap M N f U.toSubgroup).hom y :
        Rep.quotientToInvariants N U.toSubgroup) : Rep.quotientToInvariants N U.toSubgroup) : N)
      = f.hom ((layerNorm M U y : Rep.quotientToInvariants M U.toSubgroup) : M) := by
  -- `layerNorm _ U = Representation.norm (Rep.quotientToInvariants _ U).ρ`; use `hom_norm_apply`.
  have h := hom_norm_apply (fixedRepMap M N f U.toSubgroup) y
  -- take underlying `N`-values on both sides
  have hval := congrArg (fun z : Rep.quotientToInvariants N U.toSubgroup => (z : N)) h
  rw [fixedRepMap_val] at hval
  exact hval.symm

/-! ## The LEFT-column leg `N_{G/U} : A'(U) → (A')^G` via the unique preimage

For `x ∈ A'(U) = unResidualA' A A'' j U ⊆ \UN_U(A) ⊆ A^U` we have `j.hom (x : A) = 0`
(`unNormImageMap x = 0`), so by exactness `im i.hom = ker j.hom`
(`hexact`) the underlying value `(x : A)` has a **unique** preimage `x' ∈ A'` under
the injection `i.hom` (uniqueness by `hmono`).  This `x'` is `U`-fixed
(`i.hom` intertwines the `G`-actions and `(x : A)` is `U`-fixed), and
`N_{G/U}(x') = layerNorm A' U x'` lands in the full invariants `(A')^G`.  The
whole assignment `x ↦ N_{G/U}(x')` is `k`-linear because `x ↦ x'` is the composite
of the `k`-linear embedding `A'(U) ↪ A` (codomain-restricted to `range i.hom`)
with the inverse of the injective `k`-linear equivalence `A' ≃ₗ range i.hom`
(`LinearEquiv.ofInjective`); no choice-based non-linear selection is used. -/

/-- The underlying `A`-embedding of `A'(U) = unResidualA' A A'' j U`, sending
`x` to its underlying value `(x : A)`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ \UN_U(A) ⊆ A^U ⊆ A`)
noncomputable def unResidualToA (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : ↥(unResidualA' A A'' j U) →ₗ[k] A :=
  (invariants (A.ρ.comp U.toSubgroup.subtype)).subtype.comp
    ((layerUniversalNorms A U).subtype.comp (unResidualA' A A'' j U).subtype)

@[simp]
theorem unResidualToA_apply (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) (x : ↥(unResidualA' A A'' j U)) :
    unResidualToA A A'' j U x
      = (((x : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) : A) := rfl

/-- For `x ∈ A'(U)` the underlying value `(x : A)` lies in `range i.hom`: since
`x ∈ ker(N_U(j))` we have `j.hom (x : A) = 0`, and exactness gives
`ker j.hom = im i.hom`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ ker(N_U j)`, `im i = ker j`)
theorem unResidualToA_mem_range (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (x : ↥(unResidualA' A A'' j U)) :
    unResidualToA A A'' j U x ∈ LinearMap.range i.hom.toLinearMap := by
  have h0 : unNormImageMap A A'' j U (x : layerUniversalNorms A U) = 0 :=
    mem_unResidualA'.mp x.2
  have hj : j.hom (unResidualToA A A'' j U x) = 0 := by
    have hcoe : ((unNormImageMap A A'' j U (x : layerUniversalNorms A U) :
        layerUniversalNorms A'' U) : Rep.quotientToInvariants A'' U.toSubgroup)
        = (0 : Rep.quotientToInvariants A'' U.toSubgroup) := by rw [h0]; rfl
    rw [unNormImageMap_coe] at hcoe
    have hval := congrArg (fun z : Rep.quotientToInvariants A'' U.toSubgroup => (z : A'')) hcoe
    rw [fixedRepMap_val] at hval
    rw [unResidualToA_apply]
    simpa using hval
  have hmem : unResidualToA A A'' j U x ∈ Set.range i.hom.toLinearMap :=
    (hexact _).mp hj
  obtain ⟨y, hy⟩ := hmem
  exact LinearMap.mem_range.2 ⟨y, hy⟩

/-- The `k`-linear **preimage map** `x ↦ x'` of `A'(U)` into `A'`: the composite
of the embedding `A'(U) ↪ A` (restricted to `range i.hom`) with the inverse of
the `k`-linear equivalence `A' ≃ₗ range i.hom` (`LinearEquiv.ofInjective hmono`).
It satisfies `i.hom (x') = (x : A)` (`unResidualPreimage_spec`). -/
-- blueprint.tex cf:tate-les-lc(i) (the unique preimage `x = i x'`, `x' ∈ A'`)
noncomputable def unResidualPreimage (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    ↥(unResidualA' A A'' j U) →ₗ[k] A' :=
  (LinearEquiv.ofInjective i.hom.toLinearMap hmono).symm.toLinearMap.comp
    (LinearMap.codRestrict (LinearMap.range i.hom.toLinearMap)
      (unResidualToA A A'' j U)
      (unResidualToA_mem_range A' A A'' i j hexact U))

/-- Defining property of the preimage: `i.hom (x') = (x : A)`. -/
-- blueprint.tex cf:tate-les-lc(i) (`i x' = x`)
theorem unResidualPreimage_spec (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (x : ↥(unResidualA' A A'' j U)) :
    i.hom (unResidualPreimage A' A A'' i j hexact hmono U x)
      = unResidualToA A A'' j U x := by
  change i.hom.toLinearMap (unResidualPreimage A' A A'' i j hexact hmono U x) = _
  rw [unResidualPreimage, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.ofInjective_symm_apply, LinearMap.codRestrict_apply]

/-- The preimage `x'` is `U`-fixed: `x' ∈ (A')^U = invariants (A'.ρ|_U)`.
Indeed `i.hom (A'.ρ u x') = A.ρ u (i.hom x') = A.ρ u (x : A) = (x : A) = i.hom x'`
for `u ∈ U` (`(x : A)` is `U`-fixed, being in `A^U`), so `hmono` gives
`A'.ρ u x' = x'`. -/
-- blueprint.tex cf:tate-les-lc(i) (`\UN_U(A') ⊆ A'(U) ⊆ (A')^U`)
theorem unResidualPreimage_mem_invariants (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (x : ↥(unResidualA' A A'' j U)) :
    unResidualPreimage A' A A'' i j hexact hmono U x
      ∈ invariants (A'.ρ.comp U.toSubgroup.subtype) := by
  rw [Representation.mem_invariants]
  intro u
  -- `(x : A)` lies in `A^U = invariants (A.ρ|_U)`
  have hz := ((x : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup).2
  -- reduce the goal on `A'` to an identity on `A` via the injection `i.hom`
  refine hmono ?_
  have key : i.hom ((A'.ρ.comp U.toSubgroup.subtype) u
        (unResidualPreimage A' A A'' i j hexact hmono U x))
      = i.hom (unResidualPreimage A' A A'' i j hexact hmono U x) := by
    simp only [MonoidHom.comp_apply]
    rw [Rep.hom_comm_apply i, unResidualPreimage_spec, unResidualToA_apply]
    exact ((mem_invariants _ _).mp hz) u
  exact key

/-- The preimage as an element of `(A')^U = Rep.quotientToInvariants A' U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`x' ∈ (A')^U`)
@[implicit_reducible]
noncomputable def unResidualPreimageFixed (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    ↥(unResidualA' A A'' j U) →ₗ[k] Rep.quotientToInvariants A' U.toSubgroup :=
  LinearMap.codRestrict (invariants (A'.ρ.comp U.toSubgroup.subtype))
    (unResidualPreimage A' A A'' i j hexact hmono U)
    (unResidualPreimage_mem_invariants A' A A'' i j hexact hmono U)

@[simp]
theorem unResidualPreimageFixed_coe (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (x : ↥(unResidualA' A A'' j U)) :
    ((unResidualPreimageFixed A' A A'' i j hexact hmono U x :
        Rep.quotientToInvariants A' U.toSubgroup) : A')
      = unResidualPreimage A' A A'' i j hexact hmono U x := rfl

/-- **The LEFT-column norm leg** `N_{G/U} : A'(U) → (A')^G`.  For `x ∈ A'(U)` it is
`N_{G/U}(x')` where `x' ∈ (A')^U` is the unique `i`-preimage of `(x : A)`; its value
is a finite-group norm image on `A'`, hence lands in the full invariants
`(A')^G = invariants A'.ρ` (`normImage_mem_invariants`).  This is the crux left leg
of the terminal deg-0 snake vertical. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/U} : A'(U) → (A')^G`, left column, ~7440–7470)
noncomputable def unResidualNorm (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (_hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    ↥(unResidualA' A A'' j U) →ₗ[k] invariants A'.ρ :=
  LinearMap.codRestrict (invariants A'.ρ)
    ((invariants (A'.ρ.comp U.toSubgroup.subtype)).subtype.comp
      ((layerNorm A' U).comp (unResidualPreimageFixed A' A A'' i j hexact hmono U)))
    (fun _ => normImage_mem_invariants A' U
      (Submodule.mem_map_of_mem (LinearMap.mem_range_self (layerNorm A' U) _)))

/-- Underlying value of the left leg: `N_{G/U}(x)` is `layerNorm A' U` of the
`U`-fixed preimage `x'`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/U}(x) = N_{G/U}(x')`)
@[simp]
theorem unResidualNorm_coe (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (x : ↥(unResidualA' A A'' j U)) :
    ((unResidualNorm A' A A'' i j hij hexact hmono U x : invariants A'.ρ) : A')
      = ((layerNorm A' U (unResidualPreimageFixed A' A A'' i j hexact hmono U x :
          Rep.quotientToInvariants A' U.toSubgroup) :
            Rep.quotientToInvariants A' U.toSubgroup) : A') := rfl

/-- **Left commuting square (on underlying `A`-values).**  Transporting the left
leg `N_{G/U} : A'(U) → (A')^G` along `i.hom` recovers the middle leg
`N_{G/U} : \UN_U(A) → A^G` (`unLayerNorm A U`) on the underlying value: for
`x ∈ A'(U) ⊆ \UN_U(A)`,
`i.hom (N_{G/U} x) = N_{G/U} (x : \UN_U(A))` as elements of `A`.  This is the
naturality of the finite-group norm w.r.t. `i` (`unLayerNorm_hom_norm`) together
with `i.hom (x') = (x : A)`.  It is the left square of `normVertUN`, consumed by
the sibling assembly task. -/
-- blueprint.tex cf:tate-les-lc(i) (left square: `N_{G/U}` natural in `i`)
theorem unResidualNorm_ihom_coe (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (x : ↥(unResidualA' A A'' j U)) :
    i.hom ((unResidualNorm A' A A'' i j hij hexact hmono U x : invariants A'.ρ) : A')
      = ((unLayerNorm A U (x : layerUniversalNorms A U) : invariants A.ρ) : A) := by
  rw [unResidualNorm_coe, unLayerNorm_coe]
  have hnat := unLayerNorm_hom_norm A' A i U
    (unResidualPreimageFixed A' A A'' i j hexact hmono U x :
      Rep.quotientToInvariants A' U.toSubgroup)
  rw [← hnat]
  -- `fixedRepMap i x' = (x : A^U)` inside `A^U`, as their underlying `A`-values agree
  have hx' : ((fixedRepMap A' A i U.toSubgroup).hom
        (unResidualPreimageFixed A' A A'' i j hexact hmono U x) :
          Rep.quotientToInvariants A U.toSubgroup)
      = ((x : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) := by
    apply Subtype.ext
    rw [fixedRepMap_val, unResidualPreimageFixed_coe, unResidualPreimage_spec,
      unResidualToA_apply]
  rw [hx']

/-! ## Cross-level naturality of the norm vertical leg `N_{G/U}` w.r.t. `N_{U/V}`

The vertical legs `unLayerNorm M ·` of the terminal snake are compatible with the
norm transitions on the `\UN` layers: for `V ≤ U` open normal, norm transitivity
`N_{G/U} ∘ N_{U/V} = N_{G/V}` (`layerNorm_comp_normTransition`) gives the commuting
triangle

    \UN_V(M) --N_{U/V}--> \UN_U(M)
        \                    /
     N_{G/V}\              /N_{G/U}
          ↘              ↙
              M^G

into the (level-independent) full invariants `M^G`.  This is precisely the
vertical-leg half of the cross-level naturality of the snake data that the
sibling `…-4-3-1-2` needs in order to form the profinite limit `varprojlim_U δ_U`;
the connecting-map square `unSnakeδ_naturality` itself is deferred until the snake
connecting map `unSnakeδ_U` (child `…-1-1-2`) and the `SnakeInput` `normSnakeInputUN`
(child `…-1-1-1-2`) are available. -/

/-- **Cross-level naturality of the norm vertical leg** `N_{G/U}` w.r.t. the norm
transitions `N_{U/V}` on the `\UN` layers.  For `V ≤ U` open normal,
`N_{G/U} ∘ N_{U/V} = N_{G/V}` as maps `\UN_V(M) → M^G`, i.e.
`unLayerNorm M U (unLayerTransition M h x) = unLayerNorm M V x`.  This is norm
transitivity `layerNorm_comp_normTransition` on underlying values, and it is the
middle/right-leg component of the cross-level naturality of the terminal snake
data (the level-independent target `M^G` is the reason the profinite limit of the
connecting maps can be formed). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/U}∘N_{U/V}=N_{G/V}` into the full invariants `M^G`)
theorem unLayerNorm_unLayerTransition (M : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (x : layerUniversalNorms M V) :
    unLayerNorm M U (unLayerTransition M h x) = unLayerNorm M V x := by
  apply Subtype.ext
  rw [unLayerNorm_coe, unLayerNorm_coe, unLayerTransition_coe]
  exact layerNorm_comp_normTransition h (x : Rep.quotientToInvariants M V.toSubgroup)

/-- **Level transition on the residual left leg** `A'(V) → A'(U)`: the restriction
of the `\UN`-layer norm transition `N_{U/V}` (`unLayerTransition A h`) to the
residual kernels `A'(V) = ker(N_V(j)) → A'(U) = ker(N_U(j))`.  It mirrors
`unSurjColumnModuleTransition.τ₁` (`UNSurjectivityColumn.lean`) as a bare linear
map on the residual submodules; well-definedness is `unNormImageMap_unLayerTransition`
(the transition commutes with `N(j)`, so it preserves the kernels). -/
-- blueprint.tex cf:tate-les-lc(i) (residual transition `A'(V) → A'(U)`)
noncomputable def unResidualTransition (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    ↥(unResidualA' A A'' j V) →ₗ[k] ↥(unResidualA' A A'' j U) :=
  LinearMap.restrict (unLayerTransition A h) (fun x hx => by
    rw [mem_unResidualA'] at hx ⊢
    rw [unNormImageMap_unLayerTransition, hx, map_zero])

@[simp]
theorem unResidualTransition_coe (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (x : ↥(unResidualA' A A'' j V)) :
    ((unResidualTransition A A'' j h x : unResidualA' A A'' j U) :
        layerUniversalNorms A U)
      = unLayerTransition A h
          ((x : unResidualA' A A'' j V) : layerUniversalNorms A V) :=
  rfl

/-- **Cross-level naturality of the left norm leg** `N_{G/U} : A'(U) → (A')^G`
w.r.t. the residual transitions `N_{U/V}`.  For `V ≤ U`,
`N_{G/U}(unResidualTransition x) = N_{G/V}(x)` in the level-independent full
invariants `(A')^G`.  This is the left-column component of the cross-level
naturality of the terminal snake vertical (mirroring the middle/right-leg
`unLayerNorm_unLayerTransition`), so together the three legs give the full
leg-naturality datum consumed by the snake-input transition morphism.

Proof: the `U`-fixed preimage `x'_U` of `unResidualTransition x` equals the norm
transition `N_{U/V}(x'_V)` of the `V`-fixed preimage `x'_V` of `x` (both map under
`i.hom` to `N_{U/V}` of `(x : A)`, so injectivity `hmono` identifies them —
using `fixedRepMap_layerNormTransition`, naturality of `i` w.r.t. `N_{U/V}`); then
`layerNorm_comp_normTransition` (`N_{G/U}∘N_{U/V}=N_{G/V}` on `A'`) closes it. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/U}∘N_{U/V}=N_{G/V}` on the residual left leg)
theorem unResidualNorm_unResidualTransition (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (x : ↥(unResidualA' A A'' j V)) :
    unResidualNorm A' A A'' i j hij hexact hmono U (unResidualTransition A A'' j h x)
      = unResidualNorm A' A A'' i j hij hexact hmono V x := by
  apply Subtype.ext
  rw [unResidualNorm_coe, unResidualNorm_coe]
  -- `(fixedRepMap i V)(x'_V) = (x : A^V)` (both underlying `A`-values are `(x : A)`)
  have heq : (fixedRepMap A' A i V.toSubgroup).hom
        (unResidualPreimageFixed A' A A'' i j hexact hmono V x)
      = ((x : layerUniversalNorms A V) : Rep.quotientToInvariants A V.toSubgroup) := by
    apply Subtype.ext
    rw [fixedRepMap_val, unResidualPreimageFixed_coe, unResidualPreimage_spec,
      unResidualToA_apply]
  -- the `U`-fixed preimage of `τ x` is `N_{U/V}` of the `V`-fixed preimage of `x`
  have hpre : unResidualPreimageFixed A' A A'' i j hexact hmono U
        (unResidualTransition A A'' j h x)
      = layerNormTransition (A := A') h
          (unResidualPreimageFixed A' A A'' i j hexact hmono V x) := by
    apply Subtype.ext
    have hL : i.hom ((unResidualPreimageFixed A' A A'' i j hexact hmono U
            (unResidualTransition A A'' j h x) : Rep.quotientToInvariants A' U.toSubgroup) : A')
        = ((layerNormTransition (A := A) h
            ((x : layerUniversalNorms A V) : Rep.quotientToInvariants A V.toSubgroup) :
              Rep.quotientToInvariants A U.toSubgroup) : A) := by
      rw [unResidualPreimageFixed_coe, unResidualPreimage_spec, unResidualToA_apply,
        unResidualTransition_coe, unLayerTransition_coe]
    have hR : i.hom ((layerNormTransition (A := A') h
            (unResidualPreimageFixed A' A A'' i j hexact hmono V x) :
              Rep.quotientToInvariants A' U.toSubgroup) : A')
        = ((layerNormTransition (A := A) h
            ((x : layerUniversalNorms A V) : Rep.quotientToInvariants A V.toSubgroup) :
              Rep.quotientToInvariants A U.toSubgroup) : A) := by
      rw [← fixedRepMap_val, fixedRepMap_layerNormTransition, heq]
    exact hmono (hL.trans hR.symm)
  rw [hpre]
  exact layerNorm_comp_normTransition h
    (unResidualPreimageFixed A' A A'' i j hexact hmono V x)

/-! ## The terminal deg-0 snake vertical `normVertUN` and its `SnakeInput`

With the three legs (`unResidualNorm`, `unLayerNorm A U`, `unLayerNorm A'' U`) and
the two commuting squares (`unResidualNorm_ihom_coe` on the left, `unLayerNorm_hom_norm`
on the right) in hand, we assemble the vertical morphism of short complexes
`normVertUN` over `ModuleCat.{u} k` from the top `\UN`-column (pushed through
`forget₂ (Rep k (G ⧸ U)) (ModuleCat k)`) to the full `G`-invariants row (the image
of the `G`-SES `ShortComplex.mk i j hij` under `Rep.invariantsFunctor k G`), and
package the terminal `ShortComplex.SnakeInput`.  This mirrors
`ContinuousCohomology.normVert`/`normSnakeInput` (`NormSnake.lean`), but with the
**full**-invariants bottom row of the `G`-SES. -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- **Left-exactness of the ambient `G`-SES** `ShortComplex.mk i j hij`: it is exact
at the middle (`hexact`) and its first map `i` is mono (`hmono`).  This is the data a
left-exact functor (invariants) preserves; the surjectivity of `j` is *not* part of
the carried SES data (`flexibleFamilyResidual`), and is not needed for the
left-exactness of the invariants row. -/
-- blueprint.tex cf:tate-les-lc(i) (`0 → A' → A → A''` left-exact)
theorem normSES_exact_and_mono (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    (ShortComplex.mk i j hij).Exact ∧ Mono (ShortComplex.mk i j hij).f := by
  refine ⟨?_, (Rep.mono_iff_injective i).mpr hmono⟩
  apply Functor.reflects_exact_of_faithful (forget₂ (Rep k G) (ModuleCat k))
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact hexact

/-- **Middle/right commuting square (on underlying `A''`-values).**  For
`y ∈ \UN_U(A)`, `j.hom (N_{G/U} y) = N_{G/U} (N_U(j) y)` as elements of `A''`.  This
is the naturality of the finite-group norm w.r.t. `j` (`unLayerNorm_hom_norm`)
together with `unNormImageMap_coe`. -/
-- blueprint.tex cf:tate-les-lc(i) (right square: `N_{G/U}` natural in `j`)
theorem unLayerNorm_jhom_coe (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (y : layerUniversalNorms A U) :
    j.hom ((unLayerNorm A U y : invariants A.ρ) : A)
      = ((unLayerNorm A'' U (unNormImageMap A A'' j U y) : invariants A''.ρ) : A'') := by
  rw [unLayerNorm_coe, unLayerNorm_coe, unNormImageMap_coe]
  exact (unLayerNorm_hom_norm A A'' j U (y : Rep.quotientToInvariants A U.toSubgroup)).symm

/-- **The terminal deg-0 snake vertical.**  The morphism of short complexes over
`ModuleCat.{u} k` from the top `\UN`-column
`(unSurjColumn A A'' j U).map (forget₂ …)` to the full-invariants row
`(ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)`, whose legs are the
norm maps `N_{G/U}` (`unResidualNorm`, `unLayerNorm A U`, `unLayerNorm A'' U`).  The
left square reduces to `unResidualNorm_ihom_coe`, the right square to
`unLayerNorm_hom_norm A A'' j U`. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal snake vertical `N_{G/U}`, ~7440–7470)
@[implicit_reducible]
noncomputable def normVertUN (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    (unSurjColumn A A'' j U).map (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k))
      ⟶ (ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G) :=
  ShortComplex.homMk
    (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))
    (ModuleCat.ofHom (unLayerNorm A U))
    (ModuleCat.ofHom (unLayerNorm A'' U))
    (by
      -- LEFT square: `τ₁ ≫ (invariants).map i = (forget₂).map (subtype) ≫ τ₂`;
      -- reduces (by defeq of the functor images) to `unResidualNorm_ihom_coe`.
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact Subtype.ext (unResidualNorm_ihom_coe A' A A'' i j hij hexact hmono U x))
    (by
      -- RIGHT square: `τ₂ ≫ (invariants).map j = (forget₂).map (N_U j) ≫ τ₃`;
      -- reduces (by defeq of the functor images) to `unLayerNorm_jhom_coe`.
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      exact Subtype.ext (unLayerNorm_jhom_coe A A'' j U y))

@[simp] lemma normVertUN_τ₁ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    (normVertUN A' A A'' i j hij hexact hmono U).τ₁
      = ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U) := rfl

@[simp] lemma normVertUN_τ₂ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    (normVertUN A' A A'' i j hij hexact hmono U).τ₂
      = ModuleCat.ofHom (unLayerNorm A U) := rfl

@[simp] lemma normVertUN_τ₃ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    (normVertUN A' A A'' i j hij hexact hmono U).τ₃
      = ModuleCat.ofHom (unLayerNorm A'' U) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- **Left-exactness of the full `G`-invariants row.**  The invariants row
`(A')^G → A^G → (A'')^G` (image of the left-exact `G`-SES `ShortComplex.mk i j hij`
under `Rep.invariantsFunctor k G`) is exact at the middle and its first map is mono.
`Rep.invariantsFunctor k G` preserves finite limits (right adjoint), so it preserves
left-exact sequences (`Functor.preservesFiniteLimits_tfae`, statement 2). -/
-- blueprint.tex cf:tate-les-lc(i) (left-exactness of the invariants row)
theorem invariantsRowUN_exact_and_mono (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) :
    ((ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)).Exact
      ∧ Mono ((Rep.invariantsFunctor k G).map (ShortComplex.mk i j hij).f) := by
  obtain ⟨hex, hmo⟩ := normSES_exact_and_mono A' A A'' i j hij hexact hmono
  have : Mono (ShortComplex.mk i j hij).f := hmo
  refine ⟨hex.map_of_mono_of_preservesKernel (Rep.invariantsFunctor k G) hmo inferInstance, ?_⟩
  have : (Rep.invariantsFunctor k G).PreservesMonomorphisms := inferInstance
  infer_instance

/-- **The terminal deg-0 norm snake input.**  For the level-`U` `\UN`-surjectivity
hypothesis `hsurj : UNNormImageSurjAt A A'' j U`, the `ShortComplex.SnakeInput` over
`ModuleCat.{u} k` whose middle rows are the top `\UN`-column and the full
`G`-invariants row, whose vertical map is `normVertUN`, and whose kernel/cokernel
rows are the categorical kernel/cokernel of `normVertUN`.  The top row is right
exact + epi (`unSurjColumn_shortExact` pushed through the exact `forget₂`); the
bottom row is left exact + mono (`Rep.invariantsFunctor k G` preserves finite
limits, applied to `normSES_exact_and_mono`).  Mirrors
`ContinuousCohomology.normSnakeInput`. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 snake input)
@[implicit_reducible]
noncomputable def normSnakeInputUN (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    ShortComplex.SnakeInput (ModuleCat.{u} k) where
  L₀ := kernel (normVertUN A' A A'' i j hij hexact hmono U)
  L₁ := (unSurjColumn A A'' j U).map (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k))
  L₂ := (ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)
  L₃ := cokernel (normVertUN A' A A'' i j hij hexact hmono U)
  v₀₁ := kernel.ι _
  v₁₂ := normVertUN A' A A'' i j hij hexact hmono U
  v₂₃ := cokernel.π _
  w₀₂ := kernel.condition _
  w₁₃ := cokernel.condition _
  h₀ := kernelIsKernel _
  h₃ := cokernelIsCokernel _
  L₁_exact := ((unSurjColumn_shortExact A A'' j U hsurj).map_of_exact
    (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k))).exact
  epi_L₁_g := ((unSurjColumn_shortExact A A'' j U hsurj).map_of_exact
    (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k))).epi_g
  L₂_exact := (invariantsRowUN_exact_and_mono A' A A'' i j hij hexact hmono).1
  mono_L₂_f := (invariantsRowUN_exact_and_mono A' A A'' i j hij hexact hmono).2

/-! ## The terminal deg-0 snake connecting map `δ_U : X(A'',U) → (A')^G/N_{G/U}A'(U)`

With the `SnakeInput` `normSnakeInputUN` assembled, its `ShortComplex.SnakeInput.δ`
is the connecting map at snake-input level (`unSnakeδRaw`).  Conjugating by the two
objectwise kernel/cokernel presentations (`unSnakeL₀X₃Iso` on the source,
`unSnakeL₃X₁Iso` on the target) rewrites its source/target to the honest kernel
`X(A'',U) = ker(N_{G/U} : \UN_U(A'') → (A'')^G)` and cokernel
`(A')^G / N_{G/U} A'(U)` (FULL-invariants numerator `(A')^G`, not the residual
`A'(U)^{G/U}/N` object).  Mirrors `ContinuousCohomology.normSnakeδ`/`normSESδ`. -/

/-- The honest source object of the terminal snake `δ_U`:
`X(A'',U) = ker(N_{G/U} : \UN_U(A'') → (A'')^G)`, i.e. the categorical kernel of the
right/middle vertical leg `unLayerNorm A'' U`.  Wrapped as an opaque carrier so that the
`HasKernel` instance is bound once here and downstream defeq matches `unSnakeSource`
*syntactically* (ELABORATION.md techniques 1/6/12) — unfold via `unSnakeSource` to recover
`kernel (ModuleCat.ofHom (unLayerNorm A'' U))`. -/
-- blueprint.tex cf:tate-les-lc(i) (`X(A'',U)`, terminal snake source)
@[implicit_reducible]
noncomputable def unSnakeSource (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    ModuleCat.{u} k :=
  kernel (ModuleCat.ofHom (unLayerNorm A'' U))

/-- The honest target object of the terminal snake `δ_U`:
`(A')^G / N_{G/U} A'(U)`, i.e. the categorical cokernel of the left vertical leg
`unResidualNorm` (FULL-invariants numerator `(A')^G`, not the residual `A'(U)^{G/U}/N`
object).  Wrapped as an opaque carrier so its `HasCokernel` instance is bound once and
downstream defeq matches `unSnakeTarget` *syntactically* — unfold via `unSnakeTarget` to
recover `cokernel (ModuleCat.ofHom (unResidualNorm …))`. -/
-- blueprint.tex cf:tate-les-lc(i) (`(A')^G/N_{G/U}A'(U)`, terminal snake target)
@[implicit_reducible]
noncomputable def unSnakeTarget (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G) :
    ModuleCat.{u} k :=
  cokernel (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))

-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 snake connecting map, raw form)
-- maxHeartbeats override RETIRED (hygiene-heartbeats-27-1): builds at the 200000 default
-- (measured).
/-- The raw terminal-snake connecting map of `normSnakeInputUN`, with source/target
the snake-input-level objects `.L₀.X₃` and `.L₃.X₁`. -/
@[implicit_reducible]
noncomputable def unSnakeδRaw (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₀.X₃
      ⟶ (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₃.X₁ :=
  (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).δ

/-- The iso `(normSnakeInputUN …).L₀.X₃ ≅ X(A'',U)` (`= unSnakeSource A'' U`), obtained
from the fact that the projection `ShortComplex.π₃` preserves kernels.  Source stated
through `.L₀.X₃` so it matches `unSnakeδRaw`.  Mirrors
`ContinuousCohomology.normSnakeL₀X₃Iso`. -/
-- blueprint.tex cf:tate-les-lc(i) (`.L₀.X₃ ≅ X(A'',U)`)
@[implicit_reducible]
noncomputable def unSnakeL₀X₃Iso (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₀.X₃
      ≅ unSnakeSource A'' U :=
  PreservesKernel.iso ShortComplex.π₃ (normVertUN A' A A'' i j hij hexact hmono U)

/-- The iso `(normSnakeInputUN …).L₃.X₁ ≅ (A')^G/N_{G/U}A'(U)` (`= unSnakeTarget …`),
obtained from the fact that the projection `ShortComplex.π₁` preserves cokernels.  Source
stated through `.L₃.X₁` so it matches `unSnakeδRaw`.  Mirrors
`ContinuousCohomology.normSnakeL₃X₁Iso`. -/
-- blueprint.tex cf:tate-les-lc(i) (`.L₃.X₁ ≅ (A')^G/N_{G/U}A'(U)`)
@[implicit_reducible]
noncomputable def unSnakeL₃X₁Iso (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₃.X₁
      ≅ unSnakeTarget A' A A'' i j hij hexact hmono U :=
  PreservesCokernel.iso ShortComplex.π₁ (normVertUN A' A A'' i j hij hexact hmono U)

-- The conjugation `unSnakeδ_U` composes `unSnakeδRaw` with the two presentation isos,
-- all three stated over the `.L₀.X₃`/`.L₃.X₁` projections of the heavy `SnakeInput` and
-- the opaque carriers `unSnakeSource`/`unSnakeTarget`.  Each component's declared type
-- already carries the honest kernel/cokernel objects (the iso ascriptions own that
-- cross-definitional defeq), so we seal all six components `[local irreducible]`
-- (ELABORATION.md techniques 1/6/12): the elaborator then matches the shared middle
-- objects and the source/target carriers *syntactically*, and never re-`whnf`s the
-- `SnakeInput`/`PreservesX` structures or the `HasKernel`/`HasCokernel` instances (whose
-- carriers unfold through `invariants`/`subrepresentation`/`setOf` — the measured
-- offenders).  Do NOT add `respectTransparency false`: it would unfold these seals and
-- reintroduce the multi-million-heartbeat reduction they are here to prevent.
attribute [local irreducible]
  normSnakeInputUN unSnakeδRaw unSnakeL₀X₃Iso unSnakeL₃X₁Iso unSnakeSource unSnakeTarget in
-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 snake connecting map `δ_U`)
/-- **The terminal deg-0 snake connecting map** `δ_U : X(A'',U) ⟶ (A')^G/N_{G/U}A'(U)`.
This is the `ShortComplex.SnakeInput.δ` of `normSnakeInputUN` (`unSnakeδRaw`), conjugated
by the objectwise kernel/cokernel presentations `unSnakeL₀X₃Iso` / `unSnakeL₃X₁Iso` so
that its source and target are the honest kernel
`X(A'',U) = ker(N_{G/U} : \UN_U(A'') → (A'')^G)` (`unSnakeSource A'' U`) and cokernel
`(A')^G / N_{G/U} A'(U)` (`unSnakeTarget …`).  Mirrors
`ContinuousCohomology.normSESδ`.  This is the object whose inverse limit
`varprojlim_U ((A')^G / N_{G/U} A'(U))` the sibling task identifies with `Θ⁰(G,A')`. -/
@[implicit_reducible]
noncomputable def unSnakeδ_U (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    unSnakeSource A'' U ⟶ unSnakeTarget A' A A'' i j hij hexact hmono U :=
  (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurj).inv
    ≫ unSnakeδRaw A' A A'' i j hij hexact hmono U hsurj
    ≫ (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurj).hom

/-! ## Cross-level transitions of the snake source/target for `V ≤ U`

The honest source `unSnakeSource A'' U = ker(N_{G/U} : \UN_U(A'') → (A'')^G)` and
target `unSnakeTarget … U = (A')^G / N_{G/U} A'(U)` carry level transitions along the
norm transitions `N_{U/V}` (`V ≤ U`).  The source transition is the `kernel.map`
of `unLayerNorm A'' ·` induced by `unLayerTransition A'' h` (with the identity on the
level-independent invariants `(A'')^G`), using `unLayerNorm_unLayerTransition`; the
target transition is the `cokernel.map` of `unResidualNorm` induced by
`unResidualTransition`, using `unResidualNorm_unResidualTransition`.  These are the
two objects the sibling `…-4-3-1-2` composes into the profinite system whose limit is
`varprojlim_U δ_U`; the `unSnakeδ_naturality` square (below/deferred) makes `δ_U`
a morphism of these two systems. -/

/-- **Source level-transition** `X(A'',V) ⟶ X(A'',U)` of the terminal snake source,
i.e. the `kernel.map` of the middle/right norm legs `N_{G/·}(A'')` induced by the
`\UN`-layer norm transition `N_{U/V}` (`unLayerTransition A'' h`) and the identity on
the level-independent full invariants `(A'')^G`.  Well-defined because
`N_{G/U} ∘ N_{U/V} = N_{G/V}` (`unLayerNorm_unLayerTransition`). -/
-- blueprint.tex cf:tate-les-lc(i) (level transition of the snake source `X(A'',·)`)
@[implicit_reducible]
noncomputable def unSnakeSourceTransition (A'' : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) : unSnakeSource A'' V ⟶ unSnakeSource A'' U :=
  kernel.map (ModuleCat.ofHom (unLayerNorm A'' V)) (ModuleCat.ofHom (unLayerNorm A'' U))
    (ModuleCat.ofHom (unLayerTransition A'' h)) (𝟙 _)
    (by
      rw [Category.comp_id, ← ModuleCat.ofHom_comp]
      refine congrArg ModuleCat.ofHom (LinearMap.ext fun x => ?_)
      exact (unLayerNorm_unLayerTransition A'' h x).symm)

/-- **Target level-transition** `(A')^G/N_{G/V}A'(V) ⟶ (A')^G/N_{G/U}A'(U)` of the
terminal snake target, i.e. the `cokernel.map` of the left norm leg `unResidualNorm`
induced by the residual transition `N_{U/V}` (`unResidualTransition`) and the identity
on the level-independent full invariants `(A')^G`.  Well-defined because
`N_{G/U} ∘ N_{U/V} = N_{G/V}` on the residual left leg
(`unResidualNorm_unResidualTransition`). -/
-- blueprint.tex cf:tate-les-lc(i) (level transition of the snake target `(A')^G/N_{G/·}A'(·)`)
@[implicit_reducible]
noncomputable def unSnakeTargetTransition (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    unSnakeTarget A' A A'' i j hij hexact hmono V
      ⟶ unSnakeTarget A' A A'' i j hij hexact hmono U :=
  cokernel.map (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V))
    (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))
    (ModuleCat.ofHom (unResidualTransition A A'' j h)) (𝟙 _)
    (by
      rw [Category.comp_id, ← ModuleCat.ofHom_comp]
      refine congrArg ModuleCat.ofHom (LinearMap.ext fun x => ?_)
      exact (unResidualNorm_unResidualTransition A' A A'' i j hij hexact hmono h x).symm)

/-! ## The level-transition morphism of the two terminal norm snake inputs (`V ≤ U`)

With the source/target level-transitions in hand, we assemble the full
`ShortComplex.SnakeInput.Hom` between the two terminal norm snake inputs
`normSnakeInputUN … V` and `normSnakeInputUN … U` for `V ≤ U`.  Mirrors
`ContinuousCohomology.normSnakeHom` (`NormSnakeDeflation.lean`):

* `f₂ := 𝟙 _` — the FULL `G`-invariants bottom row `L₂` is level-INDEPENDENT.
* `f₁` — the transition of the top `\UN`-column pushed through `forget₂`
  (`unSurjColumnForget₂Transition`; a bare `ModuleCat` morphism of the
  `forget₂`-images, since a `Rep`-morphism across the changing quotient group is
  not available).
* `comm₁₂` reduces (via `ShortComplex.hom_ext`) to the three landed leg
  identities `unResidualNorm_unResidualTransition`, `unLayerNorm_unLayerTransition`
  (on `A` and `A''`).
* `f₀`/`f₃ := kernel.map`/`cokernel.map` of `normVertUN` induced by `comm₁₂`;
  `comm₀₁`/`comm₂₃` are the `kernel.lift`/`cokernel.desc` factorisation laws.

The two component identities `unSnakeInputTransition_f₀_τ₃` / `_f₃_τ₁` connect the
snake-input-level legs to the honest source/target transitions
`unSnakeSourceTransition` / `unSnakeTargetTransition` (via the kernel/cokernel
presentation-iso naturality of `ShortComplex.π₃` / `π₁`), and are exactly what the
δ-naturality child (`…-3-2`) feeds into `ShortComplex.SnakeInput.naturality_δ`. -/

/-- **The `forget₂`-image top-row level transition** `f₁ : L₁_V ⟶ L₁_U`.  The
transition of the top `\UN`-column `unSurjColumn A A'' j ·` pushed through
`forget₂ (Rep k (G ⧸ ·)) (ModuleCat k)`, as a bare `ModuleCat` short-complex
morphism: `τ₁ = unResidualTransition`, `τ₂ = unLayerTransition A`,
`τ₃ = unLayerTransition A''`.  (`unSurjColumnModuleTransition`,
`UNSurjectivityColumn.lean`, is for the `kerSESModule` presentation
`unSurjColumnModule`, not for this `forget₂`-image; hence a direct construction.) -/
-- blueprint.tex cf:tate-les-lc(i) (level transition of the `\UN` surjectivity column)
@[implicit_reducible]
noncomputable def unSurjColumnForget₂Transition (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (unSurjColumn A A'' j V).map (forget₂ (Rep k (G ⧸ V.toSubgroup)) (ModuleCat.{u} k))
      ⟶ (unSurjColumn A A'' j U).map
          (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k)) where
  τ₁ := ModuleCat.ofHom (unResidualTransition A A'' j h)
  τ₂ := ModuleCat.ofHom (unLayerTransition A h)
  τ₃ := ModuleCat.ofHom (unLayerTransition A'' h)
  comm₁₂ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    apply Subtype.ext
    rfl
  comm₂₃ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact unNormImageMap_unLayerTransition A A'' j h x

@[simp] lemma unSurjColumnForget₂Transition_τ₁ (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (unSurjColumnForget₂Transition A A'' j h).τ₁
      = ModuleCat.ofHom (unResidualTransition A A'' j h) := rfl

@[simp] lemma unSurjColumnForget₂Transition_τ₂ (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (unSurjColumnForget₂Transition A A'' j h).τ₂
      = ModuleCat.ofHom (unLayerTransition A h) := rfl

@[simp] lemma unSurjColumnForget₂Transition_τ₃ (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (unSurjColumnForget₂Transition A A'' j h).τ₃
      = ModuleCat.ofHom (unLayerTransition A'' h) := rfl

/-- **The middle square `comm₁₂` of the snake-input transition.**  The
`forget₂`-image top-row transition `f₁` composed with the level-`U` vertical
`normVertUN … U` equals the level-`V` vertical `normVertUN … V` (`f₂ = 𝟙` on the
level-independent invariants row).  Reduces per-leg to the three cross-level
norm-naturality lemmas `unResidualNorm_unResidualTransition` /
`unLayerNorm_unLayerTransition`. -/
-- blueprint.tex cf:tate-les-lc(i) (comm₁₂ of the snake-input transition, three leg identities)
lemma unSurjColumnForget₂Transition_comp_normVertUN (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    unSurjColumnForget₂Transition A A'' j h
        ≫ normVertUN A' A A'' i j hij hexact hmono U
      = normVertUN A' A A'' i j hij hexact hmono V := by
  apply ShortComplex.hom_ext
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ShortComplex.comp_τ₁, unSurjColumnForget₂Transition_τ₁, normVertUN_τ₁,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    exact unResidualNorm_unResidualTransition A' A A'' i j hij hexact hmono h x
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ShortComplex.comp_τ₂, unSurjColumnForget₂Transition_τ₂, normVertUN_τ₂,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    exact unLayerNorm_unLayerTransition A h x
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ShortComplex.comp_τ₃, unSurjColumnForget₂Transition_τ₃, normVertUN_τ₃,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    exact unLayerNorm_unLayerTransition A'' h x

/-- **The level-transition morphism of the two terminal norm snake inputs.**  For
`V ≤ U` open normal, the `ShortComplex.SnakeInput.Hom` from `normSnakeInputUN … V`
to `normSnakeInputUN … U`.  Middle legs: `f₁ = unSurjColumnForget₂Transition`
(top row), `f₂ = 𝟙` (level-independent full `G`-invariants row); outer legs:
`f₀`/`f₃` the `kernel.map`/`cokernel.map` of `normVertUN` induced by the middle
square `comm₁₂`.  Mirrors `ContinuousCohomology.normSnakeHom`. -/
-- blueprint.tex cf:tate-les-lc(i) (level-transition morphism of the terminal norm snake inputs)
@[implicit_reducible]
noncomputable def unSnakeInputTransition (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (hsurjV : UNNormImageSurjAt A A'' j V)
    (hsurjU : UNNormImageSurjAt A A'' j U) :
    (normSnakeInputUN A' A A'' i j hij hexact hmono V hsurjV).Hom
      (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurjU) where
  f₀ := kernel.map (normVertUN A' A A'' i j hij hexact hmono V)
          (normVertUN A' A A'' i j hij hexact hmono U)
          (unSurjColumnForget₂Transition A A'' j h) (𝟙 _)
          (by rw [Category.comp_id]
              exact (unSurjColumnForget₂Transition_comp_normVertUN
                A' A A'' i j hij hexact hmono h).symm)
  f₁ := unSurjColumnForget₂Transition A A'' j h
  f₂ := 𝟙 _
  f₃ := cokernel.map (normVertUN A' A A'' i j hij hexact hmono V)
          (normVertUN A' A A'' i j hij hexact hmono U)
          (unSurjColumnForget₂Transition A A'' j h) (𝟙 _)
          (by rw [Category.comp_id]
              exact (unSurjColumnForget₂Transition_comp_normVertUN
                A' A A'' i j hij hexact hmono h).symm)
  comm₀₁ := by
    dsimp only [normSnakeInputUN]
    exact kernel.lift_ι _ _ _
  comm₁₂ := by
    dsimp only [normSnakeInputUN]
    rw [Category.comp_id]
    exact unSurjColumnForget₂Transition_comp_normVertUN A' A A'' i j hij hexact hmono h
  comm₂₃ := by
    dsimp only [normSnakeInputUN]
    exact (cokernel.π_desc _ _ _).symm

/-- **Component identity `f₀.τ₃`** consumed by the δ-naturality child via
`SnakeInput.naturality_δ`: the source-leg component of the snake-input transition
equals the honest source transition `unSnakeSourceTransition`, conjugated by the
kernel presentation iso `unSnakeL₀X₃Iso`.  Obtained from the kernel-preservation
naturality `kernel_map_comp_preserves_kernel_iso_inv` of `ShortComplex.π₃`. -/
-- blueprint.tex cf:tate-les-lc(i) (snake-input transition, f₀.τ₃ ↔ unSnakeSourceTransition)
theorem unSnakeInputTransition_f₀_τ₃ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (hsurjV : UNNormImageSurjAt A A'' j V)
    (hsurjU : UNNormImageSurjAt A A'' j U) :
    (unSnakeInputTransition A' A A'' i j hij hexact hmono h hsurjV hsurjU).f₀.τ₃
      = (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hsurjV).hom
        ≫ unSnakeSourceTransition A'' h
        ≫ (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurjU).inv := by
  have e_ker : unSnakeSourceTransition A'' h
        ≫ (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurjU).inv
      = (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hsurjV).inv
        ≫ (unSnakeInputTransition A' A A'' i j hij hexact hmono h hsurjV hsurjU).f₀.τ₃ :=
    kernel_map_comp_preserves_kernel_iso_inv (G := ShortComplex.π₃)
      (f := normVertUN A' A A'' i j hij hexact hmono V)
      (normVertUN A' A A'' i j hij hexact hmono U)
      (unSurjColumnForget₂Transition A A'' j h) (𝟙 _)
      (by rw [Category.comp_id]
          exact (unSurjColumnForget₂Transition_comp_normVertUN
            A' A A'' i j hij hexact hmono h).symm)
  rw [e_ker, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **Component identity `f₃.τ₁`** consumed by the δ-naturality child via
`SnakeInput.naturality_δ`: the target-leg component of the snake-input transition
equals the honest target transition `unSnakeTargetTransition`, conjugated by the
cokernel presentation iso `unSnakeL₃X₁Iso`.  Obtained from the cokernel-preservation
naturality `preserves_cokernel_iso_comp_cokernel_map` of `ShortComplex.π₁`.
(Orientation `.hom ≫ … ≫ .inv` chosen so that, with `unSnakeInputTransition_f₀_τ₃`,
`naturality_δ` composes to `δ_V ≫ unSnakeTargetTransition = unSnakeSourceTransition ≫ δ_U`.) -/
-- blueprint.tex cf:tate-les-lc(i) (snake-input transition, f₃.τ₁ ↔ unSnakeTargetTransition)
theorem unSnakeInputTransition_f₃_τ₁ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (hsurjV : UNNormImageSurjAt A A'' j V)
    (hsurjU : UNNormImageSurjAt A A'' j U) :
    (unSnakeInputTransition A' A A'' i j hij hexact hmono h hsurjV hsurjU).f₃.τ₁
      = (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono V hsurjV).hom
        ≫ unSnakeTargetTransition A' A A'' i j hij hexact hmono h
        ≫ (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurjU).inv := by
  have e_cok : (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono V hsurjV).hom
        ≫ unSnakeTargetTransition A' A A'' i j hij hexact hmono h
      = (unSnakeInputTransition A' A A'' i j hij hexact hmono h hsurjV hsurjU).f₃.τ₁
        ≫ (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurjU).hom :=
    preserves_cokernel_iso_comp_cokernel_map (G := ShortComplex.π₁)
      (f := normVertUN A' A A'' i j hij hexact hmono V)
      (normVertUN A' A A'' i j hij hexact hmono U)
      (unSurjColumnForget₂Transition A A'' j h) (𝟙 _)
      (by rw [Category.comp_id]
          exact (unSurjColumnForget₂Transition_comp_normVertUN
            A' A A'' i j hij hexact hmono h).symm)
  rw [← Category.assoc, e_cok, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-! ## The cross-level naturality square of the terminal snake connecting map -/

-- The naturality square relates the two heavy `SnakeInput` δ's through the four
-- objectwise presentation isos, conjugated to `unSnakeδ_U`.  We seal the heavy
-- carriers `[local irreducible]` (mirroring `unSnakeδ_U`), but deliberately keep
-- `unSnakeδRaw` reducible so the defeq `(normSnakeInputUN …).δ = unSnakeδRaw …`
-- (needed to align `SnakeInput.naturality_δ` with `unSnakeδ_U`'s body) is a cheap
-- delta-unfolding that never re-`whnf`s the sealed `normSnakeInputUN` structure.
-- (Do NOT add `respectTransparency false`: it would unfold the seals and reintroduce
-- the multi-million-heartbeat reduction they prevent — see `unSnakeδ_U`.)
attribute [local irreducible]
  normSnakeInputUN unSnakeL₀X₃Iso unSnakeL₃X₁Iso unSnakeSource unSnakeTarget in
-- blueprint.tex cf:tate-les-lc(i) (naturality square of terminal deg-0 snake `δ_U`, `N_{U/V}`)
/-- **Cross-level naturality square of the terminal deg-0 snake connecting map.**  For
`V ≤ U` open normal, the connecting map `δ_U` of the terminal norm snake commutes with
the source/target level transitions along `N_{U/V}`:

    δ_V ≫ unSnakeTargetTransition = unSnakeSourceTransition ≫ δ_U.

This makes `δ_U` a morphism of the source/target inverse systems, and is the datum the
sibling task consumes to identify `varprojlim_U δ_U` with `Θ⁰(G,A')`.  Proved by
`ShortComplex.SnakeInput.naturality_δ` of `unSnakeInputTransition`, with its two outer
column components rewritten via `unSnakeInputTransition_f₀_τ₃` / `_f₃_τ₁` and the four
presentation isos cancelled against `unSnakeδ_U`.  Mirrors `tateδNegOne_seam`. -/
theorem unSnakeδ_naturality (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (hsurjV : UNNormImageSurjAt A A'' j V)
    (hsurjU : UNNormImageSurjAt A A'' j U) :
    unSnakeδ_U A' A A'' i j hij hexact hmono V hsurjV
        ≫ unSnakeTargetTransition A' A A'' i j hij hexact hmono h
      = unSnakeSourceTransition A'' h
        ≫ unSnakeδ_U A' A A'' i j hij hexact hmono U hsurjU := by
  -- Naturality of the snake δ along `φ = unSnakeInputTransition`:
  -- `S₁.δ ≫ φ.f₃.τ₁ = φ.f₀.τ₃ ≫ S₂.δ`.
  have hnat := ShortComplex.SnakeInput.naturality_δ
    (unSnakeInputTransition A' A A'' i j hij hexact hmono h hsurjV hsurjU)
  rw [unSnakeInputTransition_f₀_τ₃ A' A A'' i j hij hexact hmono h hsurjV hsurjU,
    unSnakeInputTransition_f₃_τ₁ A' A A'' i j hij hexact hmono h hsurjV hsurjU] at hnat
  -- The snake-input δ's are (defeq) `unSnakeδRaw …`.
  have hδV : (normSnakeInputUN A' A A'' i j hij hexact hmono V hsurjV).δ
      = unSnakeδRaw A' A A'' i j hij hexact hmono V hsurjV := rfl
  have hδU : (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurjU).δ
      = unSnakeδRaw A' A A'' i j hij hexact hmono U hsurjU := rfl
  rw [hδV, hδU] at hnat
  -- Unfold `δ_U = L₀X₃Iso.inv ≫ unSnakeδRaw ≫ L₃X₁Iso.hom`, move the source iso across,
  -- and cancel the target iso; the remaining goal is exactly `hnat`.
  simp only [unSnakeδ_U, Category.assoc]
  rw [Iso.inv_comp_eq,
    ← cancel_mono (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurjU).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc] at hnat ⊢
  exact hnat

/-! ## Per-layer terminal snake exactness (`i`-side composite-zero) -/

-- The composite-zero fact `δ_U ≫ (i-induced target-cokernel map) = 0` is exactly
-- Mathlib's snake exactness `ShortComplex.SnakeInput.δ_L₃_f : S.δ ≫ S.L₃.f = 0`
-- applied to `S = normSnakeInputUN …`, conjugated through the target presentation iso
-- `unSnakeL₃X₁Iso`.  We seal the heavy carriers `[local irreducible]` (mirroring
-- `unSnakeδ_U`), keeping `unSnakeδRaw` reducible so the defeq
-- `(normSnakeInputUN …).δ = unSnakeδRaw …` is a cheap delta-unfolding that never
-- re-`whnf`s the sealed `normSnakeInputUN` structure.  The `i`-induced target map is
-- stated as `unSnakeL₃X₁Iso.inv ≫ (normSnakeInputUN …).L₃.f`
-- (`L₃ = cokernel (normVertUN …)`, `L₃.f` the objectwise cokernel map induced by `i`),
-- i.e. the honest-cokernel target `unSnakeTarget …` mapped into `(normSnakeInputUN …).L₃.X₂`
-- (`≅ A^G/N_{G/U}A(U)`).  This matches the target-side bridge form of
-- `class-formations-6-1-5-2` (which composes `unSnakeL₃X₁Iso.inv` on the target).
attribute [local irreducible]
  normSnakeInputUN unSnakeL₀X₃Iso unSnakeL₃X₁Iso unSnakeSource unSnakeTarget in
-- blueprint.tex cf:tate-les-lc(i) (per-layer terminal snake exactness, `i`-side δ_U ≫ f = 0)
/-- **Per-layer terminal snake exactness (`i`-side).**  The terminal deg-`0` snake
connecting map `δ_U : X(A'',U) ⟶ (A')^G/N_{G/U}A'(U)` composed with the `i`-induced map
on the snake target cokernel row (`(normSnakeInputUN …).L₃.f`, transported through the
target presentation iso `unSnakeL₃X₁Iso.inv`) is zero:

    δ_U ≫ (unSnakeL₃X₁Iso.inv ≫ (normSnakeInputUN …).L₃.f) = 0.

This is the degree-`0`/snake analogue of the negative-range layer fact
`unSurjColumnδFlex'_comp_fmap` (`class-formations-6-1-2-2`).  It is exactly Mathlib's
snake exactness `ShortComplex.SnakeInput.δ_L₃_f : S.δ ≫ S.L₃.f = 0` instantiated at
`S = normSnakeInputUN …` (whose `δ` is `unSnakeδRaw`), conjugated through
`unSnakeL₃X₁Iso` on the target: the `hom ≫ inv` pair cancels and `δ_L₃_f` closes the
result. -/
theorem unSnakeδ_U_comp_L₃_f (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj
        ≫ (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurj).inv
          ≫ (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₃.f = 0 := by
  -- Snake exactness at the target cokernel row: `S.δ ≫ S.L₃.f = 0`.
  have hδ := ShortComplex.SnakeInput.δ_L₃_f
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj)
  -- `S.δ` is (defeq) `unSnakeδRaw …`.
  have hraw : (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).δ
      = unSnakeδRaw A' A A'' i j hij hexact hmono U hsurj := rfl
  rw [hraw] at hδ
  -- Unfold `δ_U = L₀X₃Iso.inv ≫ unSnakeδRaw ≫ L₃X₁Iso.hom`; the `hom ≫ inv` pair on the
  -- target cancels, leaving `L₀X₃Iso.inv ≫ (unSnakeδRaw ≫ L₃.f)`, closed by `hδ`.
  simp only [unSnakeδ_U, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hδ, Limits.comp_zero]

end ClassFieldTheory
