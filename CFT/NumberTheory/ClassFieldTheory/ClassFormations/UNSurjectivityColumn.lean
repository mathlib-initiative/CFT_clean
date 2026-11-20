/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual


/-!
# Part 9: the faithful `\UN`-based finite-layer surjectivity short exact sequence

This module builds the blueprint-faithful finite-layer surjectivity short exact
sequence of `\label{cf:tate-les-lc}`(i):

  `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`,

over the **per-layer universal-norm subgroups**
`\UN_U(A) = ⋂_{V⊆U} N_{U/V}A^V = ClassFieldTheory.layerUniversalNorms A U`,
which are `G/U`-subrepresentations of `A^U` carrying the *nontrivial* residual
`G/U`-action (blueprint.tex ~7250–7300, ~7353–7361, ~7383–7389).

This is the honest object of the surjectivity column: the existing
`CFT/ClassFormations/SurjectivityColumn.lean` column is built on
`normImage A U = N_{G/U}A^U`, the *whole-group* norm image landing in `A^G` with
trivial `G/U`-action — which is **not** `layerUniversalNorms A U` (the two are
incomparable) and so cannot carry the nontrivial residual action the flexibility
lemma (`\label{cf:flexibility}`) requires. This file is purely *additive*: it does
not remove the existing `normImage`-based definitions; it constructs the faithful
`\UN`-based analogues alongside them.

## Main definitions

* `ClassFieldTheory.unLayerRep A U : Rep k (G ⧸ U)` — `\UN_U(A)` as a
  (nontrivial) `G/U`-subrepresentation of `A^U`, i.e.
  `Rep.subrepresentation (Rep.quotientToInvariants A U) (layerUniversalNorms A U) …`.
* `ClassFieldTheory.unNormImageMap A A'' j U : \UN_U(A) →ₗ[k] \UN_U(A'')` — the
  restriction of the layer coefficient map `fixedRepMap A A'' j U` to the
  universal-norm submodules.
* `ClassFieldTheory.unResidualA' A A'' j U := ker(unNormImageMap …)` — `A'(U)`.
* `ClassFieldTheory.unNormImageRepHom A A'' j U : unLayerRep A U ⟶ unLayerRep A'' U`
  — `N_U(j)` as a `G/U`-equivariant morphism.
* `ClassFieldTheory.unSurjColumn A A'' j U : ShortComplex (Rep k (G ⧸ U))` — the
  SES `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` of `G/U`-representations.
* `ClassFieldTheory.UNSurjHyp A A'' j` — the *faithful* level-compact
  surjectivity hypothesis over `\UN` (blueprint `cf:tate-les-lc`(i)).

## Reuse

We reuse `layerUniversalNorms`, `layerUniversalNorms_invt`,
`layerUniversalNorms_transition_le`, `fixedRepMap`, `fixedRepMap_val`,
`fixedRepMap_layerNormTransition` and `Rep.subrepresentation` / `Rep.subtype`.
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## `\UN_U(A)` as a `G/U`-subrepresentation of `A^U` -/

/-- `\UN_U(A) = layerUniversalNorms A U` as a **`G/U`-subrepresentation** of
`A^U = Rep.quotientToInvariants A U`, restricting the residual `G/U`-action. Unlike the
whole-group norm image `normImage A U`, this carries a genuinely nontrivial
`G/U`-action. -/
-- blueprint.tex cf:tate-les-lc(i) (`\UN_U(A)` as a `G/U`-module)
@[implicit_reducible]
noncomputable def unLayerRep (A : Rep k G) (U : OpenNormalSubgroup G) :
    Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (layerUniversalNorms A U)
    (layerUniversalNorms_le_comap A U)

/-! ## The finite-layer norm-image map `N_U(j)` on `\UN` and `A'(U)` -/

/-- **The layer coefficient map carries `\UN_U(A)` into `\UN_U(A'')`.**  For
`x ∈ \UN_U(A)` and every `V ⊆ U`, `x` is an `N_{U/V}`-norm from `A^V`, and by
naturality of `j` w.r.t. the norm transitions (`fixedRepMap_layerNormTransition`)
its image `j.hom x` is the corresponding `N_{U/V}`-norm from `A''^V`, so it lies
in `⋂_V N_{U/V}A''^V = \UN_U(A'')`. -/
-- blueprint.tex cf:tate-les-lc (`N_U(j)` carries `\UN_U(A)` into `\UN_U(A'')`)
theorem fhom_mem_layerUniversalNorms (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) {x : Rep.quotientToInvariants A U.toSubgroup}
    (hx : x ∈ layerUniversalNorms A U) :
    (fixedRepMap A A'' j U.toSubgroup).hom x ∈ layerUniversalNorms A'' U := by
  rw [mem_layerUniversalNorms] at hx ⊢
  rintro ⟨V, hVU⟩
  obtain ⟨b, hb⟩ := hx ⟨V, hVU⟩
  refine ⟨(fixedRepMap A A'' j V.toSubgroup).hom b, ?_⟩
  apply Subtype.ext
  rw [← fixedRepMap_layerNormTransition A A'' j hVU b, hb]

/-- The finite-layer map `N_U(j) : \UN_U(A) → \UN_U(A'')`, the restriction of the
layer coefficient map `fixedRepMap A A'' j U` to the per-layer universal-norm
submodules. -/
-- blueprint.tex cf:tate-les-lc (N_U(j) on \UN)
noncomputable def unNormImageMap (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    layerUniversalNorms A U →ₗ[k] layerUniversalNorms A'' U :=
  LinearMap.restrict (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap
    (fun _ hc => fhom_mem_layerUniversalNorms A A'' j U hc)

@[simp]
theorem unNormImageMap_coe (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (x : layerUniversalNorms A U) :
    ((unNormImageMap A A'' j U x : layerUniversalNorms A'' U) :
        Rep.quotientToInvariants A'' U.toSubgroup)
      = (fixedRepMap A A'' j U.toSubgroup).hom (x : Rep.quotientToInvariants A U.toSubgroup) :=
  rfl

/-- The finite-layer residual `A'(U) := ker(N_U(j)) ⊆ \UN_U(A)`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) := ker(N_U(j))`)
@[implicit_reducible]
noncomputable def unResidualA' (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : Submodule k (layerUniversalNorms A U) :=
  LinearMap.ker (unNormImageMap A A'' j U)

theorem mem_unResidualA' {A A'' : Rep k G} {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    {x : layerUniversalNorms A U} :
    x ∈ unResidualA' A A'' j U ↔ unNormImageMap A A'' j U x = 0 :=
  LinearMap.mem_ker

/-! ## `N_U(j)` as a `G/U`-equivariant morphism -/

/-- **The finite-layer norm map `N_U(j)` as a morphism of `G/U`-representations**
`\UN_U(A) ⟶ \UN_U(A'')`.  It is the restriction of the equivariant layer
coefficient map `fixedRepMap A A'' j U`; equivariance is `Rep.hom_comm_apply`. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_U(j)` equivariant)
noncomputable def unNormImageRepHom (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : unLayerRep A U ⟶ unLayerRep A'' U :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (unNormImageMap A A'' j U) (by
      intro g v
      apply Subtype.ext
      change ((unNormImageMap A A'' j U
          (((Rep.quotientToInvariants A U.toSubgroup).ρ g).restrict
            (layerUniversalNorms_le_comap A U g) v) :
            layerUniversalNorms A'' U) : Rep.quotientToInvariants A'' U.toSubgroup)
        = ((Rep.quotientToInvariants A'' U.toSubgroup).ρ g)
            ((unNormImageMap A A'' j U v : layerUniversalNorms A'' U) :
              Rep.quotientToInvariants A'' U.toSubgroup)
      rw [unNormImageMap_coe, unNormImageMap_coe]
      change (fixedRepMap A A'' j U.toSubgroup).hom
          ((Rep.quotientToInvariants A U.toSubgroup).ρ g
            (v : Rep.quotientToInvariants A U.toSubgroup)) = _
      exact Rep.hom_comm_apply (fixedRepMap A A'' j U.toSubgroup) g _))

/-- The underlying linear map of `N_U(j)` as a morphism of `G/U`-representations is
`unNormImageMap A A'' j U`: the unfolding point of `unNormImageRepHom`. -/
theorem unNormImageRepHom_hom_toLinearMap (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    (unNormImageRepHom A A'' j U).hom.toLinearMap = unNormImageMap A A'' j U :=
  rfl

@[simp]
theorem unNormImageRepHom_hom_apply (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) (x : unLayerRep A U) :
    (unNormImageRepHom A A'' j U).hom x = unNormImageMap A A'' j U x :=
  rfl

/-! ## `A'(U)` as a `G/U`-subrepresentation and the surjectivity SES -/

/-- `A'(U) = ker(N_U(j))` is invariant under the residual `G/U`-action on
`\UN_U(A)`, since `N_U(j)` is equivariant (kernel of an intertwining map). -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U)` is a `G/U`-submodule)
theorem unResidualA'_le_comap (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup) :
    unResidualA' A A'' j U ≤
      (unResidualA' A A'' j U).comap
        (((Rep.quotientToInvariants A U.toSubgroup).ρ g).restrict
          (layerUniversalNorms_le_comap A U g)) := by
  intro x hx
  rw [mem_unResidualA'] at hx
  rw [Submodule.mem_comap, mem_unResidualA']
  apply Subtype.ext
  rw [unNormImageMap_coe]
  change (fixedRepMap A A'' j U.toSubgroup).hom
      ((Rep.quotientToInvariants A U.toSubgroup).ρ g
        (x : Rep.quotientToInvariants A U.toSubgroup)) = 0
  rw [Rep.hom_comm_apply]
  have hx0 : ((unNormImageMap A A'' j U x : layerUniversalNorms A'' U) :
      Rep.quotientToInvariants A'' U.toSubgroup) = 0 := by rw [hx]; rfl
  rw [unNormImageMap_coe] at hx0
  rw [hx0, map_zero]

/-- `A'(U) = ker(N_U(j))` as the residual `G/U`-subrepresentation of `\UN_U(A)`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U)` as a `G/U`-module)
@[implicit_reducible]
noncomputable def unResidualRep (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (unLayerRep A U) (unResidualA' A A'' j U)
    (unResidualA'_le_comap A A'' j U)

/-- **The faithful finite-layer surjectivity column**
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` as a short complex of
`G/U`-representations: `f` is the subrepresentation inclusion of
`A'(U) = ker(N_U(j))` into `\UN_U(A)`, and `g = N_U(j)`.  Unlike
`surjColumn`, the middle and right terms carry the *nontrivial* residual
`G/U`-action. -/
-- blueprint.tex cf:tate-les-lc(i) (the SES `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`)
@[implicit_reducible]
noncomputable def unSurjColumn (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : ShortComplex (Rep k (G ⧸ U.toSubgroup)) :=
  ShortComplex.mk
    (Rep.subtype (unLayerRep A U) (unResidualA' A A'' j U) (unResidualA'_le_comap A A'' j U))
    (unNormImageRepHom A A'' j U)
    (by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      -- `x : A'(U) = ker`, so `N_U(j) x = 0`.
      have hx : unNormImageMap A A'' j U x.val = 0 := mem_unResidualA'.mp x.property
      exact hx)

@[simp]
theorem unSurjColumn_X₂ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (unSurjColumn A A'' j U).X₂ = unLayerRep A U := rfl

@[simp]
theorem unSurjColumn_X₃ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (unSurjColumn A A'' j U).X₃ = unLayerRep A'' U := rfl

@[simp]
theorem unSurjColumn_f (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (unSurjColumn A A'' j U).f =
      Rep.subtype (unLayerRep A U) (unResidualA' A A'' j U) (unResidualA'_le_comap A A'' j U) :=
  rfl

@[simp]
theorem unSurjColumn_g (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (unSurjColumn A A'' j U).g = unNormImageRepHom A A'' j U := rfl

@[simp]
theorem unSurjColumn_X₁ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (unSurjColumn A A'' j U).X₁ = unResidualRep A A'' j U := rfl

/-! ## The surjectivity hypothesis over `\UN` and short-exactness -/

/-- **The `\UN`-level surjectivity condition at `U`**: the norm-image map
`N_U(j) : \UN_U(A) → \UN_U(A'')` is surjective.  Blueprint `cf:tate-les-lc`(i)
phrases the surjectivity hypothesis over `\UN` (the induced map
`\UN_U(A) → \UN_U(A'')`), *not* over the whole-group norm image, so this is the
faithful level condition — distinct from `NormImageSurjAt`. -/
-- blueprint.tex cf:tate-les-lc(i) (surjectivity of `N_U(j)` over `\UN`)
def UNNormImageSurjAt (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) : Prop :=
  Function.Surjective (unNormImageMap A A'' j U)

/-- **The faithful level-compact surjectivity hypothesis** over `\UN`
(blueprint `cf:tate-les-lc`(i) / `cf:tate-les-lc-surj`): the induced map
`\UN_U(A) → \UN_U(A'')` is surjective for a cofinal system of open normal `U`.
This is the honest replacement for `LevelCompactSurjHyp`, which is (incorrectly)
phrased on the whole-group norm image `range (layerNorm)`; see
`class-formations-2-flexfamily-hyp-2-4`. -/
-- blueprint.tex cf:tate-les-lc(i) (level-compact surjectivity hypothesis over `\UN`)
def UNSurjHyp (A A'' : Rep k G) (j : A ⟶ A'') : Prop :=
  ∃ S : Set (OpenNormalSubgroup G),
    (∀ U : OpenNormalSubgroup G, ∃ V ∈ S, V ≤ U) ∧
      ∀ U ∈ S, UNNormImageSurjAt A A'' j U

/-- **Extraction of cofinal `\UN`-surjectivity from `UNSurjHyp`.** -/
-- blueprint.tex cf:tate-les-lc(i) (cofinal surjectivity of `N_U(j)` over `\UN`)
theorem exists_cofinal_unNormImageSurj (A A'' : Rep k G) (j : A ⟶ A'')
    (h : UNSurjHyp A A'' j) :
    ∃ S : Set (OpenNormalSubgroup G),
      (∀ U : OpenNormalSubgroup G, ∃ V ∈ S, V ≤ U) ∧
        ∀ U ∈ S, UNNormImageSurjAt A A'' j U :=
  h

/-- **The faithful surjectivity column is short exact** whenever `N_U(j)` is
surjective at `U`: the inclusion `A'(U) ↪ \UN_U(A)` is mono, `N_U(j)` is epi by
the surjectivity hypothesis, and exactness at the middle is `range(subtype) =
ker(N_U(j))`.  Because the middle/right terms are *nontrivial* residual
subrepresentations, `Rep.trivialFunctor` cannot be reused; the short-exactness
must be established for the SES of subrepresentations directly. -/
-- blueprint.tex cf:tate-les-lc(i) (`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` short exact)
lemma unSurjColumn_shortExact (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (h : UNNormImageSurjAt A A'' j U) : (unSurjColumn A A'' j U).ShortExact := by
  have hmono : Mono (unSurjColumn A A'' j U).f := by
    rw [Rep.mono_iff_injective]
    exact Submodule.injective_subtype _
  have hepi : Epi (unSurjColumn A A'' j U).g := by
    rw [Rep.epi_iff_surjective, unSurjColumn_g]
    rw [UNNormImageSurjAt] at h
    intro y
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, (unNormImageRepHom_hom_apply A A'' j U x).trans hx⟩
  have hexact : (unSurjColumn A A'' j U).Exact := by
    apply Functor.reflects_exact_of_faithful
      (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat k))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    -- `unResidualA' = ker (unNormImageMap)` by definition, so the underlying SES
    -- is the standard kernel-inclusion / map exactness.
    have hker : Function.Exact (unResidualA' A A'' j U).subtype
        (unNormImageRepHom A A'' j U).hom.toLinearMap := by
      rw [unNormImageRepHom_hom_toLinearMap]
      exact LinearMap.exact_subtype_ker_map (unNormImageMap A A'' j U)
    exact hker
  exact { mono_f := hmono, epi_g := hepi, exact := hexact }

/-! ## Level naturality of the faithful surjectivity column (module level)

Because `unSurjColumn A A'' j V` and `unSurjColumn A A'' j U` live in *different*
categories (`Rep k (G ⧸ V)` and `Rep k (G ⧸ U)`), the level transition is not a
morphism of `Rep`-short-complexes; as with the existing normImage column
(`surjColumnModuleTransition`) it is expressed at the underlying module level over
`ModuleCat k`, with the middle/right legs the norm transitions on the `\UN`
layers (`layerUniversalNorms_transition_le`).  The residual-`Rep`-level cone
realisation is the deflation/`res` machinery deferred to the boundary-cone
children. -/

/-- **The norm-transition map on the `\UN` layers.**  For `V ≤ U`, the norm
transition `N_{U/V}` restricts to a `k`-linear map
`\UN_V(A) → \UN_U(A)`, since `N_{U/V}` carries `\UN_V(A)` into `\UN_U(A)`
(`layerUniversalNorms_transition_le`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{U/V}` on the `\UN` layers)
noncomputable def unLayerTransition (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) : layerUniversalNorms A V →ₗ[k] layerUniversalNorms A U :=
  LinearMap.restrict (layerNormTransition (A := A) h) (fun _ hx =>
    layerUniversalNorms_transition_le h (Submodule.mem_map_of_mem hx))

@[simp]
theorem unLayerTransition_coe (A : Rep k G) {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (x : layerUniversalNorms A V) :
    ((unLayerTransition A h x : layerUniversalNorms A U) :
        Rep.quotientToInvariants A U.toSubgroup)
      = layerNormTransition (A := A) h (x : Rep.quotientToInvariants A V.toSubgroup) :=
  rfl

/-- The faithful surjectivity column at the **module** level:
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`, i.e. the kernel–surjection sequence of
`N_U(j)` over `\UN`. -/
-- blueprint.tex cf:tate-les-lc(i) (surjectivity SES over `\UN`, module level)
noncomputable def unSurjColumnModule (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : ShortComplex (ModuleCat.{u} k) :=
  kerSESModule (unNormImageMap A A'' j U)

/-- **Naturality of `N_U(j)` w.r.t. the norm transitions on the `\UN` layers.**
For `V ≤ U`, the finite-layer norm map `N(j)` commutes with the norm transitions
`N_{U/V}` on the `\UN` layers:
`N_U(j) ∘ unLayerTransition A h = unLayerTransition A'' h ∘ N_V(j)`.  On underlying
values this is `fixedRepMap_layerNormTransition` (naturality of `j` w.r.t.
`N_{U/V}`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N(j)` natural w.r.t. `N_{U/V}` on `\UN`, ~7440)
theorem unNormImageMap_unLayerTransition (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (x : layerUniversalNorms A V) :
    unNormImageMap A A'' j U (unLayerTransition A h x)
      = unLayerTransition A'' h (unNormImageMap A A'' j V x) := by
  apply Subtype.ext
  rw [unNormImageMap_coe, unLayerTransition_coe, unLayerTransition_coe, unNormImageMap_coe]
  exact Subtype.ext (fixedRepMap_layerNormTransition A A'' j h x)

/-- **The level-transition morphism of the faithful surjectivity columns** at the
module level.  For `V ≤ U` open normal, the norm transitions `N_{U/V}` on the
`\UN` layers (`unLayerTransition`) together with the induced map on the residual
`A'(V) → A'(U)` form a morphism of the module-level surjectivity short complexes
`unSurjColumnModule A A'' j V ⟶ unSurjColumnModule A A'' j U`.

The residual left-leg construction and the two commuting-square proofs (using
`fixedRepMap_layerNormTransition` for naturality of `N_U(j)` w.r.t. the norm
transitions) are the substantive work, deferred to a follow-up child. -/
-- blueprint.tex cf:tate-les-lc(i) (level naturality of the `\UN` surjectivity SES)
noncomputable def unSurjColumnModuleTransition (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    unSurjColumnModule A A'' j V ⟶ unSurjColumnModule A A'' j U where
  τ₁ := ModuleCat.ofHom
    (LinearMap.restrict (unLayerTransition A h) (fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [unNormImageMap_unLayerTransition, hx, map_zero]))
  τ₂ := ModuleCat.ofHom (unLayerTransition A h)
  τ₃ := ModuleCat.ofHom (unLayerTransition A'' h)
  comm₁₂ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    apply Subtype.ext
    rfl
  comm₂₃ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact unNormImageMap_unLayerTransition A A'' j h x

/-! ## The source layer map `\UN_V(A') → \UN_V(A)` and the two *provable* layer
exactness directions

The **source layer map** induced by `i : A' ⟶ A` on the per-layer universal norms
is simply `unNormImageMap A' A i V : \UN_V(A') → \UN_V(A)` (the same restriction
construction, applied to `i`).  From the whole-group SES
`0 → A' →ⁱ A →ʲ A''` we get, per level `V`, the two directions of the layer
exactness that hold *from `hexact`/`hmono` alone*:

* **`im ⊆ ker`** (`unNormImageMap_source_mem_unResidualA'`): the source map lands
  in the residual kernel `A'(V) = unResidualA' A A'' j V = ker(N_V(j))`, because
  `j ∘ i = 0` on underlying values (`hexact.apply_apply_eq_zero`).
* **injectivity** (`unNormImageMap_source_injective`): the source map is
  injective, since on underlying values it is `i.hom`, injective by `hmono`.
  This is the *uniqueness* half of the identification: a residual-kernel element
  has **at most one** source preimage in `\UN_V(A')`.

> **Caveat on the converse direction (`ker ⊆ im`).**  The *existence* of a source
> preimage `d ∈ \UN_V(A')` for an arbitrary residual-kernel element
> `x ∈ ker(N_V(j))` is **not** a per-level consequence of `hexact`/`hmono`.
> Exactness of the whole-group SES gives a unique `x' ∈ (A')^V` with `i(x') = x`
> (`unResidualPreimage`, `TateLESBoundaryZeroSnakeLayer.lean`), but `x'` need not
> be a *universal norm* at level `V`: for `W ⊆ V`, `x = N_{V/W}(b)` with
> `b ∈ A^W` gives only `N_{V/W}(j b) = j x = 0`, i.e. `j b ∈ ker(N_{V/W})` on
> `(A'')^W`, which does **not** force `b ∈ im i` (that residual `\hat H^{-1}`
> obstruction is exactly the `lim¹`/flexibility content).  So the existence /
> extraction direction is supplied by the flexibility König engine
> (`FlexibleFamily.augLimit_le_augLimitSub` on `univNormFamily A'`, cf. the parent
> thread engine), **not** by this file. -/

/-- **The source layer map lands in the residual kernel** (`im ⊆ ker`).  For
`d ∈ \UN_V(A')`, the induced source map value `unNormImageMap A' A i V d ∈ \UN_V(A)`
lies in the residual kernel `A'(V) = ker(N_V(j))`, since on underlying values
`N_V(j)(N_V(i) d) = j(i d) = 0` by exactness of the whole-group SES. -/
-- blueprint.tex cf:tate-les-lc(i) (`im(\UN_V(A') → \UN_V(A)) ⊆ ker(N_V(j)) = A'(V)`)
theorem unNormImageMap_source_mem_unResidualA' (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (d : layerUniversalNorms A' V) :
    unNormImageMap A' A i V d ∈ unResidualA' A A'' j V := by
  rw [mem_unResidualA']
  have h1 : (((unNormImageMap A A'' j V (unNormImageMap A' A i V d) :
        layerUniversalNorms A'' V) : Rep.quotientToInvariants A'' V.toSubgroup) : A'') = 0 := by
    rw [unNormImageMap_coe, fixedRepMap_val, unNormImageMap_coe, fixedRepMap_val]
    exact hexact.apply_apply_eq_zero (d : A')
  apply Subtype.ext
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  exact h1

/-- **The residual kernel contains the image of the source layer map** (`im ⊆ ker`),
phrased as a submodule inclusion. -/
-- blueprint.tex cf:tate-les-lc(i) (`im(\UN_V(A') → \UN_V(A)) ⊆ A'(V)`)
theorem unNormImageMap_source_range_le (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (V : OpenNormalSubgroup G) :
    LinearMap.range (unNormImageMap A' A i V) ≤ unResidualA' A A'' j V := by
  rintro _ ⟨d, rfl⟩
  exact unNormImageMap_source_mem_unResidualA' A' A A'' i j hexact V d

/-- **The source layer map is injective** (uniqueness of the source preimage).
On underlying values `unNormImageMap A' A i V` is `i.hom`, which is injective by
`hmono`; hence a residual-kernel element of `\UN_V(A)` has at most one preimage in
`\UN_V(A')`. -/
-- blueprint.tex cf:tate-les-lc(i) (`\UN_V(A') ↪ \UN_V(A)` mono; uniqueness of preimage)
theorem unNormImageMap_source_injective (A' A : Rep k G) (i : A' ⟶ A)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G) :
    Function.Injective (unNormImageMap A' A i V) := by
  intro x y hxy
  have hv := congrArg
    (fun z : layerUniversalNorms A V => (z : Rep.quotientToInvariants A V.toSubgroup)) hxy
  rw [unNormImageMap_coe, unNormImageMap_coe] at hv
  have hv2 := congrArg (fun z : Rep.quotientToInvariants A V.toSubgroup => (z : A)) hv
  rw [fixedRepMap_val, fixedRepMap_val] at hv2
  exact Subtype.ext (Subtype.ext (hmono hv2))

/-! ### The per-level source identification handle the assembly cites

Packaging the two provable directions: the source layer map lands in the residual
kernel (`unNormImageMap_source_mem_unResidualA'`) and is injective
(`unNormImageMap_source_injective`).  Together they exhibit `\UN_V(A')` as an
injective image *inside* the residual kernel `A'(V) = unResidualA' A A'' j V`.
This is exactly the handle the terminal assembly consumes: once the flexibility
König engine produces a `\UN_V(A')` thread, `unSourceToResidual` places it inside
`A'(V)` and `unSourceToResidual_injective` gives the well-definedness/uniqueness.
The *surjectivity* of this corestriction (the `ker ⊆ im` existence direction) is
provably not per-level (see the caveat above); it is supplied by the engine. -/

/-- **The source layer map, corestricted into the residual kernel** `A'(V)`.
Given whole-group exactness, `unNormImageMap A' A i V` factors through the residual
kernel `unResidualA' A A'' j V = ker(N_V(j))`, so we obtain a `k`-linear map
`\UN_V(A') → A'(V)` directly. -/
-- blueprint.tex cf:tate-les-lc(i) (`\UN_V(A') → A'(V)`, the source→residual layer map)
noncomputable def unSourceToResidual (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (V : OpenNormalSubgroup G) :
    layerUniversalNorms A' V →ₗ[k] unResidualA' A A'' j V :=
  (unNormImageMap A' A i V).codRestrict (unResidualA' A A'' j V)
    (fun d => unNormImageMap_source_mem_unResidualA' A' A A'' i j hexact V d)

@[simp] theorem unSourceToResidual_coe (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (d : layerUniversalNorms A' V) :
    (unSourceToResidual A' A A'' i j hexact V d : layerUniversalNorms A V)
      = unNormImageMap A' A i V d :=
  rfl

/-- **The source→residual layer map is injective.**  This is the per-level
uniqueness half of the source identification `A'(V) = im(\UN_V(A') → \UN_V(A))`:
each residual-kernel element has at most one source preimage in `\UN_V(A')`. -/
-- blueprint.tex cf:tate-les-lc(i) (`\UN_V(A') ↪ A'(V)` mono; uniqueness of source preimage)
theorem unSourceToResidual_injective (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G) :
    Function.Injective (unSourceToResidual A' A A'' i j hexact V) := by
  intro x y hxy
  refine unNormImageMap_source_injective A' A i hmono V ?_
  rw [← unSourceToResidual_coe A' A A'' i j hexact V x,
    ← unSourceToResidual_coe A' A A'' i j hexact V y, hxy]

end ClassFieldTheory
