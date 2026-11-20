/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs


/-!
# Part 9: the finite-layer universal-norm surjectivity short exact sequence

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules over a
profinite group `G`, the *actual* source of the negative-range boundary `δⁱ` of the
level-compact Tate long exact sequence (`\label{cf:tate-les-lc}`(i), proof at
blueprint.tex ~7430–7470) is the **finite-layer surjectivity short exact
sequence** of `G/U`-modules

  `0 → A'(U) → UN_U(A) → UN_U(A'') → 0`,   where
  `A'(U) := ker( N_U(j) : UN_U(A) → UN_U(A'') )`.

Here `UN_U(A) = N_{G/U}C^U = normImage A U` is the universal-norm layer, a
submodule of `A^G ⊆ A` (hence carrying the *trivial* `G/U`-action), and
`N_U(j) : UN_U(A) → UN_U(A'')` is the restriction of the coefficient map
`j.hom : A → A''` to the norm layers (`fhom_mem_normImage`).  The sequence is
short exact precisely because the level-compact surjectivity hypothesis
`ClassFieldTheory.LevelCompactSurjHyp A A'' j` (`\label{cf:tate-les-lc-surj}`)
makes `N_U(j)` surjective at a cofinal system of `U`.  Applying
`TateCohomology.δ` to this SES is the finite-layer boundary of
`cf:tate-les-lc`(i) — *not* `TateCohomology.δ` on the single-module Tate presentation
columns `normColumnZero` / `negOneColumn`.

## Main definitions

* `ClassFieldTheory.normImageMap A A'' j U : UN_U(A) →ₗ[k] UN_U(A'')` — the
  finite-layer restriction `N_U(j)` of `j.hom` to the norm images.
  -- blueprint.tex cf:tate-les-lc (the map `N_U(j)`)
* `ClassFieldTheory.residualA' A A'' j U : Submodule k (normImage A U)` —
  `A'(U) := ker(N_U(j))`.
  -- blueprint.tex cf:tate-les-lc (`A'(U)`)
* `ClassFieldTheory.surjColumn A A'' j U : ShortComplex (Rep k (G ⧸ U))` — the
  finite-layer surjectivity column `0 → A'(U) → UN_U(A) → UN_U(A'') → 0` as
  trivial `G/U`-representations, with `surjColumn_shortExact` under
  `NormImageSurjAt` and `exists_cofinal_normImageSurj` extracting the cofinal
  surjectivity from `LevelCompactSurjHyp`.
  -- blueprint.tex cf:tate-les-lc(i) (the SES `0 → A'(U) → UN_U(A) → UN_U(A'') → 0`)

## Reuse

We reuse `normImage`, `layerNorm`, `fhom_mem_normImage`, `fixedRepMap_val`,
`Rep.trivialFunctor` (exact, from `UniversalNormColumns`) and
`LevelCompactSurjHyp` (`TateLESDefs`).
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The finite-layer norm-image map `N_U(j)` and `A'(U)` -/

/-- The finite-layer map `N_U(j) : UN_U(A) → UN_U(A'')`, the restriction of the
coefficient map `j.hom : A → A''` to the universal-norm layers
`UN_U(A) = normImage A U ⊆ A` and `UN_U(A'') = normImage A'' U ⊆ A''` (`j.hom`
carries the norm image into the norm image by `fhom_mem_normImage`). -/
-- blueprint.tex cf:tate-les-lc (the map `N_U(j) : UN_U(A) → UN_U(A'')`)
noncomputable def normImageMap (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    normImage A U →ₗ[k] normImage A'' U :=
  LinearMap.restrict j.hom.toLinearMap (fun _ hc => fhom_mem_normImage A A'' j U hc)

@[simp]
theorem normImageMap_coe (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (x : normImage A U) :
    ((normImageMap A A'' j U x : normImage A'' U) : A'') = j.hom (x : A) :=
  rfl

/-- The finite-layer module `A'(U) := ker(N_U(j)) ⊆ UN_U(A)` — the kernel of the
norm-image map, sitting inside the universal-norm layer `UN_U(A) = normImage A U`.
Blueprint `cf:tate-les-lc`(i): `A'(U) = ker(N_U j)` with
`UN_U(A') ⊆ A'(U) ⊆ (A')^U`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) := ker(N_U(j))`)
-- `@[implicit_reducible]`: a transparent wrapper (`LinearMap.ker` of the named map
-- `normImageMap`), so consumers see the kernel submodule at `.implicit` transparency.
@[implicit_reducible]
noncomputable def residualA' (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    Submodule k (normImage A U) :=
  LinearMap.ker (normImageMap A A'' j U)

theorem mem_residualA' {A A'' : Rep k G} {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    {x : normImage A U} :
    x ∈ residualA' A A'' j U ↔ j.hom (x : A) = 0 := by
  rw [residualA', LinearMap.mem_ker, ← Subtype.coe_inj, normImageMap_coe,
    ZeroMemClass.coe_zero]

/-! ## The tautological kernel–surjection short exact sequence -/

/-- The tautological module short complex `0 → ker ψ → M → N → 0` for a linear map
`ψ : M → N` (with `f = ` inclusion of `ker ψ`, `g = ψ`).  It is short exact exactly
when `ψ` is surjective (see `kerSESModule_shortExact`). -/
@[implicit_reducible]
noncomputable def kerSESModule {M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (ψ : M →ₗ[k] N) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker ψ).subtype) (ModuleCat.ofHom ψ)
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply]
      exact LinearMap.mem_ker.mp x.property)

/-- The kernel–surjection sequence `0 → ker ψ → M → N → 0` is short exact when `ψ`
is surjective: `(ker ψ).subtype` is injective, `ψ` is surjective, and
`range (subtype) = ker ψ` (exactness at the middle). -/
lemma kerSESModule_shortExact {M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (ψ : M →ₗ[k] N) (hψ : Function.Surjective ψ) :
    (kerSESModule ψ).ShortExact where
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    exact Subtype.val_injective
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    exact hψ
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (by
    rw [LinearMap.exact_iff]
    exact (Submodule.range_subtype _).symm)

/-! ## The finite-layer surjectivity column `0 → A'(U) → UN_U(A) → UN_U(A'') → 0` -/

/-- The finite-layer surjectivity column at the *module* level:
`0 → A'(U) → UN_U(A) → UN_U(A'') → 0`, i.e. the kernel–surjection sequence of the
norm-image map `N_U(j)`. -/
-- blueprint.tex cf:tate-les-lc(i) (surjectivity SES, module level)
@[implicit_reducible]
noncomputable def surjColumnModule (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) : ShortComplex (ModuleCat.{u} k) :=
  kerSESModule (normImageMap A A'' j U)

/-- The **finite-layer surjectivity column** as a short complex of *trivial*
`G/U`-representations:

  `0 → A'(U) → UN_U(A) → UN_U(A'') → 0`.

The universal-norm layers `UN_U(A) = normImage A U` and `UN_U(A'') = normImage A'' U`
lie inside `A^G` / `(A'')^G`, hence carry the trivial `G/U`-action; `A'(U)` is the
kernel of `N_U(j)`.  Packaged as `Rep.trivialFunctor` of `surjColumnModule`.  Its
left term `X₁` is `A'(U)` as the residual `G/U`-representation. -/
-- blueprint.tex cf:tate-les-lc(i) (the SES `0 → A'(U) → UN_U(A) → UN_U(A'') → 0`)
@[implicit_reducible]
noncomputable def surjColumn (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    ShortComplex (Rep k (G ⧸ U.toSubgroup)) :=
  (Rep.trivialFunctor k (G ⧸ U.toSubgroup)).mapShortComplex.obj (surjColumnModule A A'' j U)

/-- The middle term of the surjectivity column is the trivial `G/U`-representation
on the universal-norm layer `UN_U(A) = normImage A U`. -/
@[simp]
theorem surjColumn_X₂ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (surjColumn A A'' j U).X₂
      = Rep.trivial k (G ⧸ U.toSubgroup) (normImage A U) := rfl

/-- The right term of the surjectivity column is the trivial `G/U`-representation
on the universal-norm layer `UN_U(A'') = normImage A'' U`. -/
@[simp]
theorem surjColumn_X₃ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (surjColumn A A'' j U).X₃
      = Rep.trivial k (G ⧸ U.toSubgroup) (normImage A'' U) := rfl

/-- The left term of the surjectivity column is the trivial `G/U`-representation on
`A'(U) = residualA'`. -/
@[simp]
theorem surjColumn_X₁ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (surjColumn A A'' j U).X₁
      = Rep.trivial k (G ⧸ U.toSubgroup) (residualA' A A'' j U) := rfl

/-- The **finite-layer surjectivity level condition** at `U`: the norm-image map
`N_U(j) : UN_U(A) → UN_U(A'')` is surjective.  This is what makes the surjectivity
column short exact; the level-compact surjectivity hypothesis
(`LevelCompactSurjHyp`) supplies it at a cofinal system of `U`
(`exists_cofinal_normImageSurj`). -/
-- blueprint.tex cf:tate-les-lc-surj (surjectivity of `N_U(j)` at level `U`)
@[implicit_reducible]
def NormImageSurjAt (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) : Prop :=
  Function.Surjective (normImageMap A A'' j U)

/-- **The surjectivity column is short exact** whenever `N_U(j)` is surjective at
`U`: it is `Rep.trivialFunctor` (exact) applied to the kernel–surjection SES of
`N_U(j)`. -/
-- blueprint.tex cf:tate-les-lc(i) (`0 → A'(U) → UN_U(A) → UN_U(A'') → 0` short exact)
lemma surjColumn_shortExact (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (h : NormImageSurjAt A A'' j U) : (surjColumn A A'' j U).ShortExact :=
  (kerSESModule_shortExact _ h).map_of_exact (Rep.trivialFunctor k (G ⧸ U.toSubgroup))

/-- **Extraction of cofinal surjectivity from the level-compact surjectivity
hypothesis.**  `LevelCompactSurjHyp A A'' j` supplies a cofinal system `S` of open
normal subgroups at which the *norm-layer* surjectivity holds; this rephrases it as
`NormImageSurjAt` (surjectivity of the norm-image map `N_U(j)`), so
`surjColumn_shortExact` applies at each `U ∈ S`. -/
-- blueprint.tex cf:tate-les-lc-surj (cofinal surjectivity of `N_U(j)`)
theorem exists_cofinal_normImageSurj (A A'' : Rep k G) (j : A ⟶ A'')
    (h : LevelCompactSurjHyp A A'' j) :
    ∃ S : Set (OpenNormalSubgroup G),
      (∀ U : OpenNormalSubgroup G, ∃ V ∈ S, V ≤ U) ∧
        ∀ U ∈ S, NormImageSurjAt A A'' j U := by
  obtain ⟨S, hcof, hsurj⟩ := h
  refine ⟨S, hcof, fun U hU y => ?_⟩
  obtain ⟨z, hz, hzeq⟩ := Submodule.mem_map.mp y.property
  obtain ⟨x', hx', hxeq⟩ := hsurj U hU z hz
  refine ⟨⟨(x' : A), Submodule.mem_map.mpr ⟨x', hx', rfl⟩⟩, ?_⟩
  apply Subtype.ext
  have hval := congrArg (Subtype.val) hxeq
  rw [fixedRepMap_val A A'' j U x'] at hval
  -- `hval : j.hom (x' : A) = (z : A'')`; and `(z : A'') = (y : A'')` by `hzeq`.
  rw [normImageMap_coe, hval]
  exact hzeq

/-! ## Level naturality of the surjectivity column (cone legs for `δⁱ`)

For `V ≤ U` open normal, the norm transition `N_{U/V}` on the universal-norm
layers is realised at the *ambient* level (`UN_U(A) = normImage A U ⊆ A`) by the
submodule inclusion `normImage A V ≤ normImage A U` (`normImage_mono`, whose
proof factors precisely through `layerNormTransition`, blueprint's `N_{U/V}`).
These inclusions carry `A'(V) = ker(N_V j)` into `A'(U) = ker(N_U j)` because
`j.hom` sends the smaller norm layer into the smaller residual, and they assemble
into a morphism of the module-level surjectivity short complexes
`surjColumnModule … V ⟶ surjColumnModule … U`.  Applying `TateCohomology.δ`
layerwise to these morphisms is what exhibits the finite-layer boundary legs as a
cone over `tateProfiniteTransition` / the `flexibilityDiagram` in the `δⁱ`
assembly of `class-formations-2-1-3-1` (blueprint `\label{cf:tate-les-lc}`(i),
proof at blueprint.tex ~7440–7470). -/

/-- **Left leg / modified deflation on the residual `A'(U)`.**  For `V ≤ U` the
ambient norm-image inclusion `normImage A V ≤ normImage A U` carries
`A'(V) = ker(N_V j)` into `A'(U) = ker(N_U j)`: if `j.hom (x : A) = 0` for
`x ∈ UN_V(A)` then the same underlying element of `UN_U(A)` still lies in the
kernel of `N_U(j)` (norm naturality of `j`, blueprint ~7440). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{U/V}` carries `A'(V)` into `A'(U)`)
noncomputable def residualA'Transition (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    residualA' A A'' j V →ₗ[k] residualA' A A'' j U :=
  (Submodule.inclusion (normImage_mono (A := A) h)).restrict (fun x hx => by
    rw [mem_residualA'] at hx ⊢
    simpa using hx)

@[simp]
theorem residualA'Transition_coe (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (x : residualA' A A'' j V) :
    (((residualA'Transition A A'' j h x : residualA' A A'' j U) :
        normImage A U) : A) = ((x : normImage A V) : A) := rfl

/-- **The level-naturality morphism of surjectivity columns.**  For `V ≤ U` open
normal, the norm transitions `N_{U/V}` on the universal-norm layers
`UN_V(A) → UN_U(A)` and `UN_V(A'') → UN_U(A'')` (the ambient inclusions
`normImage_mono`) together with the induced map `A'(V) → A'(U)`
(`residualA'Transition`) form a morphism of the module-level surjectivity short
complexes

  `surjColumnModule A A'' j V ⟶ surjColumnModule A A'' j U`.

Both squares commute: the middle/right legs are the norm-image inclusions and the
boundary maps are restrictions of `j.hom`, so commutativity is the equality
`j.hom (x : A) = j.hom (x : A)` on underlying elements. -/
-- blueprint.tex cf:tate-les-lc(i) (level naturality of `0→A'(U)→UN_U(A)→UN_U(A'')→0`)
noncomputable def surjColumnModuleTransition (A A'' : Rep k G) (j : A ⟶ A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    surjColumnModule A A'' j V ⟶ surjColumnModule A A'' j U where
  τ₁ := ModuleCat.ofHom (residualA'Transition A A'' j h)
  τ₂ := ModuleCat.ofHom (Submodule.inclusion (normImage_mono (A := A) h))
  τ₃ := ModuleCat.ofHom (Submodule.inclusion (normImage_mono (A := A'') h))
  comm₁₂ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    apply Subtype.ext
    rfl
  comm₂₃ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    apply Subtype.ext
    rfl

/-! ## The layerwise finite-layer boundary leg `TateCohomology.δ(surjColumn)` -/

/-- **The finite-layer boundary leg at level `U`.**  Applying the finite-group
Tate connecting homomorphism `TateCohomology.δ` to the (short-exact, under
`NormImageSurjAt`) surjectivity column
`0 → A'(U) → UN_U(A) → UN_U(A'') → 0` of `G/U`-modules yields the boundary

  `Θⁱ(G/U, UN_U(A'')) ⟶ Θⁱ⁺¹(G/U, A'(U))`,

the snake map of `cf:tate-les-lc`(i) at the single layer `U`.  These are the legs
that (transported by `surjColumnModuleTransition`) must form a cone over the
`flexibilityDiagram` for `A'` with vertex the profinite/flexibility system for
`A''` in the `δⁱ` assembly of `class-formations-2-1-3-1`. -/
-- blueprint.tex cf:tate-les-lc(i) (finite-layer boundary `δ` at level `U`, ~7440–7470)
noncomputable def surjColumnδ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (h : NormImageSurjAt A A'' j U) (i : ℤ) :
    tateCohomology (surjColumn A A'' j U).X₃ i ⟶
      tateCohomology (surjColumn A A'' j U).X₁ (i + 1) :=
  TateCohomology.δ (surjColumn_shortExact A A'' j U h) i

end ClassFieldTheory
