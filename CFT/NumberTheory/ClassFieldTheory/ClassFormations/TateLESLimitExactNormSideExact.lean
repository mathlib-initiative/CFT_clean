/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactLevelInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactNormSideSurjFibre

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactNormSideExactFibre

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# LIMIT-LEVEL NORM-SIDE substrate: compact varprojlim-exactness on `layerNormLimit`

Task `dual-abstract-htate-flexibility-reroute-…-2-1-1` (NORM-SIDE substrate).
This is the firewall-clean module supplying the norm-side compact varprojlim
exactness that the child-(b) pinning glue (`…-2-1`) consumes.

For a left-exact sequence of level-compact `G`-modules `0 → A' →ⁱ A →ʲ A''`, this
module provides:

* `layerNormLimitMap` — the functorial `i`/`j`-induced additive maps on the
  `AddInvLim`-based norm limits
  `layerNormLimit A' →+ layerNormLimit A →+ layerNormLimit A''`, defined
  levelwise by the layer coefficient map `fixedRepMap` and cohering with the
  norm transitions `N_{U/V}` (`fixedRepMap_layerNormTransition`);
* `layerNormLimitToUniversal_naturality` — the compatibility of `layerNormLimitMap`
  with the top-component projection `layerNormLimitToUniversal`;
* `layerNormLimitMap_surjective` — surjectivity of the `j`-induced map, via the
  direct compact-fibre König argument (`exists_layerNormLimit_j_preimage`,
  `TateLESLimitExactNormSideSurjFibre.lean`) on the child-(a) SES;
* `layerNormLimitMap_exact` — middle-exactness `ker(j-induced) = range(i-induced)`,
  discharged (given `hij : i ≫ j = 0` and levelwise middle-exactness `hmid`) by the
  same compact-fibre König argument specialised to `i`
  (`exists_layerNormLimit_i_preimage_of_fibre_nonempty` /
  `normImageFibre_nonempty`, `TateLESLimitExactNormSideExactFibre.lean`);
* `layerNormLimitMap_injective` — injectivity of the `i`-induced map from `hmono`.

## Firewall (LOAD-BEARING)

This module is transitively clean of `TateLESThreadSourceVanish`,
`UNRelNegOneFibreCofinal`, `NegOneNormImageProductDescent`,
`NegOneUniversalNormDescentML`, `NegOneNormPreimageASubStep2`,
`NegOneNormKernelMLCore`, `NegOneFibreNonemptyBelowBarrier` (verified by
transitive-import grep on the intended imports).

-- blueprint.tex cf:tate-les-lc-surj (level SES `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`)
-- blueprint.tex cf:flexibility (varprojlim exactness / `R¹lim = 0` on compact groups)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The functorial norm-limit map -/

/-- **The `f`-induced additive map on norm limits.**  A morphism of discrete
`G`-modules `f : A ⟶ B` induces, levelwise, the layer coefficient map
`fixedRepMap A B f U : A^U → B^U`; since `f` is `G`-equivariant these commute with
the norm transitions `N_{U/V}` (`fixedRepMap_layerNormTransition`), so they
assemble into an additive map of the norm inverse limits
`layerNormLimit A →+ layerNormLimit B`. -/
-- blueprint.tex cf:tate-les-lc(i) (functoriality of `varprojlim_U C^U` in `C`)
noncomputable def layerNormLimitMap (A B : Rep k G) (f : A ⟶ B) :
    layerNormLimit A →+ layerNormLimit B where
  toFun x :=
    ⟨fun U => (fixedRepMap A B f (OrderDual.ofDual U).toSubgroup).hom (x.val U), by
      rw [layerNormLimit, mem_AddInvLim]
      intro i j h
      apply Subtype.ext
      have hcoh : (layerNormTransition (OrderDual.ofDual_le_ofDual.mpr h)) (x.val j)
          = x.val i := x.property h
      -- `hcoh : N_{U/V}(x_j) = x_i`
      rw [← hcoh, LinearMap.toAddMonoidHom_coe]
      exact (fixedRepMap_layerNormTransition A B f
        (OrderDual.ofDual_le_ofDual.mpr h) (x.val j)).symm⟩
  map_zero' := by
    apply Subtype.ext
    funext U
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero]
  map_add' x y := by
    apply Subtype.ext
    funext U
    simp only [AddMemClass.coe_add, Pi.add_apply, map_add]

@[simp]
theorem layerNormLimitMap_coe (A B : Rep k G) (f : A ⟶ B) (x : layerNormLimit A)
    (U : (OpenNormalSubgroup G)ᵒᵈ) :
    ((layerNormLimitMap A B f x).val U)
      = (fixedRepMap A B f (OrderDual.ofDual U).toSubgroup).hom (x.val U) :=
  rfl

/-- **The `k`-linear refinement of `layerNormLimitMap`.**  Over the `Submodule k`
carrier `layerNormLimitSub` (defeq to `layerNormLimit`), the `f`-induced map is
`k`-linear: levelwise it is the `k`-linear layer coefficient map `fixedRepMap`. -/
-- blueprint.tex cf:tate-les-lc(i) (functoriality of `varprojlim_U C^U`, `k`-linear)
noncomputable def layerNormLimitMapLinear (A B : Rep k G) (f : A ⟶ B) :
    layerNormLimitSub A →ₗ[k] layerNormLimitSub B where
  toFun x := layerNormLimitMap A B f x
  map_add' x y := (layerNormLimitMap A B f).map_add x y
  map_smul' r x := by
    apply Subtype.ext
    funext U
    exact map_smul (fixedRepMap A B f (OrderDual.ofDual U).toSubgroup).hom r (x.val U)

@[simp]
theorem layerNormLimitMapLinear_coe (A B : Rep k G) (f : A ⟶ B) (x : layerNormLimitSub A) :
    ((layerNormLimitMapLinear A B f x : layerNormLimitSub B)
        : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
            Rep.quotientToInvariants B (OrderDual.ofDual U).toSubgroup)
      = (layerNormLimitMap A B f x : layerNormLimit B) :=
  rfl

/-- **Functoriality: identity.** -/
theorem layerNormLimitMap_id (A : Rep k G) :
    layerNormLimitMap A A (𝟙 A) = AddMonoidHom.id _ := by
  ext x U
  rw [layerNormLimitMap_coe, fixedRepMap_id, AddMonoidHom.id_apply]
  simp

/-- **Functoriality: composition.** -/
theorem layerNormLimitMap_comp (A B C : Rep k G) (f : A ⟶ B) (g : B ⟶ C) :
    layerNormLimitMap A C (f ≫ g)
      = (layerNormLimitMap B C g).comp (layerNormLimitMap A B f) := by
  ext x U
  rw [AddMonoidHom.comp_apply, layerNormLimitMap_coe, layerNormLimitMap_coe,
    layerNormLimitMap_coe, fixedRepMap_comp]
  simp

/-- **Compatibility with the top-component projection `layerNormLimitToUniversal`.**
On underlying values, the top (`⊤`) component of `layerNormLimitMap A B f x` is
`f.hom` applied to the top component of `x`. -/
-- blueprint.tex cf:universal-norms-lc (naturality of `varprojlim_U C^U → N_G C`)
theorem layerNormLimitToUniversal_naturality (A B : Rep k G) (f : A ⟶ B)
    (x : layerNormLimit A) :
    ((layerNormLimitToUniversal B (layerNormLimitMap A B f x) : universalNorms B) : B)
      = f.hom ((layerNormLimitToUniversal A x : universalNorms A) : A) := by
  rw [layerNormLimitToUniversal_coe, layerNormLimitToUniversal_coe, layerNormLimitMap_coe]
  exact fixedRepMap_val A B f
    (OrderDual.ofDual (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))) _

/-! ## Surjectivity and exactness (deferred to compact varprojlim-exactness)

The following two statements are the genuine `R¹lim = 0` content.  Their proofs
package the child-(a) level SES `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`
(`unSurjColumn_shortExact_levelInput` + `unLevelSESTopology`) as a termwise-compact
cofiltered short complex of `ModuleCat` over `(OpenNormalSubgroup G)ᵒᵈ`, apply
`limMap_surjective_of_compact` / `shortComplex_limit_exact_of_compact`, and
transport the categorical `limit`-level results onto the `AddInvLim`-based
`layerNormLimit` and the `i`/`j`-induced `layerNormLimitMap`s above.  This is a
distinct, self-contained theory chunk (the categorical-limit ↔ `AddInvLim`
transport), split off into follow-up proof tasks. -/

variable {A' A A'' : Rep.{u} k G} {i : A' ⟶ A} {j : A ⟶ A''}

/-- **Surjectivity of the `j`-induced norm-limit map.**  Given the faithful level
surjectivity hypothesis `UNSurjHyp A A'' j` and the level-compact/continuity data,
the map `layerNormLimit A → layerNormLimit A''` induced by `j` is surjective.
This is `limMap_surjective_of_compact` applied to the child-(a) level SES. -/
-- blueprint.tex cf:tate-les-lc-surj (`varprojlim` surjectivity `\UN A ↠ \UN A''`)
theorem layerNormLimitMap_surjective
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hUN : UNSurjHyp A A'' j) :
    Function.Surjective (layerNormLimitMap A A'' j) := by
  -- The direct compact-fibre König argument (`normSurjFibreFunctor`) supplies a
  -- coherent `j`-preimage; unfolding `layerNormLimitMap_coe` finishes.  The continuity
  -- datum `hi` of the statement is not consumed by this route.
  have _ := hi
  intro z
  obtain ⟨x, hx⟩ := exists_layerNormLimit_j_preimage A A'' j hj hUN z
  refine ⟨x, ?_⟩
  apply Subtype.ext
  funext U
  rw [layerNormLimitMap_coe]
  exact hx U

/-- **Exactness at the middle of the norm-limit sequence.**  Under the same data,
the kernel of the `j`-induced map equals the range of the `i`-induced map:
`layerNormLimit A' → layerNormLimit A → layerNormLimit A''` is exact at the middle.
This is `shortComplex_limit_exact_of_compact` applied to the child-(a) level SES.

**Statement correction (STATEMENT-CORRECTION task ...-2-1-1-4).**  The previous
scaffold, with only `hA'/hA/hA''/hi/hj/hUN`, was *refuted*: for `G` trivial,
`A' = A = A'' = k`, `i = j = 𝟙`, the maps are the identity on
`layerNormLimit k ≅ k ≠ 0`, so `𝟙 x = 0 ↔ ∃ y, 𝟙 y = x` fails at any `x ≠ 0`.
The iff is only true (and only faithful to blueprint `cf:flexibility`, exactness
at the middle of the varprojlim of the genuine level SES
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`) once the sequence is a complex and is
levelwise exact at the middle.  We therefore add:

* `hij : i ≫ j = 0` — the sequence `A' →ⁱ A →ʲ A''` is a complex; and
* `hmid` — for every open normal `U`, the PLAIN fixed-point sequence
  `A'^U →[fixedRepMap i] A^U →[fixedRepMap j] A''^U` is exact at the middle
  (`Function.Exact` of the layer coefficient maps `fixedRepMap`, i.e.
  `range (fixedRepMap i) = ker (fixedRepMap j)` on `A^U`).

  **Route-B re-architecture (task ...-deltavanish-routeB-fixedpointmid).**  This
  input was previously stated as `\UN`-layer exactness (`unNormImageMap`), a
  genuine per-layer divisibility/Mittag–Leffler statement that consumes
  middle-`A` `hdiv` and is refuted by the `C₂/𝔽₂` char-2 counter-model.  The
  proof (`normImageFibre_nonempty`) only ever needs a plain `A'^U`-preimage of a
  `j`-killed `A^U`-vector — i.e. plain fixed-point-tower exactness, which is
  `hdiv`-FREE (left-exactness of the invariants functor applied to the exact
  `0 → A' → A → A''`).  Weakening `hmid` to this plain input strengthens the
  theorem and confines all `hdiv` content to the norm-kernel lift
  `exists_normKerLimit_lift_of_substrate`. -/
-- blueprint.tex cf:flexibility (`ker(j-induced) = range(i-induced)` on the norm limits)
theorem layerNormLimitMap_exact
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hUN : UNSurjHyp A A'' j) (hij : i ≫ j = 0)
    (hmid : ∀ U : OpenNormalSubgroup G,
      Function.Exact (fixedRepMap A' A i U.toSubgroup).hom
        (fixedRepMap A A'' j U.toSubgroup).hom)
    (x : layerNormLimit A) :
    layerNormLimitMap A A'' j x = 0 ↔
      ∃ y : layerNormLimit A', layerNormLimitMap A' A i y = x := by
  -- The data `hj` and `hUN` of the statement are not consumed by the fibre route below.
  have _ := hj
  have _ := hUN
  constructor
  · -- `⇒`: `N(j)` kills `x` levelwise, so each `x_U ∈ ker(N_U j) = range(N_U i)`
    -- (`hmid`); the compact-fibre König argument reassembles the preimages into a
    -- coherent family `y` with `N(i) y = x`.
    intro h0
    have hlevel : ∀ U : OpenNormalSubgroup G,
        (fixedRepMap A A'' j U.toSubgroup).hom (normLimitForward A x U) = 0 := by
      intro U
      have hc := congrArg (fun z : layerNormLimit A'' => z.val (OrderDual.toDual U)) h0
      dsimp only at hc
      rw [layerNormLimitMap_coe] at hc
      simp only [OrderDual.ofDual_toDual, ZeroMemClass.coe_zero, Pi.zero_apply] at hc
      exact hc
    obtain ⟨y, hy⟩ := exists_layerNormLimit_i_preimage_of_fibre_nonempty A' A i hi x
      (fun U => normImageFibre_nonempty A' A A'' i j hmid x hlevel U)
    refine ⟨y, ?_⟩
    apply Subtype.ext
    funext U
    rw [layerNormLimitMap_coe]
    exact hy U
  · -- `⇐`: if `x = N(i) y` then `N(j) x = N(i ≫ j) y = N(0) y = 0` (`hij`).
    rintro ⟨y, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← layerNormLimitMap_comp, hij]
    apply Subtype.ext
    funext U
    rw [layerNormLimitMap_coe]
    apply Subtype.ext
    rw [fixedRepMap_val]
    simp [Rep.zero_hom, ZeroMemClass.coe_zero]

/-- **Injectivity of the `i`-induced norm-limit map.**  If `i` is a monomorphism of
`G`-modules then the induced map on norm limits is injective (levelwise `fixedRepMap i`
is injective, and coherent families are equal iff equal levelwise). -/
-- blueprint.tex cf:tate-les-lc(i) (`i` injective on the norm limits)
theorem layerNormLimitMap_injective (hmono : Mono i) :
    Function.Injective (layerNormLimitMap A' A i) := by
  -- `Mono i` in `Rep k G` is injectivity on underlying modules (`Rep.mono_iff_injective`).
  have hi : Function.Injective i.hom := (Rep.mono_iff_injective i).mp hmono
  intro x y hxy
  apply Subtype.ext
  funext U
  -- Levelwise images of `x` and `y` under `fixedRepMap i` coincide (from `hxy`).
  have hlevel : (fixedRepMap A' A i (OrderDual.ofDual U).toSubgroup).hom (x.val U)
      = (fixedRepMap A' A i (OrderDual.ofDual U).toSubgroup).hom (y.val U) := by
    have := congrArg (fun z : layerNormLimit A => z.val U) hxy
    dsimp only at this
    rwa [layerNormLimitMap_coe, layerNormLimitMap_coe] at this
  -- `fixedRepMap i` is injective on underlying elements (its value is `i.hom` restricted).
  apply Subtype.ext
  apply hi
  have hx := fixedRepMap_val A' A i (OrderDual.ofDual U) (x.val U)
  have hy := fixedRepMap_val A' A i (OrderDual.ofDual U) (y.val U)
  rw [← hx, ← hy]
  exact congrArg (fun z : Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup =>
      (z : A)) hlevel

end ClassFieldTheory
