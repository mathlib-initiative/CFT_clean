/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransitionNormColumnDeltaMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESQuotZeroInput


/-!
# Q1(c2b): the degree-`0` residual induced map `i∗` (residual Tate LES read-off
superseded by the universal-norm-limit reformulation)

Task
`…-elbridge-2-1-1-2-3-1-1-1-1-1-steering-3-1-2-1-2-3-2-2` (Q1 piece (c2),
exactness half).  This module originally supplied the **residual** (`Γ = U/V`)
Tate LES exactness read-off `image(δ) = ker(i∗)` at `Ĥ⁰(Γ,(A')^V)`, with `δ` the
residual raw-layer connecting map.

## Carrier correction — the residual read-off is REMOVED

The residual raw-layer connecting map was **refuted** (parent
`q1c-residual-snakelift-refuted-reformulate-over-un`; countermodel on `G = ℤ_p`,
`k = ℤ/p`, trivial modules, `j = 0`).  `TransitionNormColumnDeltaMap.lean` has
been re-carried (`q1c-residual-snakelift-refuted-reformulate-over-un-1`) so that
`δ = transitionDelta` now lives over the **universal-norm limit**

    δ : Ĥ⁻¹(G,A'') = ↥(negOneLimitSub A'') ⧸ (augLimitSub A'')…
          →ₗ[k] Ĥ⁰(G,A') = ↥(tateZeroLimitSub A'),

with a **whole-group** degree-`0` codomain `↥(tateZeroLimitSub A')`, NOT the
residual quotient `(A')^U / N_{U/V}(A')^V`.  Consequently the residual read-off
theorems `transitionDelta_range_eq_iStar_ker`, `transitionDelta_iStar_exact`,
`transitionMk_mem_delta_range_of_normTransition` and
`transitionMk_mem_delta_range_of_universalNorm` — which consumed the refuted
residual `δ` and the residual `i∗` — are **DELETED**.  The LIMIT-level exactness
read-off `image(δ) = ker(i∗)` at `Ĥ⁰(G,A')` (with a whole-group degree-`0`
`i∗ : tateZeroLimitSub A' → tateZeroLimitSub A`, which does not yet exist) is
deferred to the follow-up task
`q1c-residual-snakelift-refuted-reformulate-over-un-1-1`.

## What survives here

Only the **residual degree-`0` induced map** `i∗ = transitionIStar` and its
supporting naturality lemma `transitionNormImage_le_comap_fixedRepMap`
(`i(N_{U/V}(A')^V) ⊆ N_{U/V}A^V`), together with
`transitionIStar_mk_eq_zero_of_normTransition` (`[z] ∈ ker(i∗)` from the
exactness lift `i(z) = N_{U/V}(a₀)`).  These are self-contained, `δ`-free, and
remain faithful degree-`0` building blocks on the residual Tate quotients.

## Reuse / firewall

Imports only `TransitionNormColumnDeltaMap`, which its header certifies is
transitively clean of the seven forbidden negative-descent modules.  The
naturality of `i`/`j` w.r.t. the partial norm is the already-landed
`fixedRepMap_layerNormTransition`.  No new norm machinery is introduced.

-- blueprint.tex cf:tate-les-lc(i) (degree-`0` residual induced map `i∗`)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A' A A'' : Rep.{u} k G} (i : A' ⟶ A) (j : A ⟶ A'')

/-- The partial norm image `transitionNormImage A' h = N_{U/V}(A')^V` is carried
by the coefficient map `i : A' ⟶ A` into `transitionNormImage A h = N_{U/V}A^V`,
because `i` is natural w.r.t. the partial norm `N_{U/V}`
(`fixedRepMap_layerNormTransition`).  Hence `i` descends to the residual Tate
quotients. -/
-- blueprint.tex cf:tate-les-lc(i) (`i(N_{U/V}(A')^V) ⊆ N_{U/V}A^V`)
theorem transitionNormImage_le_comap_fixedRepMap (i : A' ⟶ A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    transitionNormImage A' h ≤
      (transitionNormImage A h).comap
        (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap := by
  intro z hz
  obtain ⟨c, rfl⟩ := (mem_transitionNormImage h).mp hz
  rw [Submodule.mem_comap, mem_transitionNormImage]
  exact ⟨(fixedRepMap A' A i V.toSubgroup).hom c,
    Subtype.ext (fixedRepMap_layerNormTransition A' A i h c).symm⟩

/-- **The degree-`0` induced map** `i∗ : Ĥ⁰(Γ,(A')^V) → Ĥ⁰(Γ,A^V)`
(`Γ = U/V`), as a `k`-linear map on the underlying residual Tate quotient
carriers `(A')^U/N_{U/V}(A')^V → A^U/N_{U/V}A^V`, induced by the layer
coefficient map `i : (A')^U → A^U` (`fixedRepMap A' A i U`).  Well-defined by
`transitionNormImage_le_comap_fixedRepMap` (naturality of `i` w.r.t.
`N_{U/V}`). -/
-- blueprint.tex cf:tate-les-lc(i) (degree-`0` map `i∗` on the residual Tate groups)
noncomputable def transitionIStar (i : A' ⟶ A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (Rep.quotientToInvariants A' U.toSubgroup ⧸ transitionNormImage A' h) →ₗ[k]
      (Rep.quotientToInvariants A U.toSubgroup ⧸ transitionNormImage A h) :=
  Submodule.mapQ (transitionNormImage A' h) (transitionNormImage A h)
    (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap
    (transitionNormImage_le_comap_fixedRepMap i h)

@[simp] theorem transitionIStar_mk (i : A' ⟶ A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) (z : Rep.quotientToInvariants A' U.toSubgroup) :
    transitionIStar i h (Submodule.Quotient.mk z)
      = Submodule.Quotient.mk ((fixedRepMap A' A i U.toSubgroup).hom z) :=
  rfl

/-- **Crux positioning, part 1 (strictly weaker than the crux): `[z] ∈ ker(i∗)`.**

Under the crux data `i(z) = N_{U/V}(a₀)` (`hzi`) the residual class `[z]` in
`Ĥ⁰(Γ,(A')^V) = (A')^U / N_{U/V}(A')^V` lands in `ker(i∗)`, because its `i`-image
`i(z) = N_{U/V}(a₀)` is *literally* a norm transition from `A^V`, hence
`[i(z)] = 0` in `Ĥ⁰(Γ,A^V)`.

This is a genuine building block for the open crux
`exists_fixedRep_A'_normTransition_eq` (task `…-steering-3-1-2-1`), NOT a wrapper:
the crux is `[z] = 0` (`z ∈ N_{U/V}(A')^V`, via
`transitionNormQuot_mk_eq_zero_iff_mem`), which is *strictly stronger* than the
membership `[z] ∈ ker(i∗)` proved here (`ker(i∗) ⊋ {0}` in general — its size is
exactly `image(δ)`).  It needs only `hzi`, none of the compactness/surjectivity
hypotheses.  `hdiv`-free. -/
-- blueprint.tex cf:tate-les-lc(i) (`[z] ∈ ker(i∗)` from the exactness lift `i(z)=N_{U/V}(a₀)`)
theorem transitionIStar_mk_eq_zero_of_normTransition (i : A' ⟶ A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (a₀ : Rep.quotientToInvariants A V.toSubgroup) (z : Rep.quotientToInvariants A' U.toSubgroup)
    (hzi : (fixedRepMap A' A i U.toSubgroup).hom z
        = layerNormTransition (A := A) h a₀) :
    transitionIStar i h (Submodule.Quotient.mk z) = 0 := by
  rw [transitionIStar_mk, hzi, Submodule.Quotient.mk_eq_zero]
  exact (mem_transitionNormImage h).mpr ⟨a₀, rfl⟩

/-! ## The whole-group degree-`0` induced map `i∗` over the universal-norm limit

The reformulated connecting map `δ = transitionDelta` lands in the whole-group
degree-`0` limit carrier `↥(tateZeroLimitSub A')`, so the LIMIT-level exactness
read-off `image(δ) = ker(i∗)` needs a whole-group degree-`0` induced map
`i∗ : ↥(tateZeroLimitSub A') → ↥(tateZeroLimitSub A)`.  It is the `k`-linear map
`[a₀] ↦ [i(a₀)]` on `(A')^G / N_G A' → A^G / N_G A`, realised concretely on the
coherent Tate limit families by applying the finite-layer coefficient map
`layerTateZeroCoeffMap` (induced by `coeffInvariantsMapG i = i^G`) at every layer.
Well-definedness (`i(N_G A') ⊆ N_G A`) is baked into `layerTateZeroCoeffMap`, and
coherence across the tower is `layerTateZeroCoeffMap_naturality`. -/

/-- **The whole-group degree-`0` induced map** `i∗ : Ĥ⁰(G,A') → Ĥ⁰(G,A)`, as a
`k`-linear map on the degree-`0` universal-norm limit carriers
`↥(tateZeroLimitSub A') → ↥(tateZeroLimitSub A)` (`(A')^G/N_G A' → A^G/N_G A`).
Acts layerwise by the finite-layer coefficient map `layerTateZeroCoeffMap A' A i`
(the descent of `coeffInvariantsMapG i = i^G` to the finite Tate quotients);
coherence of the image family is `layerTateZeroCoeffMap_naturality`. -/
-- blueprint.tex cf:tate-les-lc(i) (whole-group degree-`0` induced map `i∗` on `Ĥ⁰`)
noncomputable def tateZeroLimitIStar (i : A' ⟶ A) :
    ↥(tateZeroLimitSub A') →ₗ[k] ↥(tateZeroLimitSub A) where
  toFun x :=
    ⟨fun U => layerTateZeroCoeffMap A' A i (OrderDual.ofDual U) (x.val U), by
      rw [mem_tateZeroLimitSub]
      intro p q h
      have hx := mem_AddInvLim.mp ((mem_tateZeroLimitSub A').mp x.property) h
      rw [LinearMap.toAddMonoidHom_coe] at hx ⊢
      have hnat := congrArg (fun m => m (x.val q))
        (layerTateZeroCoeffMap_naturality A' A i (OrderDual.ofDual_le_ofDual.mpr h))
      simp only [LinearMap.comp_apply] at hnat
      -- hnat : coeffMap_p (tateZeroTransition_A' (x_q)) = tateZeroTransition_A (coeffMap_q (x_q))
      -- goal : tateZeroTransition_A (coeffMap_q (x_q)) = coeffMap_p (x_p)
      rw [← hnat, hx]⟩
  map_add' x y := by
    apply Subtype.ext; funext U
    exact map_add (layerTateZeroCoeffMap A' A i (OrderDual.ofDual U)) (x.val U) (y.val U)
  map_smul' r x := by
    apply Subtype.ext; funext U
    exact map_smul (layerTateZeroCoeffMap A' A i (OrderDual.ofDual U)) r (x.val U)

/-- `i∗` acts componentwise by the finite-layer coefficient map `layerTateZeroCoeffMap`. -/
theorem tateZeroLimitIStar_val_apply (i : A' ⟶ A) (x : ↥(tateZeroLimitSub A'))
    (U : (OpenNormalSubgroup G)ᵒᵈ) :
    (tateZeroLimitIStar i x).val U = layerTateZeroCoeffMap A' A i (OrderDual.ofDual U) (x.val U) :=
  rfl

/-- **Diagonal compatibility of `i∗`.**  On the constant/diagonal classes
`tateZeroDiagLinear A' c` (image of an invariant `c ∈ (A')^G`), the induced map
`i∗` is the diagonal of the invariants map `i^G = coeffInvariantsMapG i`:
`i∗ [c] = [i(c)]`. -/
-- blueprint.tex cf:tate-les-lc(i) (`i∗ ∘ diag = diag ∘ i^G`)
theorem tateZeroLimitIStar_tateZeroDiagLinear (i : A' ⟶ A) (c : invariants A'.ρ) :
    tateZeroLimitIStar i (tateZeroDiagLinear A' c)
      = tateZeroDiagLinear A (coeffInvariantsMapG A' A i c) := by
  apply Subtype.ext; funext U
  rw [tateZeroLimitIStar_val_apply, tateZeroDiagLinear_val_apply, tateZeroDiagLinear_val_apply,
    layerTateZeroCoeffMap_mk]

/-! ## The degree-`0` exactness read-off over the LIMIT carriers -/

/-- **The Tate LES composite `i∗ ∘ δ = 0`** at the degree-`0` end over the
universal-norm limit.  For a norm-kernel limit class `[x'']`, the snake recipe
gives `δ[x''] = [a₀]` with `i(a₀)` the norm-shift `∈ N_G A`, so
`i∗[a₀] = [i(a₀)] = 0` in `Ĥ⁰(G,A) = A^G/N_G A` (`tateZeroDiagLinear_ker`).
Consumes the snake lift-existence statement `transitionDelta_snakeLift_exists`. -/
-- blueprint.tex cf:tate-les-lc(i) (`image(δ) ⊆ ker(i∗)` at `Ĥ⁰(G,A')`)
theorem transitionDelta_iStar_comp_zero
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j) :
    (tateZeroLimitIStar i).comp
        (transitionDelta i j hA' hA hA'' hi hj hij hexact hmono hUN) = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨x'', rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, a₀, ha, ha₀⟩ :=
    transitionDelta_snakeLift_exists i j hA' hA hA'' hi hj hij hexact hmono hUN x''
  rw [LinearMap.comp_apply, LinearMap.zero_apply,
    transitionDelta_spec i j hA' hA hA'' hi hj hij hexact hmono hUN x'' a a₀ ha ha₀,
    tateZeroLimitIStar_tateZeroDiagLinear]
  -- `coeffInvariantsMapG i a₀ ∈ ker (tateZeroDiagLinear A) = N_G A`
  rw [← LinearMap.mem_ker, tateZeroDiagLinear_ker, Submodule.mem_comap,
    Submodule.subtype_apply, coeffInvariantsMapG_coe]
  change i.hom.toLinearMap ((a₀ : A')) ∈ universalNorms A
  rw [ha₀]
  exact SetLike.coe_mem _

/-- **`image(δ) ⊆ ker(i∗)`** at `Ĥ⁰(G,A')`, submodule form. -/
-- blueprint.tex cf:tate-les-lc(i) (`image(δ) ⊆ ker(i∗)`)
theorem transitionDelta_range_le_iStar_ker
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j) :
    LinearMap.range (transitionDelta i j hA' hA hA'' hi hj hij hexact hmono hUN)
      ≤ LinearMap.ker (tateZeroLimitIStar i) :=
  LinearMap.range_le_ker_iff.mpr
    (transitionDelta_iStar_comp_zero i j hA' hA hA'' hi hj hij hexact hmono hUN)

/-- **The `j`-image of a norm family killed at the top is a norm-kernel family.**
If the top component of a coherent norm family `aL ∈ varprojlim_{U,N} A^U` is killed by
`j`, then every levelwise image `j(aL_U)` lies in `normKer A'' U`: by naturality of the
layer norm, `N_{G/U}(j aL_U) = j(N_{G/U} aL_U) = j(top aL) = 0`. -/
-- blueprint.tex cf:tate-les-lc(i) (the `j`-image of a norm family lands in `Ĥ⁻¹`)
theorem fixedRepMap_layerNormLimit_mem_normKer (aL : layerNormLimit A)
    (htop : j.hom ((aL.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G)) :
      Rep.quotientToInvariants A (OrderDual.ofDual
        (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))).toSubgroup) : A) = 0)
    (U : (OpenNormalSubgroup G)ᵒᵈ) :
    (fixedRepMap A A'' j (OrderDual.ofDual U).toSubgroup).hom (aL.val U)
      ∈ normKer A'' (OrderDual.ofDual U) := by
  set V : OpenNormalSubgroup G := OrderDual.ofDual U with hV
  -- membership in `normKer = ker layerNorm`; suffices the underlying value is `0`.
  rw [normKer, LinearMap.mem_ker]
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  -- `N_{G/V}(j aL_U) = j(N_{G/V} aL_U)`: `N_{G/V}` is natural in the coefficient
  -- module (`hom_norm_apply` / `fixedRepMap_val`).
  have hcommute : ((layerNorm A'' V
          ((fixedRepMap A A'' j V.toSubgroup).hom (aL.val U)) :
            Rep.quotientToInvariants A'' V.toSubgroup) : A'')
      = j.hom ((layerNorm A V (aL.val U) : Rep.quotientToInvariants A V.toSubgroup) : A) := by
    have h := hom_norm_apply (fixedRepMap A A'' j V.toSubgroup) (aL.val U)
    have hval := congrArg (fun z : Rep.quotientToInvariants A'' V.toSubgroup => (z : A'')) h
    rw [fixedRepMap_val] at hval
    exact hval.symm
  rw [hcommute]
  -- `N_{G/V}(aL_U) = (top of aL)`, via coherence + `layerNormTransition_top_coe`.
  have hle : V ≤ (topOpenNormal : OpenNormalSubgroup G) := fun g _ => Subgroup.mem_top g
  have hcoh := (mem_layerNormLimit (A := A)).mp aL.property (OrderDual.toDual_le.mpr hle :
    OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G) ≤ U)
  rw [← layerNormTransition_top_coe A V hle (aL.val U)]
  exact (congrArg (fun z => j.hom (Subtype.val z)) hcoh).trans htop

-- Long proof (≈50 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: five steps of the reverse snake (surjectivity onto `Ĥ⁰`,
--   `i(a₀) ∈ N_G A`, lift to a norm family, its `j`-image is in `Ĥ⁻¹`, the snake spec).
-- * General lemma to extract, or a construction to fix?  Done: the levelwise norm-kernel
--   computation (step 4, ≈30 lines) is `fixedRepMap_layerNormLimit_mem_normKer`.
-- * Strategy suboptimal or circular?  No; it is the blueprint's diagram chase, consuming the
--   already-proved `universalNorms_limit_surjective` and `transitionDelta_spec`.
/-- **`ker(i∗) ⊆ image(δ)`** at `Ĥ⁰(G,A')` — the substantive reverse snake.

Given `y ∈ ker(i∗)`, write `y = [a₀]` (`tateZeroDiagLinear A'` surjective by
`hA'`); then `i∗ y = [i(a₀)] = 0` puts `i(a₀) ∈ N_G A = universalNorms A`, i.e.
`i(a₀) = layerNormLimitToUniversal A a` for some coherent norm-family
`a ∈ layerNormLimit A` (surjectivity of `layerNormLimitToUniversal`).  Its
`j`-image `x'' := layerNormLimitMap A A'' j a` is a **norm-kernel** limit family
(top component `j(i(a₀)) = (i≫j)(a₀) = 0`, and every layer lands in `normKer`),
so `x'' ∈ negOneLimit A''` and the snake spec gives
`δ[x''] = [a₀] = y`.

The genuinely analytic content — surjectivity of `layerNormLimitToUniversal`
onto `N_G A`, and that the `j`-image lands in `negOneLimit A''` — is deferred to
the follow-up leaf `…-1-1-1`; consumes it as a statement. -/
-- blueprint.tex cf:tate-les-lc(i) (`ker(i∗) ⊆ image(δ)`, reverse snake)
theorem iStar_ker_le_transitionDelta_range
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j) :
    LinearMap.ker (tateZeroLimitIStar i)
      ≤ LinearMap.range (transitionDelta i j hA' hA hA'' hi hj hij hexact hmono hUN) := by
  classical
  intro y hy
  rw [LinearMap.mem_ker] at hy
  -- (1) `y = [a₀]` for an invariant `a₀ ∈ (A')^G` (`tateZeroDiagLinear A'` surjective).
  obtain ⟨a₀, rfl⟩ := tateZeroDiagLinear_surjective A' hA' y
  -- (2) `i∗ y = [i(a₀)] = 0` puts `i(a₀) ∈ N_G A = universalNorms A`.
  rw [tateZeroLimitIStar_tateZeroDiagLinear] at hy
  have hmem : i.hom.toLinearMap ((a₀ : A')) ∈ universalNorms A := by
    have hk : coeffInvariantsMapG A' A i a₀ ∈ LinearMap.ker (tateZeroDiagLinear A) :=
      LinearMap.mem_ker.mpr hy
    rw [tateZeroDiagLinear_ker, Submodule.mem_comap, Submodule.subtype_apply,
      coeffInvariantsMapG_coe] at hk
    exact hk
  -- (3) surjectivity of `layerNormLimitToUniversal A` onto `N_G A`: get a coherent
  -- norm-family `aL` with top component `i(a₀)`.
  obtain ⟨aL, haL⟩ := universalNorms_limit_surjective (A := A) hA
    (⟨i.hom.toLinearMap ((a₀ : A')), hmem⟩ : universalNorms A)
  set a : ↥(layerNormLimitSub A) := ⟨aL.val, (mem_layerNormLimitSub (A := A)).mpr aL.property⟩ with
      ha_def
  -- the norm-shift value: `(top of a) = i(a₀)`.
  have htopval : ((layerNormLimitToUniversalLinear A a : universalNorms A) : A)
      = i.hom.toLinearMap ((a₀ : A')) := by
    rw [layerNormLimitToUniversalLinear_apply]
    exact congrArg Subtype.val haL
  -- the top dual index `⊤ = G`.
  set Ut : (OpenNormalSubgroup G)ᵒᵈ :=
    OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G) with hUt
  -- the top component of `aL` (underlying value in `A`) equals `i(a₀)`.
  have haLtop : ((aL.val Ut : Rep.quotientToInvariants A (OrderDual.ofDual Ut).toSubgroup) : A)
      = i.hom.toLinearMap ((a₀ : A')) := by
    exact (layerNormLimitToUniversal_coe A aL).symm.trans (congrArg Subtype.val haL)
  -- (4) the `j`-image family `x'' := j∘aL` lands in `negOneLimit A''`.
  set fam : ↥(layerNormLimitSub A'') := layerNormLimitMapLinear A A'' j a with hfam
  have hxmem : (fam : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A'' (OrderDual.ofDual U).toSubgroup) ∈ negOneLimit A'' := by
    refine ⟨fam.property, fun U => ?_⟩
    rw [hfam, layerNormLimitMapLinear_coe, layerNormLimitMap_coe]
    refine fixedRepMap_layerNormLimit_mem_normKer j aL ((congrArg j.hom haLtop).trans ?_) U
    -- `j(i(a₀)) = (i ≫ j)(a₀) = 0`.
    have h := congrArg (fun f : A' ⟶ A'' => f.hom ((a₀ : A') : A')) hij
    simpa [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] using h
  set x'' : ↥(negOneLimitSub A'') := ⟨fam.val, hxmem⟩ with hx''
  -- (5) the snake spec `transitionDelta_spec` gives `δ[x''] = [a₀] = y`.
  refine ⟨Submodule.Quotient.mk x'', ?_⟩
  have ha : (layerNormLimitMapLinear A A'' j a).val = x''.val := rfl
  have ha₀ : i.hom.toLinearMap ((a₀ : A'))
      = ((layerNormLimitToUniversalLinear A a : universalNorms A) : A) := htopval.symm
  rw [transitionDelta_spec i j hA' hA hA'' hi hj hij hexact hmono hUN x'' a a₀ ha ha₀]

/-- **Tate LES exactness read-off at the degree-`0` end over the universal-norm
limit:** `image(δ) = ker(i∗)` at `Ĥ⁰(G,A') = ↥(tateZeroLimitSub A')`, for the
four-term sequence `Ĥ⁻¹(G,A'') --δ--> Ĥ⁰(G,A') --i∗--> Ĥ⁰(G,A)`. -/
-- blueprint.tex cf:tate-les-lc(i) (`image(δ) = ker(i∗)` at `Ĥ⁰(G,A')`)
theorem transitionDelta_range_eq_iStar_ker
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j) :
    LinearMap.range (transitionDelta i j hA' hA hA'' hi hj hij hexact hmono hUN)
      = LinearMap.ker (tateZeroLimitIStar i) :=
  le_antisymm
    (transitionDelta_range_le_iStar_ker i j hA' hA hA'' hi hj hij hexact hmono hUN)
    (iStar_ker_le_transitionDelta_range i j hA' hA hA'' hi hj hij hexact hmono hUN)

/-- **`Function.Exact` form of the degree-`0` Tate LES exactness** over the
universal-norm limit: `Ĥ⁻¹(G,A'') --δ--> Ĥ⁰(G,A') --i∗--> Ĥ⁰(G,A)` is exact at
`Ĥ⁰(G,A')`. -/
-- blueprint.tex cf:tate-les-lc(i) (exactness at `Ĥ⁰(G,A')`, `Function.Exact` form)
theorem transitionDelta_iStar_exact
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j) :
    Function.Exact (transitionDelta i j hA' hA hA'' hi hj hij hexact hmono hUN)
      (tateZeroLimitIStar i) :=
  LinearMap.exact_iff.mpr
    (transitionDelta_range_eq_iStar_ker i j hA' hA hA'' hi hj hij hexact hmono hUN).symm

end ClassFieldTheory
