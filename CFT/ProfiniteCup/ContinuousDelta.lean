/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.LongExactSequence
import CFT.ProfiniteCohomology.ContinuousCochain
import CFT.ProfiniteCohomology.FiniteLayers

/-!
# Part 8: the continuous-cochain description of the connecting map

For a profinite group `G` and a short exact sequence
`0 → M' →i M →π M'' → 0` of **discrete** `G`-modules, the connecting map
`δ : Hⁿ(G, M'') → Hⁿ⁺¹(G, M')` of the long exact sequence
(`groupCohomology.δ`, `foundations:les`) is described entirely on
*continuous* cochains, with **no** use of exactness of the `U`-invariant
sequences (`(-)^U` is only left-exact):

* **(a)** every continuous cochain `z'' ∈ Cⁿ(G, M'')` admits a *continuous*
  set-theoretic lift `z ∈ Cⁿ(G, M)` with `π ∘ z = z''`
  (`profinite-cup:cts-delta` (a)); and
* **(b)** for a continuous cocycle `z''` and any continuous lift `z`, the
  coboundary `∂z` takes values in `i(M') ≅ M'`, is a continuous cocycle, and
  `δ [z''] = [i⁻¹ ∂z]` in `Hⁿ⁺¹(G, M')` (`profinite-cup:cts-delta` (b)).

This is the profinite/continuous refinement of the all-degree discrete
representative interface `CFT.Foundations.exists_δ_cochain_repr`: the cochains
`z` and `x` produced there can be taken continuous, and the class identity is
the same. The continuous cochain objects `Cⁿ(G, -)`, `∂`, `Zⁿ(G, -)` are the
ones built in Part 7 (`CFT.ProfiniteCohomology.contCochain*`,
`profinite-cohom:colim`).

## Reuse

`δ` is `groupCohomology.δ` (`foundations:les`); the cochain-representative
bookkeeping (`π`, `cocyclesMk`,
`cocyclesMkOfCompEqD`) is Mathlib's `groupCohomology` API, exactly as used by
`exists_δ_cochain_repr`. The continuity constraints are membership in the Part 7
submodules `contCochainSubmodule`. We do **not** re-introduce a continuous
cochain complex here — Part 7 owns it.
-/

open CategoryTheory ShortComplex groupCohomology
open CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ProfiniteCup

universe u

/-- The intended unfolding point of `contCochainPost` (Part 7): postcomposition
by `f` on continuous cochains is, on underlying cochains, `f.hom ∘ -`.  This is
the `rfl`-API lemma consumers use instead of unfolding the `LinearMap.restrict`
wrapper `contCochainPost` (see `dashboard/definitions.json`). -/
private theorem contCochainPost_val {k G : Type u} [CommRing k] [Group G]
    [TopologicalSpace G] {M N : Rep k G} (f : M ⟶ N) (n : ℕ)
    (x : contCochainSubmodule M n) :
    (contCochainPost f n x).val = f.hom ∘ x.val :=
  rfl

/-- The intended unfolding point of `contCochainSubmodule` / `IsContinuousCochain`
(Part 7): membership in the submodule of continuous cochains *is* the existence
of an open normal `U` making the cochain `Uⁿ`-invariant with `U`-fixed values.
This is the `rfl`-API lemma consumers use instead of unfolding the two
definitions (see `dashboard/definitions.json`). -/
private theorem mem_contCochainSubmodule {k G : Type u} [CommRing k] [Group G]
    [TopologicalSpace G] {M : Rep k G} {n : ℕ} {f : (Fin n → G) → M} :
    f ∈ contCochainSubmodule M n ↔
      ∃ U : OpenNormalSubgroup G,
        (∀ σ u : Fin n → G, (∀ i, u i ∈ U) → f (σ * u) = f σ) ∧
        (∀ (σ : Fin n → G) (g : G), g ∈ U → M.ρ g (f σ) = f σ) :=
  Iff.rfl

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {X : ShortComplex (Rep k G)}

/-- **Continuous-cochain connecting map** (`profinite-cup:cts-delta`).

Let `G` be profinite, let `0 → M' →i M →π M'' → 0` (`X`) be a short exact
sequence of discrete `G`-modules, and let `δ` be the connecting map of the long
exact sequence of `foundations:les`. Then for every degree `n`:

* **(a)** every continuous `n`-cochain `z'' ∈ Cⁿ(G, M'')` has a continuous
  set-theoretic lift `z ∈ Cⁿ(G, M)` with `π ∘ z = z''`; and
* **(b)** for a continuous cocycle `z''` and any continuous lift `z` as in (a),
  there is a continuous `(n+1)`-cochain `x ∈ Cⁿ⁺¹(G, M')` with
  `i ∘ x = ∂ z` (so `∂ z` is valued in `i(M') ≅ M'` and is a continuous
  cocycle), and `δ [z''] = [x]` (` = [i⁻¹ ∂z]`) in `Hⁿ⁺¹(G, M')`.

This is the continuous refinement of `exists_δ_cochain_repr`; no exactness of
the `U`-invariant sequences is invoked (only that `π` is surjective on
continuous cochains, `profinite-cohom:contCochainPost_surjective`). -/
-- blueprint.tex profinite-cup:cts-delta (Continuous-cochain connecting map)
-- Long proof (≈58 lines, PORT_STANDARD rule 7).  Necessary? Yes: the statement is
-- a conjunction of two independent facts — (a) the continuous lift, (b) the `δ`
-- formula for an arbitrary continuous lift — and (b) is an element-level chase
-- (normalise the two spellings of the differential, push `∂z` into `i(M')`,
-- transport the continuity witness `U` through the mono, then apply `δ_apply`),
-- one `have` per step.  Lemma to extract / construction to fix? The reusable
-- pieces are already upstream: `contCochainPost_surjective` and
-- `contCoboundary_mem` (Part 7), `d_comp_cochain` and `groupCohomology.δ_apply`
-- (Foundations); the two remaining definitional steps are extracted above as the
-- `rfl`-API lemmas `contCochainPost_val` and `mem_contCochainSubmodule`, which
-- belong in Part 7 (follow-up task port-profinitecohomology-contcochain-api).
-- Strategy suboptimal or circular? No: the chase uses only surjectivity of `π`
-- on continuous cochains (no exactness of `(-)^U`), and nothing below is used to
-- prove `δ_apply`, so it is linear, not circular.
theorem cts_delta (hX : X.ShortExact)
    (_hM₁ : IsDiscrete X.X₁) (_hM₂ : IsDiscrete X.X₂) (_hM₃ : IsDiscrete X.X₃)
    {n : ℕ} (z'' : (Fin n → G) → X.X₃)
    (hz''cont : z'' ∈ contCochainSubmodule X.X₃ n) :
    -- (a) continuous lift
    (∃ z : (Fin n → G) → X.X₂, z ∈ contCochainSubmodule X.X₂ n ∧
        X.g.hom ∘ z = z'') ∧
    -- (b) δ on classes, computed via the coboundary of any continuous lift
    (∀ (hz'' : inhomogeneousCochains.d X.X₃ n z'' = 0)
        (z : (Fin n → G) → X.X₂) (_hzcont : z ∈ contCochainSubmodule X.X₂ n)
        (_hlift : X.g.hom ∘ z = z''),
        ∃ (x : (Fin (n + 1) → G) → X.X₁)
          (_hxcont : x ∈ contCochainSubmodule X.X₁ (n + 1))
          (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) z),
          groupCohomology.δ hX n (n + 1) rfl (π X.X₃ n (cocyclesMk z'' hz''))
            = π X.X₁ (n + 1) (cocyclesMkOfCompEqD hX hx)) := by
  classical
  -- The exact pair `f, g` after forgetting the `G`-action (used to invert `i` on
  -- pointwise ranges); `π = X.g` is surjective, `i = X.f` is injective.
  have hsurj : Function.Surjective X.g.hom := (Rep.epi_iff_surjective X.g).1 hX.epi_g
  have hfinj : Function.Injective X.f.hom := (Rep.mono_iff_injective X.f).1 hX.mono_f
  have hSE : (X.map (forget₂ (Rep k G) (ModuleCat k))).ShortExact := hX.map_of_exact _
  have hExact : Function.Exact X.f.hom X.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (S := X.map (forget₂ (Rep k G) (ModuleCat k)))).1 hSE.exact
  refine ⟨?_, ?_⟩
  · -- (a) continuous lift, via Part 7's surjectivity of `π` on continuous cochains.
    have hsurjL : Function.Surjective (X.g.hom.toLinearMap) := hsurj
    obtain ⟨zc, hzc⟩ := contCochainPost_surjective X.g hsurjL _hM₂ n ⟨z'', hz''cont⟩
    refine ⟨(zc : (Fin n → G) → X.X₂), zc.2, ?_⟩
    have hval := congrArg Subtype.val hzc
    rw [contCochainPost_val] at hval
    exact hval
  · -- (b) `δ` computed by the coboundary of any continuous lift.
    intro hz'' z hzcont hlift
    -- normalise the differential to the `d n (n+1)` form used in `δ_apply`.
    have hz''0 : (inhomogeneousCochains X.X₃).d n (n + 1) z'' = 0 := by
      rw [inhomogeneousCochains.d_def]; exact hz''
    -- `∂z` is a continuous `(n+1)`-cochain.
    have hddz : (inhomogeneousCochains.d X.X₂ n).hom z
        = (inhomogeneousCochains X.X₂).d n (n + 1) z := by
      rw [inhomogeneousCochains.d_def]
    have hdzcont : (inhomogeneousCochains X.X₂).d n (n + 1) z
        ∈ contCochainSubmodule X.X₂ (n + 1) := by
      have h := contCoboundary_mem X.X₂ n z hzcont
      rwa [hddz] at h
    obtain ⟨U, hcU, hvU⟩ := mem_contCochainSubmodule.1 hdzcont
    -- `g ∘ ∂z = ∂(g ∘ z) = ∂ z'' = 0`.
    have hgdz : X.g.hom ∘ (inhomogeneousCochains X.X₂).d n (n + 1) z = 0 := by
      have h := d_comp_cochain X.g z
      rw [hlift, hz''0] at h
      exact h.symm
    -- Invert the mono `i = f` on each (continuous) value of `∂z`.
    have hmem : ∀ c, (inhomogeneousCochains X.X₂).d n (n + 1) z c ∈ Set.range X.f.hom :=
      fun c => (hExact _).1 (congr_fun hgdz c)
    set x : (Fin (n + 1) → G) → X.X₁ := fun c => (hmem c).choose with hx_def
    have hxval : ∀ c, X.f.hom (x c) = (inhomogeneousCochains X.X₂).d n (n + 1) z c :=
      fun c => (hmem c).choose_spec
    have hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) z := funext hxval
    -- `x = i⁻¹ ∂z` is continuous: same `U`, since `i` is injective and equivariant.
    have hxcont : x ∈ contCochainSubmodule X.X₁ (n + 1) := by
      refine mem_contCochainSubmodule.2 ⟨U, ?_, ?_⟩
      · intro σ u hu
        apply hfinj
        rw [hxval (σ * u), hxval σ]
        exact hcU σ u hu
      · intro σ g hg
        apply hfinj
        rw [Rep.hom_comm_apply X.f g (x σ), hxval σ]
        exact hvU σ g hg
    -- assemble the connecting-map identity via `δ_apply` for this lift.
    refine ⟨x, hxcont, hx, ?_⟩
    have hgz : (cochainsMap (MonoidHom.id G) X.g).f n z = z'' := by
      rw [cochainsMap_id_f_apply]; exact hlift
    exact δ_apply hX rfl z'' hz''0 z hgz x hx

end CFT.ProfiniteCup
