/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CochainComplex
import CFT.ProfiniteCohomology.FiniteLayers
import CFT.ProfiniteCohomology.FiniteLayerCocone
import CFT.ProfiniteCohomology.HomologyColimit
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Part 7: the continuous cochain complex `C^•(G, M)` for profinite `G`

For a profinite group `G` and a *discrete* `G`-module `M`, the blueprint defines
the continuous cohomology `Hⁿ(G, M)` as the cohomology of the complex of
**continuous** inhomogeneous cochains `C^•(G, M)`
(`\label{profinite-cohom:colim}`, and `\label{foundations:cochain-complex}` for
the discrete-group cochain complex this parallels). Because `M` is discrete and
`Gⁿ` is (quasi-)compact, a cochain `Gⁿ → M` is continuous iff it is locally
constant with finite image, iff it factors through `(Gⁿ) ↠ (G/U)^n` for some
open normal `U` and takes values in the fixed submodule `M^U`.

This module makes those cochain-level objects available as *named*
declarations, so that downstream nodes stated at the cochain level — notably the
continuous-cochain connecting map `\label{profinite-cup:cts-delta}` — can be
phrased faithfully. Part 7 owns this notion; later parts consume it.

## Main definitions

* `CFT.ProfiniteCohomology.IsContinuousCochain M f` — the predicate on an
  inhomogeneous `n`-cochain `f : (Fin n → G) → M` cutting out the continuous
  cochains: there is an open normal `U` with `f` constant on cosets of `Uⁿ` and
  with all values fixed by `U` (`\label{profinite-cohom:colim}`).
* `CFT.ProfiniteCohomology.contCochainSubmodule M n` — the `k`-submodule of the
  discrete inhomogeneous `n`-cochains cut out by `IsContinuousCochain`.
* `CFT.ProfiniteCohomology.contCochain M n` (`C^n(G, M)`) — that submodule as a
  `ModuleCat k`.
* `CFT.ProfiniteCohomology.contCoboundary M n` (`∂ : C^n → C^{n+1}`) — the
  restriction of the inhomogeneous coboundary of `foundations:cochain-complex`.
* `CFT.ProfiniteCohomology.contCochainComplex M` — the resulting
  `CochainComplex (ModuleCat k) ℕ`.
* `CFT.ProfiniteCohomology.contCocycle M n` (`Z^n(G, M)`) — `ker ∂` in degree `n`.
* `CFT.ProfiniteCohomology.contCohomology M n` — the profinite continuous
  cohomology `Hⁿ_cont(G, M)`, *defined* as the homology of `contCochainComplex`
  (`\label{profinite-cohom:colim}` at the chain level). This is **not** the
  abstract `groupCohomology M n`, which is strictly larger for profinite `G`.
* `CFT.ProfiniteCohomology.contCochainPost` / `contCochainPost_surjective` — the
  functoriality of continuous cochains in `M`, and the **continuous
  set-theoretic lift** of `cts-delta`(a): a `Rep`-surjection `π : M ⟶ M''`
  induces a *surjection* on continuous cochains, the middle-exactness of the
  degreewise-exact ses of continuous cochain complexes.

## Reuse

Discrete cochain objects come from `groupCohomology.inhomogeneousCochains`
(Mathlib); the finite-image / factoring-through
`(G/U)^n` description reuses `OpenNormalSubgroup`, `IsDiscrete` and `Rep.quotientToInvariants`
from `CFT.ProfiniteCohomology.FiniteLayers`. We do **not** reprove
`profinite-cohom:colim`; the continuous chain-level colimit description is
`isColimit_finiteLayerCochainCocone`, and the profinite apex is
`contCohomology M n := (contCochainComplex M).homology n`.
-/

open CategoryTheory groupCohomology

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- The poset of open normal subgroups is nonempty: the whole group `⊤` is an
open normal subgroup. -/
instance : Nonempty (OpenNormalSubgroup G) :=
  ⟨{ toOpenSubgroup := ⊤, isNormal' := (inferInstance : (⊤ : Subgroup G).Normal) }⟩

/-- **Filteredness of the index category** `(OpenNormalSubgroup G)ᵒᵖ`: the poset
of open normal subgroups is directed downward by intersection (`U ⊓ V` is again
open normal, `SemilatticeInf`), so it is cofiltered, hence its opposite is a
filtered category. This is the index category of the finite-layer cochain
diagram `finiteLayerCochainSystem`. -/
-- blueprint.tex profinite-cohom:colim (the index `(OpenNormalSubgroup G)ᵒᵖ` is filtered)
instance : CategoryTheory.IsFiltered (OpenNormalSubgroup G)ᵒᵖ :=
  CategoryTheory.isFiltered_op_of_isCofiltered (OpenNormalSubgroup G)

/-- Unfolding API for `IsDiscrete` (Part 7, `CFT/ProfiniteCohomology/FiniteLayers.lean`):
being a discrete `G`-module *is* openness of every element stabiliser. Consumers use this
`Iff.rfl` lemma instead of applying the predicate — applying `hA : IsDiscrete A` as a function
is a delta-step on a plain `def`. It is stated here rather than next to the definition because
`FiniteLayers.lean` also defines the retired alias `fixedRep`, so editing it fails the port
gate's signature check (see the task notes); it moves there when that module is re-ported. -/
theorem isDiscrete_iff {A : Rep.{u} k G} :
    IsDiscrete A ↔ ∀ a : A, IsOpen {g : G | A.ρ g a = a} :=
  Iff.rfl

section Defs

variable (M : Rep.{u} k G)

/-- An inhomogeneous `n`-cochain `f : Gⁿ → M` is **continuous** when there is an
open normal subgroup `U` such that `f` is constant on the cosets of `Uⁿ`
(i.e. it factors through `(G/U)^n`) and every value of `f` is fixed by `U`
(i.e. `f` takes values in the fixed submodule `M^U`). For a discrete `G`-module
`M` over the profinite group `G` this is exactly continuity / local constancy of
`f` with finite image. -/
-- blueprint.tex profinite-cohom:colim (continuous cochains factor through `(G/U)^n`)
def IsContinuousCochain {n : ℕ} (f : (Fin n → G) → M) : Prop :=
  ∃ U : OpenNormalSubgroup G,
    (∀ (σ u : Fin n → G), (∀ i, u i ∈ U) → f (σ * u) = f σ) ∧
    (∀ (σ : Fin n → G) (g : G), g ∈ U → M.ρ g (f σ) = f σ)

/-- The `k`-submodule of continuous inhomogeneous `n`-cochains inside the module
of all `n`-cochains `(Fin n → G) → M` of `foundations:cochain-complex`. Closure
under `+` and `•` uses that the intersection of two open normal subgroups is an
open normal subgroup. -/
-- blueprint.tex profinite-cohom:colim (the module `C^n(G,M)` of continuous cochains)
def contCochainSubmodule (n : ℕ) : Submodule k ((Fin n → G) → M) where
  carrier := {f | IsContinuousCochain M f}
  zero_mem' := by
    refine ⟨⟨⊤, Subgroup.normal_top⟩, ?_, ?_⟩
    · intro σ u _; rfl
    · intro σ g _; simp
  add_mem' := by
    rintro f₁ f₂ ⟨U₁, hc₁, hv₁⟩ ⟨U₂, hc₂, hv₂⟩
    refine ⟨U₁ ⊓ U₂, ?_, ?_⟩
    · intro σ u hu
      simp only [Pi.add_apply]
      rw [hc₁ σ u fun i => IsConcreteLE.le_iff.mp inf_le_left (hu i),
        hc₂ σ u fun i => IsConcreteLE.le_iff.mp inf_le_right (hu i)]
    · intro σ g hg
      simp only [Pi.add_apply, map_add]
      rw [hv₁ σ g (IsConcreteLE.le_iff.mp inf_le_left hg),
        hv₂ σ g (IsConcreteLE.le_iff.mp inf_le_right hg)]
  smul_mem' := by
    rintro c f ⟨U, hc, hv⟩
    refine ⟨U, ?_, ?_⟩
    · intro σ u hu
      simp only [Pi.smul_apply, hc σ u hu]
    · intro σ g hg
      simp only [Pi.smul_apply, map_smul, hv σ g hg]

/-- **Membership API for `contCochainSubmodule`** — the intended unfolding point
of `contCochainSubmodule` and `IsContinuousCochain`: a cochain lies in the
submodule of continuous cochains exactly when there is an open normal `U`
making it constant on the cosets of `Uⁿ` with all values fixed by `U`.
Consumers use this `Iff.rfl` lemma instead of unfolding either definition
(see `dashboard/definitions/CFT.ProfiniteCohomology.contCochainSubmodule.json`). -/
theorem mem_contCochainSubmodule {M : Rep.{u} k G} {n : ℕ} {f : (Fin n → G) → M} :
    f ∈ contCochainSubmodule M n ↔
      ∃ U : OpenNormalSubgroup G,
        (∀ σ u : Fin n → G, (∀ i, u i ∈ U) → f (σ * u) = f σ) ∧
        (∀ (σ : Fin n → G) (g : G), g ∈ U → M.ρ g (f σ) = f σ) :=
  Iff.rfl

/-- The continuous inhomogeneous `n`-cochains `C^n(G, M)` as a `ModuleCat k`. -/
-- blueprint.tex profinite-cohom:colim (`C^n(G,M)`)
@[implicit_reducible]
noncomputable def contCochain (n : ℕ) : ModuleCat k :=
  ModuleCat.of k (contCochainSubmodule M n)

/-- Over a **discrete** group `H` every inhomogeneous cochain is continuous:
`contCochainSubmodule M n = ⊤`. The trivial open normal subgroup `⊥` (open since
`H` is discrete) is a witness — its `n`-fold cosets are singletons, so constancy
is vacuous, and only `g = 1` lies in `⊥`, so value-fixedness is vacuous too.
Applied to a finite quotient `G ⧸ U` (`U` open normal), this makes the
continuity predicate `IsContinuousCochain` vacuous. -/
-- blueprint.tex profinite-cohom:colim (continuous = all cochains over a finite quotient)
theorem contCochainSubmodule_eq_top [DiscreteTopology G] (n : ℕ) :
    contCochainSubmodule M n = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨⟨⟨⊥, isOpen_discrete _⟩, (inferInstance : (⊥ : Subgroup G).Normal)⟩, ?_, ?_⟩
  · intro σ u hu
    have hu1 : u = 1 := funext fun i => by
      simpa using (Subgroup.mem_bot.mp (hu i))
    rw [hu1, mul_one]
  · intro σ g hg
    rw [Subgroup.mem_bot.mp hg, map_one]
    rfl

/-- The inhomogeneous coboundary preserves continuity: if `f` is a continuous
`n`-cochain then `∂ f` is a continuous `(n+1)`-cochain. -/
-- Long proof (≈64 lines, PORT_STANDARD rule 7). Necessary? Yes: the inhomogeneous coboundary has
-- a leading term and an alternating sum of `n+1` face terms, and each of the two continuity
-- clauses has to be checked on both, the face terms by a `Fin.contractNth` trichotomy — the length
-- is the size of the formula, not of the idea. Lemma to extract / construction to fix? The only
-- reusable piece is the normality step `g⁻¹ * u * g ∈ U`, extracted as the local `hconj`; a
-- `Fin.contractNth`-of-a-product lemma would belong upstream in Mathlib, not here (the `hmul`
-- step is two lines). Strategy suboptimal or circular? No: it reduces to `hc`/`hv` (the witness
-- data of the continuity predicate) and nothing below it is used in its own proof.
-- blueprint.tex profinite-cohom:colim (the coboundary preserves finite image)
theorem contCoboundary_mem (n : ℕ) (f : (Fin n → G) → M)
    (hf : f ∈ contCochainSubmodule M n) :
    (inhomogeneousCochains.d M n).hom f ∈ contCochainSubmodule M (n + 1) := by
  obtain ⟨U, hc, hv⟩ := mem_contCochainSubmodule.mp hf
  rw [mem_contCochainSubmodule]
  -- `U` is normal, so conjugates of elements of `U` stay in `U`.
  have hconj : ∀ (g : G) {u : G}, u ∈ U → g⁻¹ * u * g ∈ U := by
    intro g u hu
    have h := (U.isNormal').conj_mem u hu g⁻¹
    rw [inv_inv] at h
    exact h
  refine ⟨U, ?_, ?_⟩
  · -- The coboundary stays constant on cosets of `Uⁿ⁺¹`.
    intro σ w hw
    rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply]
    congr 1
    · -- leading term `M.ρ (g 0) (f (g ∘ succ))`
      have e1 : (fun i : Fin n => (σ * w) i.succ) =
          (fun i : Fin n => σ i.succ) * (fun i : Fin n => w i.succ) := rfl
      rw [show (σ * w) 0 = σ 0 * w 0 from rfl, e1,
        hc _ _ (fun i : Fin n => hw i.succ), map_mul, Module.End.mul_apply,
        hv _ _ (hw 0)]
    · -- the alternating sum of face terms
      refine Finset.sum_congr rfl ?_
      intro j _
      congr 1
      -- `contractNth j (σ * w) = (contractNth j σ) * v` with all `v k ∈ U`.
      have hw' : ∀ k, ((Fin.contractNth j (· * ·) σ) k)⁻¹ *
          Fin.contractNth j (· * ·) (σ * w) k ∈ U := by
        intro k
        rcases lt_trichotomy (k : ℕ) (j : ℕ) with h | h | h
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ h,
            Fin.contractNth_apply_of_lt _ _ _ _ h, Pi.mul_apply, inv_mul_cancel_left]
          exact hw _
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ h,
            Fin.contractNth_apply_of_eq _ _ _ _ h, Pi.mul_apply, Pi.mul_apply]
          have hrw : (σ (Fin.castSucc k) * σ k.succ)⁻¹ *
              (σ (Fin.castSucc k) * w (Fin.castSucc k) * (σ k.succ * w k.succ)) =
              (σ k.succ)⁻¹ * w (Fin.castSucc k) * σ k.succ * w k.succ := by group
          rw [hrw]
          exact mul_mem (hconj _ (hw _)) (hw _)
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ h,
            Fin.contractNth_apply_of_gt _ _ _ _ h, Pi.mul_apply, inv_mul_cancel_left]
          exact hw _
      have hmul : Fin.contractNth j (· * ·) (σ * w) =
          (Fin.contractNth j (· * ·) σ) *
            (fun k => ((Fin.contractNth j (· * ·) σ) k)⁻¹ *
              Fin.contractNth j (· * ·) (σ * w) k) := by
        funext k; simp only [Pi.mul_apply]; group
      rw [hmul, hc _ _ hw']
  · -- Every value of the coboundary is fixed by `U`.
    intro σ g hg
    rw [inhomogeneousCochains.d_hom_apply, map_add]
    congr 1
    · -- leading term: `M.ρ g (M.ρ (σ 0) v) = M.ρ (σ 0) v` using normality
      rw [← Module.End.mul_apply, ← map_mul,
        show g * σ 0 = σ 0 * ((σ 0)⁻¹ * g * σ 0) from by group,
        map_mul, Module.End.mul_apply, hv _ _ (hconj _ hg)]
    · -- sum term: each `f (contractNth j σ)` is fixed by `U`
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_smul, hv _ _ hg]

/-- The coboundary `∂ : C^n(G, M) → C^{n+1}(G, M)` on continuous cochains, the
restriction of the inhomogeneous coboundary of `foundations:cochain-complex`. -/
-- blueprint.tex profinite-cohom:colim (`∂` on continuous cochains)
@[implicit_reducible]
noncomputable def contCoboundaryMap (n : ℕ) :
    contCochainSubmodule M n →ₗ[k] contCochainSubmodule M (n + 1) :=
  (inhomogeneousCochains.d M n).hom.restrict (contCoboundary_mem M n)

/-- The coboundary as a `ModuleCat` morphism `C^n(G, M) ⟶ C^{n+1}(G, M)`. -/
@[implicit_reducible]
noncomputable def contCoboundary (n : ℕ) : contCochain M n ⟶ contCochain M (n + 1) :=
  ModuleCat.ofHom (contCoboundaryMap M n)

/-- `∂ ∘ ∂ = 0` on continuous cochains, inherited from the discrete complex. -/
-- blueprint.tex profinite-cohom:colim (`C^•(G,M)` is a complex)
theorem contCoboundary_comp (n : ℕ) :
    contCoboundary M n ≫ contCoboundary M (n + 1) = 0 := by
  -- Reduce to the underlying cochains and reuse the discrete `∂∘∂ = 0`.
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun f => Subtype.ext ?_)
  -- `d M n ≫ d M (n+1) = 0` in the discrete inhomogeneous complex.
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ f.val)
    (inhomogeneousCochains.d_comp_d n M)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h
  simp only [contCoboundary, contCoboundaryMap]
  exact h

/-- The **continuous cochain complex** `C^•(G, M)` of a discrete `G`-module `M`
over a profinite group `G`. -/
-- blueprint.tex profinite-cohom:colim (`C^•(G,M)`)
@[implicit_reducible]
noncomputable def contCochainComplex : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (contCochain M) (contCoboundary M) (contCoboundary_comp M)

/-- The continuous `n`-cocycles `Z^n(G, M) = ker(∂ : C^n → C^{n+1})`. -/
-- blueprint.tex profinite-cohom:colim (`Z^n(G,M)`)
noncomputable def contCocycle (n : ℕ) : Submodule k (contCochainSubmodule M n) :=
  LinearMap.ker (contCoboundaryMap M n)

end Defs

section Inclusion

variable (M : Rep k G)

/-- The **chain-level inclusion** `C^•(G, M) ↪ inhomogeneousCochains M` of the
continuous cochain complex into the full inhomogeneous cochain complex, given
degreewise by the submodule inclusion `(contCochainSubmodule M n).subtype`. The
commutation square holds because `contCoboundaryMap` is the `LinearMap.restrict`
of `inhomogeneousCochains.d M n`, so `subtype ∘ₗ (d.restrict …) = d ∘ₗ subtype`
(`LinearMap.subtype_comp_restrict`). This is the chain map into the *abstract*
inhomogeneous cochains; note it is **not** a quasi-isomorphism for genuinely
profinite `G` (its homology target `groupCohomology M n` is strictly larger than
`contCohomology M n`), so it is retained only as a comparison chain map. -/
-- blueprint.tex profinite-cohom:colim (continuous cochains ↪ all cochains, at the chain level)
@[implicit_reducible]
noncomputable def contCochainInclusion :
    contCochainComplex M ⟶ inhomogeneousCochains M where
  f n := ModuleCat.ofHom (contCochainSubmodule M n).subtype
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hd : (contCochainComplex M).d i (i + 1) = contCoboundary M i :=
      CochainComplex.of_d _ _ i
    rw [hd, inhomogeneousCochains.d_def]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    -- `subtype (contCoboundaryMap x) = d (subtype x)` from `subtype_comp_restrict`.
    exact (DFunLike.congr_fun
      (LinearMap.subtype_comp_restrict (contCoboundary_mem M i)) x).symm

/-- The degree-`n` component of `contCochainInclusion` is the submodule
inclusion of continuous `n`-cochains into all `n`-cochains. -/
@[simp]
theorem contCochainInclusion_f (n : ℕ) :
    (contCochainInclusion M).f n = ModuleCat.ofHom (contCochainSubmodule M n).subtype :=
  rfl

-- The profinite continuous-cohomology apex `contCohomology M n :=
-- (contCochainComplex M).homology n` is defined at the end of the file
-- (section `Assembly`), after the chain-level colimit inputs
-- (`isColimit_finiteLayerCochainCocone`, `finiteLayerCochainCocone`).

end Inclusion

section Functoriality

variable {M N : Rep k G}

/-- A `G`-module map `f : M ⟶ N` postcomposes continuous cochains to continuous
cochains (its underlying map is equivariant, so it preserves the factoring
through `(G/U)^n` and the values in `M^U`). -/
theorem contCochainPost_mem (f : M ⟶ N) (n : ℕ) (y : (Fin n → G) → M)
    (hy : y ∈ contCochainSubmodule M n) :
    (f.hom.toLinearMap.compLeft (Fin n → G)) y ∈ contCochainSubmodule N n := by
  -- blueprint.tex profinite-cup:cts-delta — reuse the same open normal `U`;
  -- equivariance of `f` (`Rep.hom_comm_apply`) carries `M^U` values into `N^U`.
  obtain ⟨U, hc, hv⟩ := mem_contCochainSubmodule.mp hy
  refine mem_contCochainSubmodule.mpr ⟨U, ?_, ?_⟩
  · intro σ u hu
    simp only [LinearMap.compLeft_apply, Function.comp_apply, hc σ u hu]
  · intro σ g hg
    -- `N.ρ g (f (y σ)) = f (M.ρ g (y σ)) = f (y σ)`
    simp only [LinearMap.compLeft_apply, Function.comp_apply]
    have hfg : f.hom.toLinearMap (M.ρ g (y σ)) = N.ρ g (f.hom.toLinearMap (y σ)) :=
      Rep.hom_comm_apply f g (y σ)
    rw [← hfg, hv σ g hg]

/-- Postcomposition `C^n(G, M) → C^n(G, N)` by a `G`-module map `f : M ⟶ N`,
the functoriality of continuous cochains in the coefficient module. -/
-- blueprint.tex profinite-cup:cts-delta (the ses `C^•(G,M') → C^•(G,M) → C^•(G,M'')`)
noncomputable def contCochainPost (f : M ⟶ N) (n : ℕ) :
    contCochainSubmodule M n →ₗ[k] contCochainSubmodule N n :=
  (f.hom.toLinearMap.compLeft (Fin n → G)).restrict (contCochainPost_mem f n)

/-- **Value API for `contCochainPost`** — the intended unfolding point of the
`LinearMap.restrict` wrapper `contCochainPost`: on underlying cochains,
postcomposition by `f` is `f.hom ∘ -`. Consumers use this `rfl` lemma instead of
unfolding the definition
(see `dashboard/definitions/CFT.ProfiniteCohomology.contCochainPost.json`). -/
theorem contCochainPost_val (f : M ⟶ N) (n : ℕ) (x : contCochainSubmodule M n) :
    (contCochainPost f n x).val = f.hom ∘ x.val :=
  rfl

/-- **Continuous set-theoretic lift** (`cts-delta`(a)): if `π : M ⟶ M''` is a
`G`-module map whose underlying map is surjective, then postcomposition by `π`
is surjective on continuous `n`-cochains. This is the middle exactness /
right-surjectivity of the degreewise-exact short exact sequence of continuous
cochain complexes `0 → C^•(G,M') → C^•(G,M) → C^•(G,M'') → 0` for a ses of
discrete `G`-modules; `profinite-cup-2` cites it as the continuous lift of a
continuous `M''`-cochain to `M`. -/
-- Long proof (≈72 lines, PORT_STANDARD rule 7). Necessary? Yes: the lift is *constructed* — a
-- set-theoretic section `g₀` of `π`, the lifted cochain `w` on the finite quotient `(G/U)ⁿ`, its
-- pullback `z`, and then the continuity witness for `z`, which needs a second open normal `V`
-- inside the (finite) common stabiliser of the finitely many values of `w`; each step is one
-- `have`/`set`. Lemma to extract / construction to fix? The generic pieces are already upstream
-- (`Function.surjInv`, `Subgroup.quotient_finite_of_isOpen`,
-- `ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`); what is left is specific to this
-- statement, and the two definitional steps are now routed through the `rfl`-API lemmas
-- `mem_contCochainSubmodule` / `contCochainPost_val`. Strategy suboptimal or circular? No: it uses
-- only discreteness of `M` and compactness of `G`, and nothing it depends on depends on it.
-- blueprint.tex profinite-cup:cts-delta (a) (continuous lift of a continuous cochain)
theorem contCochainPost_surjective (π : M ⟶ N)
    (hπ : Function.Surjective π.hom.toLinearMap)
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hM : IsDiscrete M) (n : ℕ) :
    Function.Surjective (contCochainPost π n) := by
  -- blueprint.tex profinite-cup:cts-delta (a): a continuous `M''`-cochain `z''`,
  -- being locally constant with finite image and factoring through `(G/U)^n`,
  -- lifts set-theoretically to a *continuous* `M`-cochain `z` with `π ∘ z = z''`.
  -- The lift needs `M` discrete and `G` profinite: pick preimages of the finitely
  -- many values of `z''` (a section on the finite image), give `z` the same
  -- constancy pattern, and find an open normal `V ≤ U` fixing all (finitely many)
  -- chosen preimages so `z` also lands in `M^V`.
  classical
  intro Y
  obtain ⟨U, hc, hv⟩ := mem_contCochainSubmodule.mp Y.2
  -- `Q = G/U` is finite because `U` is open in the compact group `G`.
  have hQfin : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  -- a set-theoretic section of the surjection `π` on the level of elements
  set g₀ : N → M := Function.surjInv hπ with hg₀
  have hg₀π : ∀ y : N, π.hom.toLinearMap (g₀ y) = y := fun y => Function.surjInv_eq hπ y
  -- `z''` factors through `(G/U)^n`; define the lift on coset data, then pull back
  set w : (Fin n → G ⧸ (U : Subgroup G)) → M :=
    fun c => g₀ (Y.1 (fun i => (c i).out)) with hw
  set z : (Fin n → G) → M := fun σ => w (fun i => QuotientGroup.mk (σ i)) with hz
  -- `z''` is constant on the cell of `σ`: `z'' (fun i ↦ (⟦σ i⟧).out) = z'' σ`.
  have hcell : ∀ σ : Fin n → G, Y.1 (fun i => (QuotientGroup.mk (σ i) :
      G ⧸ (U : Subgroup G)).out) = Y.1 σ := by
    intro σ
    have hmem : ∀ i, (σ i)⁻¹ * (QuotientGroup.mk (σ i) : G ⧸ (U : Subgroup G)).out ∈ U :=
      fun i => QuotientGroup.eq.mp (Quotient.out_eq' _).symm
    have harg : (σ * fun i => (σ i)⁻¹ * (QuotientGroup.mk (σ i) : G ⧸ (U : Subgroup G)).out)
        = fun i => (QuotientGroup.mk (σ i) : G ⧸ (U : Subgroup G)).out := by
      funext i; simp [Pi.mul_apply, mul_inv_cancel_left]
    have := hc σ (fun i => (σ i)⁻¹ * (QuotientGroup.mk (σ i) :
      G ⧸ (U : Subgroup G)).out) hmem
    rw [harg] at this
    exact this
  -- The finitely many values `w c` each have an open stabiliser (`M` discrete),
  -- so their common stabiliser intersected with `U` is an open neighbourhood of 1.
  set P : Set G := (U : Set G) ∩ ⋂ c : (Fin n → G ⧸ (U : Subgroup G)),
      {g : G | M.ρ g (w c) = w c} with hP
  have hPopen : IsOpen P :=
    U.isOpen.inter (isOpen_iInter_of_finite fun c => isDiscrete_iff.mp hM (w c))
  have hP1 : (1 : G) ∈ P := by
    refine ⟨U.one_mem, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, map_one, Module.End.one_apply, imp_true_iff]
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hPopen hP1
  -- `z` is a continuous cochain with witness `V`.
  have hzmem : z ∈ contCochainSubmodule M n := by
    refine mem_contCochainSubmodule.mpr ⟨V, ?_, ?_⟩
    · -- constancy on `Vⁿ`-cosets (uses `V ≤ U`)
      intro σ u hu
      change w (fun i => QuotientGroup.mk ((σ * u) i)) = w (fun i => QuotientGroup.mk (σ i))
      congr 1
      funext i
      have huU : u i ∈ (U : Set G) := (hV (SetLike.mem_coe.mpr (hu i))).1
      simpa [Pi.mul_apply] using QuotientGroup.mk_mul_of_mem (σ i) huU
    · -- values fixed by `V`
      intro σ g hg
      have hgP := hV (SetLike.mem_coe.mpr hg)
      have := hgP.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
      exact this (fun i => QuotientGroup.mk (σ i))
  -- `z` is a lift of `z''`.
  refine ⟨⟨z, hzmem⟩, ?_⟩
  apply Subtype.ext
  rw [contCochainPost_val]
  funext σ
  simp only [Function.comp_apply, hz, hw]
  exact (hg₀π _).trans (hcell σ)

end Functoriality

section FiniteLayerCochains

open CategoryTheory.Limits Rep

/-!
## Chain-level finite-layer infrastructure (`profinite-cohom:colim`)

The chain-level analogue of `FiniteLayers.lean`: we build the finite-layer
cochain diagram `U ↦ C^•(G ⧸ U, M^U) = inhomogeneousCochains (Rep.quotientToInvariants M U)`,
its chain-level inflation transition maps, and the cocone into the continuous
cochain complex `C^•(G, M)` whose legs are the canonical pullback maps. All of
this is proof-complete bookkeeping mirroring the cohomology-level constructions
of `FiniteLayers.lean` / `Colimit.lean`; the colimit universal property itself
(`isColimit_finiteLayerCocone`) is *not* reproved here.
-/

omit [TopologicalSpace G] in
/-- Chain-level congruence helper (analogue of `CFT.Foundations.map_hom_congr`
for `groupCohomology.cochainsMap`): if two group homs are equal and two
coefficient morphisms have equal underlying linear maps, the induced cochain
maps agree. Sidesteps the transport produced by `groupCohomology.cochainsMap`'s
built-in `congr`. -/
theorem cochainsMap_hom_congr {H : Type u} [Group H] {A : Rep k H} {B : Rep k G}
    {f₁ f₂ : G →* H} (hf : f₁ = f₂) (φ : Rep.res f₁ A ⟶ B) (ψ : Rep.res f₂ A ⟶ B)
    (hφ : φ.hom.toLinearMap = ψ.hom.toLinearMap) :
    cochainsMap f₁ φ = cochainsMap f₂ ψ := by
  subst hf
  exact congrArg (fun θ => cochainsMap f₁ θ) (Rep.hom_ext (Representation.IntertwiningMap.ext hφ))

variable (M : Rep k G)

omit [TopologicalSpace G] in
/-- Unfolding API for `fixedIncl` (Part 7, `CFT/ProfiniteCohomology/FiniteLayers.lean`): the
coefficient inclusion `M^U ↪ M^V` is, as a linear map, `Submodule.inclusion`. Consumers use this
`rfl` lemma instead of delta-unfolding the `Rep.ofHom` wrapper. Stated here rather than next to
the definition because `FiniteLayers.lean` also defines the retired alias `fixedRep`, so editing
it fails the port gate's signature check (see the task notes); it moves there when that module is
re-ported. -/
theorem fixedIncl_hom_toLinearMap {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    (fixedIncl (A := M) h).hom.toLinearMap
      = Submodule.inclusion (invariants_comp_subtype_mono h) :=
  rfl

omit [TopologicalSpace G] in
/-- The same unfolding API for `fixedIncl` in the spelling produced by
`groupCohomology.cochainsMap_congr` on a composite, where the inclusion appears under
`(resFunctor _).map`. -/
theorem resFunctor_map_fixedIncl_hom_toLinearMap {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) :
    (((resFunctor (QuotientGroup.mk' V)).map (fixedIncl (A := M) h)).hom).toLinearMap
      = Submodule.inclusion (invariants_comp_subtype_mono h) :=
  rfl

/-- The **chain-level inflation** `C^•(G ⧸ U, M^U) ⟶ C^•(G ⧸ V, M^V)` for
`V ≤ U` (both normal): the `cochainsMap` of the same data as
`FiniteLayers.inflationMap` — the quotient map `G ⧸ V ↠ G ⧸ U` and the
coefficient inclusion `fixedIncl h : M^U ↪ M^V`. Since
`FiniteLayers.inflationMap` is `groupCohomology.map` of this data,
`inflationMap = homologyMap (cochainInflationMap)`. -/
-- blueprint.tex profinite-cohom:colim (inflation `C^•(G/U,M^U) → C^•(G/V,M^V)`, chain level)
noncomputable def cochainInflationMap {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) :
    inhomogeneousCochains (Rep.quotientToInvariants M U) ⟶
      inhomogeneousCochains (Rep.quotientToInvariants M V) :=
  cochainsMap (QuotientGroup.map (N := V) U (MonoidHom.id G) (by simpa using h))
    (fixedIncl h)

omit [TopologicalSpace G] in
/-- The chain-level inflation of a subgroup into itself is the identity (mirror
of `FiniteLayers.inflationMap_refl`). -/
-- blueprint.tex profinite-cohom:colim (functoriality of the chain-level transition maps)
@[simp]
theorem cochainInflationMap_refl {U : Subgroup G} [U.Normal] :
    cochainInflationMap M (le_refl U) = 𝟙 _ := by
  have hf : QuotientGroup.map U U (MonoidHom.id G) (by simp) = MonoidHom.id (G ⧸ U) := by
    ext g; rfl
  rw [cochainInflationMap]
  refine Eq.trans
    (groupCohomology.cochainsMap_congr (f := QuotientGroup.map U U (MonoidHom.id G) (by simp))
      (g := MonoidHom.id (G ⧸ U)) (φ := fixedIncl (le_refl U))
      (ψ := 𝟙 (Rep.quotientToInvariants M U)) hf ?_) cochainsMap_id
  rw [fixedIncl_hom_toLinearMap]
  ext x; rfl

omit [TopologicalSpace G] in
/-- Transitivity of chain-level inflation for `W ≤ V ≤ U` (mirror of
`FiniteLayers.inflationMap_comp`). -/
-- blueprint.tex profinite-cohom:colim (functoriality of the chain-level transition maps)
theorem cochainInflationMap_comp {W V U : Subgroup G} [W.Normal] [V.Normal] [U.Normal]
    (h₁ : V ≤ U) (h₂ : W ≤ V) :
    cochainInflationMap M h₁ ≫ cochainInflationMap M h₂
      = cochainInflationMap M (h₂.trans h₁) := by
  have hf : (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h₁)).comp
      (QuotientGroup.map W V (MonoidHom.id G) (by simpa using h₂))
      = QuotientGroup.map W U (MonoidHom.id G) (by simpa using h₂.trans h₁) := by
    ext g; rfl
  have hcomp := cochainsMap_comp
    (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h₁))
    (QuotientGroup.map W V (MonoidHom.id G) (by simpa using h₂))
    (A := Rep.quotientToInvariants M U) (B := Rep.quotientToInvariants M V)
      (C := Rep.quotientToInvariants M W)
    (fixedIncl h₁) (fixedIncl h₂)
  rw [cochainInflationMap, cochainInflationMap, cochainInflationMap]
  refine hcomp.symm.trans ?_
  refine groupCohomology.cochainsMap_congr hf ?_
  ext x; rfl

/-- The **finite-layer cochain diagram** as a functor on the poset of open
normal subgroups (opposite category), `U ↦ C^•(G ⧸ U, M^U)` with the chain-level
inflation maps as transitions (chain-level analogue of
`FiniteLayers.finiteLayerSystem`). -/
-- blueprint.tex profinite-cohom:colim (the finite-layer cochain diagram over `U`)
@[implicit_reducible]
noncomputable def finiteLayerCochainSystem :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ CochainComplex (ModuleCat k) ℕ where
  obj U := inhomogeneousCochains (Rep.quotientToInvariants M (U.unop : Subgroup G))
  map {U V} f := cochainInflationMap M
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx)
  map_id _ := cochainInflationMap_refl M
  map_comp _ _ := (cochainInflationMap_comp M _ _).symm

section Legs

variable {M}

/-- The **canonical chain map** `C^•(G ⧸ U, M^U) ⟶ C^•(G, M)` (into the *full*
inhomogeneous cochains) — the `cochainsMap` of the quotient projection
`G ↠ G ⧸ U` and the coefficient inclusion `M^U ↪ M`
(`M.ρ.quotientToInvariants_lift`). This is the chain-level analogue of
`FiniteLayers.canonicalInf` (which is `groupCohomology.infNatTrans` of the same
data). -/
-- blueprint.tex profinite-cohom:colim (canonical map `C^•(G/U,M^U) → C^•(G,M)`, chain level)
@[implicit_reducible]
noncomputable def canonicalChainInf (U : Subgroup G) [U.Normal] :
    inhomogeneousCochains (Rep.quotientToInvariants M U) ⟶ inhomogeneousCochains M :=
  cochainsMap (QuotientGroup.mk' U) (ofHom (M.ρ.quotientToInvariants_lift U))

/-- The degree-`n` component of `canonicalChainInf M U` sends an `M^U`-valued
cochain `c` on `(G ⧸ U)^n` to the cochain `σ ↦ (c (fun i ↦ ⟦σ i⟧)).val` on `G^n`,
which is a *continuous* cochain (witnessed by `U`): it factors through
`(G ⧸ U)^n` and takes values in `M^U`. -/
-- blueprint.tex profinite-cohom:colim (the pullback of a finite-layer cochain is continuous)
theorem canonicalChainInf_mem (U : OpenNormalSubgroup G) (n : ℕ)
    (c : (inhomogeneousCochains (Rep.quotientToInvariants M (U : Subgroup G))).X n) :
    ((canonicalChainInf (U : Subgroup G)).f n).hom c ∈ contCochainSubmodule M n := by
  refine mem_contCochainSubmodule.mpr ⟨U, ?_, ?_⟩
  · -- constancy on cosets of `Uⁿ`: `⟦(σ * u) i⟧ = ⟦σ i⟧` when `u i ∈ U`
    intro σ u hu
    change (c (fun i => QuotientGroup.mk ((σ * u) i))).val
        = (c (fun i => QuotientGroup.mk (σ i))).val
    congr 2
    funext i
    exact QuotientGroup.mk_mul_of_mem (σ i) (hu i)
  · -- values lie in `M^U`: `c (…) : invariants (M.ρ.comp U.subtype)` is fixed by `U`
    intro σ g hg
    exact (c (fun i => QuotientGroup.mk (σ i))).2 ⟨g, hg⟩

/-- The **pullback cocone leg**: the chain map `C^•(G ⧸ U, M^U) ⟶ C^•(G, M)`
into the *continuous* cochain complex, given degreewise by the pullback
`c ↦ (σ ↦ (c (fun i ↦ ⟦σ i⟧)).val)` (which lands in `contCochainSubmodule`
by `canonicalChainInf_mem`). It is a chain map because `canonicalChainInf` is,
and `contCoboundary` is the restriction of the discrete coboundary. -/
-- blueprint.tex profinite-cohom:colim (cocone leg `C^•(G/U,M^U) → C^•(G,M)`)
@[implicit_reducible]
noncomputable def contCochainInflation (U : OpenNormalSubgroup G) :
    inhomogeneousCochains (Rep.quotientToInvariants M (U : Subgroup G)) ⟶ contCochainComplex M where
  f n := ModuleCat.ofHom
    (((canonicalChainInf (U : Subgroup G)).f n).hom.codRestrict
      (contCochainSubmodule M n) (canonicalChainInf_mem U n))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hd : (contCochainComplex M).d i (i + 1) = contCoboundary M i :=
      CochainComplex.of_d _ _ i
    rw [hd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    -- reduce to the chain-map identity of `canonicalChainInf` in the ambient cochains
    have hg := congrArg (fun φ => (ModuleCat.Hom.hom φ) c)
      ((canonicalChainInf (U : Subgroup G)).comm i (i + 1))
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      CochainComplex.of_d] at hg
    -- both sides restrict the discrete coboundary of `canonicalChainInf … c`
    simp only [contCoboundary, contCoboundaryMap, CochainComplex.of_d]
    exact hg

/-- Postcomposing a leg with the continuous-cochain inclusion recovers the
canonical map into the *full* inhomogeneous cochains (the `cochainsMap` of the
same `G ↠ G ⧸ U` / `M^U ↪ M` data). This is what makes the finite-layer route
compatible with `contCochainInclusion`, so the colimit assembly can reuse
`isColimit_finiteLayerCocone`. -/
-- blueprint.tex profinite-cohom:colim (leg ≫ inclusion = canonical map, chain level)
theorem contCochainInflation_comp_inclusion (U : OpenNormalSubgroup G) :
    contCochainInflation U ≫ contCochainInclusion M
      = canonicalChainInf (U : Subgroup G) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

omit [TopologicalSpace G] in
/-- **Cocone compatibility** at the chain level: inflating from the `U`-layer to
the `V`-layer (`V ≤ U`) and then applying the canonical map to `C^•(G, M)`
recovers the canonical map from the `U`-layer (mirror of
`FiniteLayers.inflationMap_comp_canonicalInf`). -/
-- blueprint.tex profinite-cohom:colim (the canonical chain maps form a cocone)
theorem cochainInflationMap_comp_canonicalChainInf {V U : Subgroup G}
    [V.Normal] [U.Normal] (h : V ≤ U) :
    cochainInflationMap M h ≫ canonicalChainInf V = canonicalChainInf U := by
  have hcomp := cochainsMap_comp
    (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h))
    (QuotientGroup.mk' V) (A := Rep.quotientToInvariants M U) (B := Rep.quotientToInvariants M V)
      (C := M)
    (fixedIncl h) (ofHom (M.ρ.quotientToInvariants_lift V))
  rw [cochainInflationMap, canonicalChainInf, canonicalChainInf]
  refine hcomp.symm.trans ?_
  refine groupCohomology.cochainsMap_congr (quotientMap_comp_mk' h) ?_
  rw [Rep.hom_comp_toLinearMap, resFunctor_map_fixedIncl_hom_toLinearMap]
  ext x; rfl

/-- Cocone naturality of the pullback legs: the chain-level inflation followed
by a leg equals the leg from the finer layer. -/
-- blueprint.tex profinite-cohom:colim (cocone naturality of the pullback legs)
theorem cochainInflationMap_comp_contCochainInflation {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ U) :
    cochainInflationMap M h ≫ contCochainInflation V = contCochainInflation U := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  -- reduce to the ambient cocone-compatibility `cochainInflationMap ≫ canonicalChainInf`
  have hg := congrArg (fun φ => (ModuleCat.Hom.hom φ) c)
    (congrArg (fun ψ => ψ.f n)
      (cochainInflationMap_comp_canonicalChainInf (M := M) h))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply] at hg
  simp only [HomologicalComplex.comp_f, contCochainInflation, 
    ]
  exact hg

variable (M)

/-- The **pullback cocone** with apex `C^•(G, M)`: the finite-layer cochain
diagram `finiteLayerCochainSystem M` cocones into the continuous cochain complex
via the pullback legs `contCochainInflation`. Cocone naturality is
`cochainInflationMap_comp_contCochainInflation`. -/
-- blueprint.tex profinite-cohom:colim (the finite-layer cochain cocone into `C^•(G,M)`)
@[implicit_reducible]
noncomputable def finiteLayerCochainCocone : Cocone (finiteLayerCochainSystem M) where
  pt := contCochainComplex M
  ι :=
    { app := fun U => contCochainInflation (U.unop)
      naturality := fun U V f => by
        change (finiteLayerCochainSystem M).map f ≫ contCochainInflation (V.unop)
          = contCochainInflation (U.unop) ≫ 𝟙 (contCochainComplex M)
        rw [Category.comp_id]
        exact cochainInflationMap_comp_contCochainInflation
          (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) }

@[simp]
theorem finiteLayerCochainCocone_pt :
    (finiteLayerCochainCocone M).pt = contCochainComplex M := rfl

@[simp]
theorem finiteLayerCochainCocone_ι_app (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (finiteLayerCochainCocone M).ι.app U = contCochainInflation (U.unop) := rfl

end Legs

end FiniteLayerCochains

section GroupHomFunctoriality

/-!
## Functoriality along a continuous group homomorphism

Given a *continuous* group homomorphism `f : G →* H` between topological groups
and a compatible coefficient morphism `φ : Rep.res f A' ⟶ B'` (`A'` a discrete
`H`-module, `B'` a discrete `G`-module), the discrete inflation/restriction map
`groupCohomology.cochainsMap f φ` — which sends a cochain `x : Hⁿ → A'` to
`g ↦ φ (x (f ∘ g))` — restricts to a map of **continuous** cochain complexes
`C^•(H, A') ⟶ C^•(G, B')`.

The continuity is preserved because if `x` factors through `(H/U)ⁿ` for an open
normal `U ⊴ H` with values fixed by `U`, then the pushed cochain factors through
`(G/f⁻¹U)ⁿ` (with `f⁻¹U` open normal since `f` is continuous) and its values,
lying in the image of `φ`, are fixed by `f⁻¹U` by equivariance of `φ`.

This is the pull-back functoriality needed to assemble the map
`κ : colim_i C^•(Gᵢ, Aᵢ) → C^•(G, A)` of `blueprint.tex
\label{profinite-cohom:functor-limit}` at the continuous-cochain level, and the
finite-layer transition maps of `profinite-cohom:colim`.
-/

open Rep

variable {H : Type u} [Group H] [TopologicalSpace H]

omit [TopologicalSpace G] [TopologicalSpace H] in
/-- Pointwise evaluation of `groupCohomology.cochainsMap`: an induced cochain
`(cochainsMap f φ).f n` sends a cochain `x` to `g ↦ φ (x (f ∘ g))`. -/
theorem cochainsMap_f_hom_apply {A' : Rep k H} {B' : Rep k G}
    (f : G →* H) (φ : Rep.res f A' ⟶ B') (n : ℕ)
    (x : (Fin n → H) → A') (g : Fin n → G) :
    ((cochainsMap f φ).f n).hom x g = φ.hom (x (fun t => f (g t))) := by
  rw [cochainsMap_f_hom]
  rfl

/-- **Continuity is preserved under pull-back along a continuous group hom.**
If `x` is a continuous `n`-cochain of `A'` over `H` and `f : G →* H` is
continuous, then `(cochainsMap f φ).f n` applied to `x` is a continuous
`n`-cochain of `B'` over `G`. -/
-- blueprint.tex profinite-cohom:functor-limit (κᵢ preserves continuous cochains)
theorem contCochainsMap_mem {A' : Rep k H} {B' : Rep k G}
    (f : G →* H) (hf : Continuous f) (φ : Rep.res f A' ⟶ B') (n : ℕ)
    (x : (Fin n → H) → A') (hx : x ∈ contCochainSubmodule A' n) :
    ((cochainsMap f φ).f n).hom x ∈ contCochainSubmodule B' n := by
  obtain ⟨U, hc, hv⟩ := mem_contCochainSubmodule.mp hx
  -- `V = f⁻¹ U` is open normal in `G`.
  let V : OpenNormalSubgroup G :=
    { toSubgroup := (U : Subgroup H).comap f
      isOpen' := by
        have : IsOpen ((U : Subgroup H).comap f : Set G) := by
          rw [Subgroup.coe_comap]
          exact U.isOpen.preimage hf
        exact this
      isNormal' := Subgroup.Normal.comap U.isNormal' f }
  have hmemV : ∀ {g : G}, g ∈ V → f g ∈ U := by
    intro g hg
    have hg' : g ∈ (U : Subgroup H).comap f := hg
    exact Subgroup.mem_comap.mp hg'
  refine mem_contCochainSubmodule.mpr ⟨V, ?_, ?_⟩
  · -- constant on cosets of `Vⁿ`
    intro σ u hu
    rw [cochainsMap_f_hom_apply, cochainsMap_f_hom_apply]
    refine congrArg φ.hom ?_
    have : (fun t => f ((σ * u) t)) = (fun t => f (σ t)) * (fun t => f (u t)) := by
      funext t; simp [map_mul]
    rw [this, hc _ _ (fun i => hmemV (hu i))]
  · -- values fixed by `V`
    intro σ g hg
    rw [cochainsMap_f_hom_apply]
    -- `B'.ρ g (φ v) = φ ((res f A').ρ g v) = φ (A'.ρ (f g) v) = φ v`
    rw [← Rep.hom_comm_apply φ g (x (fun t => f (σ t))), Rep.coe_res_obj_ρ',
      hv _ _ (hmemV hg)]

/-- The underlying restricted linear map `C^n(H, A') → C^n(G, B')` induced by a
continuous group hom `f : G →* H` and a coefficient morphism `φ`. -/
-- blueprint.tex profinite-cohom:functor-limit (κᵢ at cochain level, degree `n`)
@[implicit_reducible]
noncomputable def contCochainsMapMap {A' : Rep k H} {B' : Rep k G}
    (f : G →* H) (hf : Continuous f) (φ : Rep.res f A' ⟶ B') (n : ℕ) :
    contCochainSubmodule A' n →ₗ[k] contCochainSubmodule B' n :=
  (((cochainsMap f φ).f n).hom).restrict (contCochainsMap_mem f hf φ n)

/-- **Pull-back of continuous cochains along a continuous group hom.** Given a
continuous `f : G →* H` and a coefficient morphism `φ : Rep.res f A' ⟶ B'`, the
discrete map `groupCohomology.cochainsMap f φ` restricts to a chain map of the
continuous cochain complexes `C^•(H, A') ⟶ C^•(G, B')`. -/
-- blueprint.tex profinite-cohom:functor-limit (the maps κᵢ on continuous cochains)
@[implicit_reducible]
noncomputable def contCochainsMap {A' : Rep k H} {B' : Rep k G}
    (f : G →* H) (hf : Continuous f) (φ : Rep.res f A' ⟶ B') :
    contCochainComplex A' ⟶ contCochainComplex B' where
  f n := ModuleCat.ofHom (contCochainsMapMap f hf φ n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hdA : (contCochainComplex A').d i (i + 1) = contCoboundary A' i :=
      CochainComplex.of_d _ _ i
    have hdB : (contCochainComplex B').d i (i + 1) = contCoboundary B' i :=
      CochainComplex.of_d _ _ i
    rw [hdA, hdB]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    -- Both sides reduce to the discrete chain-map square `cochainsMap.comm`.
    have key := (cochainsMap f φ).comm i (i + 1)
    rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at key
    have hkey := congrArg (fun ψ => (ModuleCat.Hom.hom ψ) x.val) key
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hkey
    -- Unfold both restricted maps.
    simp only [
      contCoboundary, contCoboundaryMap, contCochainsMapMap]
    exact hkey

@[simp]
theorem contCochainsMap_f {A' : Rep k H} {B' : Rep k G}
    (f : G →* H) (hf : Continuous f) (φ : Rep.res f A' ⟶ B') (n : ℕ) :
    (contCochainsMap f hf φ).f n = ModuleCat.ofHom (contCochainsMapMap f hf φ n) := rfl

@[simp]
theorem contCochainsMap_f_hom_apply {A' : Rep k H} {B' : Rep k G}
    (f : G →* H) (hf : Continuous f) (φ : Rep.res f A' ⟶ B') (n : ℕ)
    (x : contCochainSubmodule A' n) (g : Fin n → G) :
    (((contCochainsMap f hf φ).f n).hom x).val g = φ.hom (x.val (fun t => f (g t))) := by
  change (((cochainsMap f φ).f n).hom x.val) g = _
  rw [cochainsMap_f_hom_apply]

/-! ### `contCochainComplexMap` — the general φ+coeff pushforward, named alias

The general continuous inhomogeneous cochain pushforward requested by the
general-naturality bridge tasks (`profinite-cohom-1-2-1-1-2-4-1-{2,3}`) is
*already* provided by `contCochainsMap` above (its source `contCochainComplex A'`
and target `contCochainComplex B'` are the continuous inhomogeneous cochain
complexes, and its underlying degreewise map is `groupCohomology.cochainsMap φ cf`
codRestricted to `contCochainSubmodule` via `contCochainsMap_mem`). Rather than
reintroduce the same construction, we expose it under the name and argument order
(`φ hφ cf`) those downstream statements are written against. Being an `abbrev`,
it is definitionally `contCochainsMap`, so every `contCochainsMap*` lemma applies
verbatim. -/

/-- **General continuous inhomogeneous cochain pushforward** (`φ + coeff`), the
name the downstream general-naturality lemmas use. For a continuous group hom
`φ : G →* H` between profinite groups and a coefficient morphism
`cf : Rep.res φ A' ⟶ B'` (an `Action`/`Rep`-morphism along the restriction), this
is the morphism of continuous inhomogeneous cochain complexes
`C^•(H, A') ⟶ C^•(G, B')` given by `groupCohomology.cochainsMap φ cf`
(precomposition `f ↦ cf ∘ f ∘ φⁿ`) codRestricted to `contCochainSubmodule`.
It is a definitional alias of `contCochainsMap`. -/
-- blueprint.tex profinite-cohom:colim (general φ+coeff continuous cochain pushforward)
noncomputable abbrev contCochainComplexMap {A' : Rep k H} {B' : Rep k G}
    (φ : G →* H) (hφ : Continuous φ) (cf : Rep.res φ A' ⟶ B') :
    contCochainComplex A' ⟶ contCochainComplex B' :=
  contCochainsMap φ hφ cf

/-- **Continuity witness** for `contCochainComplexMap`: the pushforward
`groupCohomology.cochainsMap φ cf` of a continuous cochain is continuous, which
is what the degreewise `codRestrict` into `contCochainSubmodule` consumes.
Alias of `contCochainsMap_mem`. -/
-- blueprint.tex profinite-cohom:colim (the pushforward of a continuous cochain is continuous)
theorem contCochainComplexMap_mem {A' : Rep k H} {B' : Rep k G}
    (φ : G →* H) (hφ : Continuous φ) (cf : Rep.res φ A' ⟶ B') (n : ℕ)
    (x : (Fin n → H) → A') (hx : x ∈ contCochainSubmodule A' n) :
    ((cochainsMap φ cf).f n).hom x ∈ contCochainSubmodule B' n :=
  contCochainsMap_mem φ hφ cf n x hx

/-- **Degreewise evaluation formula** for `contCochainComplexMap`:
`(contCochainComplexMap φ hφ cf).f n c) g = cf ((c) (fun i => φ (g i)))`, the
precomposition `f ↦ cf ∘ f ∘ φⁿ` on the nose. Alias of
`contCochainsMap_f_hom_apply`. -/
-- blueprint.tex profinite-cohom:colim (degreewise formula of the general pushforward)
theorem contCochainComplexMap_f_apply {A' : Rep k H} {B' : Rep k G}
    (φ : G →* H) (hφ : Continuous φ) (cf : Rep.res φ A' ⟶ B') (n : ℕ)
    (c : contCochainSubmodule A' n) (g : Fin n → G) :
    (((contCochainComplexMap φ hφ cf).f n).hom c).val g
      = cf.hom (c.val (fun i => φ (g i))) :=
  contCochainsMap_f_hom_apply φ hφ cf n c g

end GroupHomFunctoriality

section ColimitUniversalProperty

open CategoryTheory.Limits Rep

/-!
## Chain-level colimit description (`profinite-cohom:colim`, chain level)

Consuming the finite-layer cochain diagram `finiteLayerCochainSystem M` and the
pullback cocone `finiteLayerCochainCocone M` (apex `contCochainComplex M`), this
section states — and defers the proof of — the blueprint's chain-level assertion
that `Θ : colim_U C^•(G ⧸ U, M^U) → C^•(G, M)` is an isomorphism of complexes,
i.e. `finiteLayerCochainCocone M` is a colimit cocone. Per the blueprint proof
the argument is degreewise: each leg is injective (`G^n ↠ (G/U)^n` surjective,
`M^U ↪ M` injective), the union of the leg images is all continuous cochains
(each continuous cochain factors through a finite layer by its very definition /
discreteness of `M`), and the index category `(OpenNormalSubgroup G)ᵒᵖ` is
filtered, so filtered exactness upgrades the degreewise statement to a colimit of
complexes.
-/

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable (M : Rep.{u} k G)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Degreewise injectivity of the pullback legs** (`Θⁿ` injective, first half of
`profinite-cohom:colim`): a nonzero finite-layer `n`-cochain on `(G ⧸ U)^n` with
values in `M^U` pulls back to a nonzero continuous cochain on `G^n`, because
`G^n ↠ (G ⧸ U)^n` is surjective and `M^U ↪ M` is injective. -/
-- blueprint.tex profinite-cohom:colim (injectivity of Θⁿ: each leg is injective)
theorem contCochainInflation_f_injective (U : OpenNormalSubgroup G) (n : ℕ) :
    Function.Injective ((contCochainInflation (M := M) U).f n).hom := by
  intro c₁ c₂ h
  -- Take underlying values: the two continuous cochains agree in `C^n(G, M)`.
  have hval : ((canonicalChainInf (U : Subgroup G)).f n).hom c₁
      = ((canonicalChainInf (U : Subgroup G)).f n).hom c₂ := congrArg Subtype.val h
  -- Compare `c₁` and `c₂` coset-by-coset, lifting each coset to a group element.
  funext τ
  choose σ hσ using fun i => QuotientGroup.mk'_surjective (U : Subgroup G) (τ i)
  have hστ : (fun t => (QuotientGroup.mk' (U : Subgroup G)) (σ t)) = τ := funext hσ
  -- Evaluate the equal cochains at the chosen lift `σ`.
  have h1 := congrFun hval σ
  rw [canonicalChainInf, cochainsMap_f_hom_apply, cochainsMap_f_hom_apply, hστ] at h1
  -- `quotientToInvariants_lift` is the inclusion `M^U ↪ M`, i.e. `Subtype.val`.
  exact Subtype.ext h1

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Degreewise surjectivity onto continuous cochains** (`Θⁿ` surjective, second
half of `profinite-cohom:colim`): every continuous `n`-cochain `f` on `G^n`
(witnessed by some open normal `U₀` via `contCochainSubmodule`) lies in the image
of the `U₀`-leg. For a discrete `M` over the compact `G` this is exactly the
finite-image factoring of the blueprint. -/
-- blueprint.tex profinite-cohom:colim (surjectivity of Θⁿ: every continuous cochain factors)
theorem contCochain_mem_range_contCochainInflation (n : ℕ)
    (f : contCochain M n) :
    ∃ U : OpenNormalSubgroup G,
      f ∈ LinearMap.range ((contCochainInflation (M := M) U).f n).hom := by
  -- `f`'s continuity witness supplies an open normal `U₀` on which `f` is
  -- constant on cosets and takes `U₀`-fixed values (`profinite-cohom:colim`).
  obtain ⟨U₀, hc, hv⟩ := mem_contCochainSubmodule.mp f.property
  refine ⟨U₀, ?_⟩
  -- Build the finite-layer cochain `c : (G ⧸ U₀)^n → M^{U₀}` by picking coset
  -- representatives; constancy makes the value independent of the choice, and
  -- value-fixedness places it in the invariants `M^{U₀}`.
  refine ⟨fun x => ⟨f.val (fun i => (x i).out), fun g => hv _ (g : G) g.2⟩, ?_⟩
  -- The `U₀`-leg applied to `c` recovers `f`.
  apply Subtype.ext
  funext σ
  -- Unfold the leg: `(leg c).val σ = (c (fun i ↦ ⟦σ i⟧)).val = f (fun i ↦ (⟦σ i⟧).out)`.
  change f.val (fun i => (QuotientGroup.mk (σ i) : G ⧸ (U₀ : Subgroup G)).out) = f.val σ
  -- The representative `(⟦σ i⟧).out` differs from `σ i` by an element of `U₀`.
  have hu : ∀ i, (σ i)⁻¹ * (QuotientGroup.mk (σ i) : G ⧸ (U₀ : Subgroup G)).out ∈ U₀ := by
    intro i
    exact QuotientGroup.eq.mp (Quotient.out_eq _).symm
  have hrw : (fun i => (QuotientGroup.mk (σ i) : G ⧸ (U₀ : Subgroup G)).out)
      = σ * (fun i => (σ i)⁻¹ * (QuotientGroup.mk (σ i) : G ⧸ (U₀ : Subgroup G)).out) := by
    funext i; simp [mul_inv_cancel_left]
  rw [hrw, hc σ _ hu]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Degreewise colimit of the finite-layer cochain legs** (`profinite-cohom:colim`
at a fixed cohomological degree `n`): for every `n : ℕ`, the degree-`n` cocone of
the finite-layer cochain diagram — i.e. the cocone obtained by evaluating
`finiteLayerCochainCocone M` in degree `n`, with apex `(contCochainComplex M).X n`
and legs `(contCochainInflation U.unop).f n` — is a colimit in `ModuleCat k`.

The index category `(OpenNormalSubgroup G)ᵒᵖ` is filtered, each leg is injective
(`contCochainInflation_f_injective`) and the legs are jointly surjective
(`contCochain_mem_range_contCochainInflation`). Since the forgetful functor
`forget (ModuleCat k)` reflects filtered colimits, it suffices to recognize the
Type-level cocone as a filtered colimit, which is exactly Mathlib's
`Types.FilteredColimit.isColimitOf'` (jointly surjective legs + leg injectivity).
This is the degreewise input the chain-level `isColimit_finiteLayerCochainCocone`
assembles across all degrees. -/
-- blueprint.tex profinite-cohom:colim (degree-n colimit: each cocone of legs is a colimit)
theorem isColimit_finiteLayerCochainCocone_eval (n : ℕ) :
    Nonempty (CategoryTheory.Limits.IsColimit
      ((HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n).mapCocone
        (finiteLayerCochainCocone M))) := by
  classical
  refine ⟨CategoryTheory.Limits.isColimitOfReflects (CategoryTheory.forget (ModuleCat k)) ?_⟩
  refine CategoryTheory.Limits.Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · -- joint surjectivity of the legs
    intro x
    obtain ⟨U, y, hy⟩ := contCochain_mem_range_contCochainInflation M n x
    exact ⟨Opposite.op U, y, hy.symm⟩
  · -- injectivity of each leg
    intro U x y hxy
    refine ⟨U, 𝟙 U, ?_⟩
    have := contCochainInflation_f_injective M U.unop n hxy
    simp only [CategoryTheory.Functor.map_id]
    exact this

-- The discreteness hypothesis `hM` is part of the blueprint statement (kept verbatim from the
-- port source); the chain-level argument consumes it only through the degreewise input
-- `isColimit_finiteLayerCochainCocone_eval`, which does not need it, so the binder is unused.
set_option linter.unusedVariables false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Chain-level colimit description** (`profinite-cohom:colim` at the level of
cochain complexes): for a profinite group `G` and a discrete `G`-module `M`, the
pullback cocone `finiteLayerCochainCocone M` (with apex `contCochainComplex M`)
is a colimit cocone. Equivalently the natural map
`Θ : colim_U C^•(G ⧸ U, M^U) → C^•(G, M)` is an isomorphism of complexes. This
is the chain-level input from which the cohomology-level
`isColimit_finiteLayerCocone` follows by filtered exactness. -/
-- blueprint.tex profinite-cohom:colim (chain level: Θ is an isomorphism of complexes)
theorem isColimit_finiteLayerCochainCocone (hM : IsDiscrete M) :
    Nonempty (IsColimit (finiteLayerCochainCocone M)) :=
  -- Colimits in `CochainComplex (ModuleCat k) ℕ` are computed and reflected
  -- degreewise via evaluation (`HomologicalComplex.isColimitOfEval`); the
  -- degree-`n` evaluated cocone is a colimit by the degreewise input
  -- `isColimit_finiteLayerCochainCocone_eval` (17-3-2-1-2-3-1).
  ⟨HomologicalComplex.isColimitOfEval _ _
    (fun n => (isColimit_finiteLayerCochainCocone_eval M n).some)⟩

end ColimitUniversalProperty

section Assembly

open CategoryTheory.Limits Rep

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Profinite continuous cohomology** `Hⁿ_cont(G, M)` of a discrete
`G`-module `M` over a profinite group `G`, defined — faithfully to the blueprint
`profinite-cohom:colim` — as the homology of the *continuous* cochain complex
`C^•(G, M)`.

This is deliberately **not** Mathlib's abstract `groupCohomology M n`
(`= (inhomogeneousCochains M).homology n`). For a genuinely profinite `G` the two
differ: with `A = ℚ/ℤ`, `G = Ẑ` (trivial action),
`H¹_cont(Ẑ, ℚ/ℤ) = Hom_cont(Ẑ, ℚ/ℤ) = ℚ/ℤ`, strictly smaller than the abstract
`H¹(Ẑ_abstract, ℚ/ℤ) = Hom(Ẑ_abstract, ℚ/ℤ) = groupCohomology (ℚ/ℤ) 1`. The old
`contCochainInclusion_quasiIso` / `contCohomologyIso` claimed an isomorphism onto
that abstract apex and were therefore false; they have been removed in favour of
this definitional apex, which matches the continuous colimit description
`isColimit_finiteLayerCocone` in `Colimit.lean`.

The continuous chain-level colimit description `colim_U C^•(G ⧸ U, M^U) ≅
C^•(G, M)` is `isColimit_finiteLayerCochainCocone` (above); passing to homology
(filtered colimits commute with homology) yields
`colim_U Hⁿ(G ⧸ U, M^U) ≅ Hⁿ_cont(G, M)`, faithful to `profinite-cohom:colim`. -/
-- blueprint.tex profinite-cohom:colim (Hⁿ_cont(G, M) := homology of continuous cochains)
noncomputable abbrev contCohomology (M : Rep.{u} k G) (n : ℕ) : ModuleCat.{u} k :=
  (contCochainComplex M).homology n

end Assembly

end CFT.ProfiniteCohomology
