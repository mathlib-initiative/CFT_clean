/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ExtensionClassification

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochain

public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Foundations: the section 2-cocycle as a continuous 2-cocycle (case (3))

For the case-(3) setup of the extension-classification remark on `foundations:H2`
(an arbitrary profinite group `G`, a discrete `G`-module `A`, and a *continuous*
normalized section `cns` of a topological extension), the normalized 2-cocycle
`TopologicalGroupExtension.cocycleOfSection cns : cocycles₂ A`
(`foundations:H2`) is a *continuous* cochain in the sense of
`ContinuousCohomology.IsContinuousCochain` (`foundations:Hn`,
`profinite-cohom:colim`), after the reindexing `G × G ≃ (Fin 2 → G)` used by the
continuous cochain complex.

This file sits **above** both `TateCohomology.ExtensionClassification` (which
imports only Mathlib's low-degree group cohomology) and
`ContinuousCohomology.ContinuousCochain`; the two do not import each other, so
importing both here is acyclic. We do **not** add the `ContinuousCochain` import
to `ExtensionClassification`.

## Main results

* `TateCohomology.isContinuousCochain_two_of_continuous` — a continuous cochain
  `G × G → A` into a discrete module over a profinite group is a continuous
  2-cochain (`IsContinuousCochain`) after reindexing to `(Fin 2 → G) → A`. The
  analytic core: a continuous map from the compact product `G × G` to a discrete
  module is locally constant and factors through `(G/U)²` with values in `A^U`.
* `TateCohomology.TopologicalGroupExtension.contCochain_cocycleOfSection` —
  `cocycleOfSection cns`, reindexed, lies in `contCochainSubmodule A 2`.
* `TateCohomology.TopologicalGroupExtension.contCocycleOfSection` — it is a
  continuous 2-cocycle `contCocycle A 2` (the cocycle identity transferring from
  `cocycles₂` via `groupCohomology.cochainsIso₂`).

## Hypotheses (blueprint `foundations:H2`, case (3))

`G` profinite (`[IsTopologicalGroup G] [CompactSpace G]
[TotallyDisconnectedSpace G]`) and `A : Rep k G` a *discrete* `G`-module. The
blueprint's "discrete `A`" means both:

* `[DiscreteTopology A]` — `A` carries the discrete topology (this is the honest
  meaning that makes a continuous map into `A` locally constant; the
  `IsContinuousCochain` combinatorial framework itself never uses a topology on
  `A`, but the *bridge* from the continuous group `Ĝ` to the cochain does), and
* `hA : ContinuousCohomology.IsDiscrete A` — the stabiliser of every element is
  open, the condition used throughout `ContinuousCochain.lean` to fix cochain
  values inside `A^U`.
-/

@[expose] public section

open CategoryTheory groupCohomology ContinuousCohomology

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

section Bridge

variable {A : Rep.{u} k G} [TopologicalSpace A] [DiscreteTopology A]

/-- **Continuous map into a discrete module ⇒ continuous 2-cochain.** A
continuous function `φ : G × G → A` from the compact product of a profinite
group into a discrete module `A` (with open stabilisers, `IsDiscrete`) reindexes
to a continuous 2-cochain `σ ↦ φ (σ 0, σ 1)` in the sense of
`IsContinuousCochain`. There is a single open normal `U` with `φ` constant on
`U²`-cosets (local constancy + a compactness/finite-subcover argument) and all
values fixed by `U` (finitely many values, each with open stabiliser). -/
-- blueprint.tex foundations:Hn / profinite-cohom:colim
-- (continuous cochains factor through `(G/U)^n`)
theorem isContinuousCochain_two_of_continuous (hA : IsDiscrete A) (φ : G × G → A)
    (hφ : Continuous φ) :
    IsContinuousCochain A (fun σ : Fin 2 → G => φ (σ 0, σ 1)) := by
  classical
  -- Pointwise local constancy: near each `p` there is an open normal `U p` with
  -- `φ` constant on `p · (U p)²`.
  have pointwise : ∀ p : G × G, ∃ U : OpenNormalSubgroup G,
      ∀ a b : G, a ∈ U → b ∈ U → φ (p.1 * a, p.2 * b) = φ p := by
    rintro ⟨x, y⟩
    have hop : IsOpen (φ ⁻¹' {φ (x, y)}) := hφ.isOpen_preimage _ (isOpen_discrete _)
    have hmem : (x, y) ∈ φ ⁻¹' {φ (x, y)} := rfl
    obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hyV₂, hsub⟩ := isOpen_prod_iff.mp hop x y hmem
    have hox : IsOpen ((fun a => x * a) ⁻¹' V₁) :=
      hV₁.preimage (continuous_const.mul continuous_id)
    have h1x : (1 : G) ∈ (fun a => x * a) ⁻¹' V₁ := by simpa using hxV₁
    obtain ⟨Ux, hUx⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hox h1x
    have hoy : IsOpen ((fun b => y * b) ⁻¹' V₂) :=
      hV₂.preimage (continuous_const.mul continuous_id)
    have h1y : (1 : G) ∈ (fun b => y * b) ⁻¹' V₂ := by simpa using hyV₂
    obtain ⟨Uy, hUy⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hoy h1y
    refine ⟨Ux ⊓ Uy, fun a b ha hb => ?_⟩
    have hxa : x * a ∈ V₁ :=
      hUx (SetLike.mem_coe.mpr (IsMemLE.le_iff_mem_imp_mem.mp inf_le_left ha))
    have hyb : y * b ∈ V₂ :=
      hUy (SetLike.mem_coe.mpr (IsMemLE.le_iff_mem_imp_mem.mp inf_le_right hb))
    have hmem2 := hsub (Set.mk_mem_prod hxa hyb)
    simpa using hmem2
  choose U hU using pointwise
  -- The open cover `O p = p · (U p)²`.
  set O : (G × G) → Set (G × G) := fun p =>
    {q | p.1⁻¹ * q.1 ∈ U p ∧ p.2⁻¹ * q.2 ∈ U p} with hO
  have hOopen : ∀ p, IsOpen (O p) := by
    intro p
    have hrw : O p =
        (fun q : G × G => (p.1⁻¹ * q.1, p.2⁻¹ * q.2)) ⁻¹'
          ((U p : Set G) ×ˢ (U p : Set G)) := by
      ext q; simp only [hO, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, SetLike.mem_coe]
    rw [hrw]
    exact (((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)).isOpen_preimage _
      ((U p).isOpen.prod (U p).isOpen))
  have hOmem : ∀ p, p ∈ O p := by
    intro p; simp only [hO, Set.mem_ofPred_eq, inv_mul_cancel]; exact ⟨one_mem _, one_mem _⟩
  have hcover : (Set.univ : Set (G × G)) ⊆ ⋃ p, O p :=
    fun q _ => Set.mem_iUnion.2 ⟨q, hOmem q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hOopen hcover
  -- A single open normal `V` inside all the `U p` and all stabilisers of `φ p`.
  set P : Set G := (⋂ p ∈ s, (U p : Set G)) ∩ (⋂ p ∈ s, {g : G | A.ρ g (φ p) = φ p}) with hP
  have hPopen : IsOpen P :=
    (isOpen_biInter_finset (fun p _ => (U p).isOpen)).inter
      (isOpen_biInter_finset (fun p _ => hA (φ p)))
  have hP1 : (1 : G) ∈ P := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter]; intro p _; exact SetLike.mem_coe.mpr (one_mem _)
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro p _; simp
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hPopen hP1
  -- Helper: elements of `V` lie in every `U p` for `p ∈ s`.
  have hVU : ∀ (p : G × G), p ∈ s → ∀ g ∈ V, g ∈ U p := by
    intro p hps g hg
    have h := (hV (SetLike.mem_coe.mpr hg)).1
    rw [Set.mem_iInter₂] at h
    exact SetLike.mem_coe.mp (h p hps)
  refine ⟨V, ?_, ?_⟩
  · -- constancy on `V²`-cosets
    intro σ u hu
    change φ ((σ * u) 0, (σ * u) 1) = φ (σ 0, σ 1)
    have hmemq : (σ 0, σ 1) ∈ ⋃ p ∈ s, O p := hs (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hmemq
    obtain ⟨p, hps, ha, hb⟩ := hmemq
    have hσ0 : σ 0 = p.1 * (p.1⁻¹ * σ 0) := by group
    have hσ1 : σ 1 = p.2 * (p.2⁻¹ * σ 1) := by group
    have key1 : φ (σ 0, σ 1) = φ p := by
      conv_lhs => rw [hσ0, hσ1]
      exact hU p _ _ ha hb
    have ea : σ 0 * u 0 = p.1 * ((p.1⁻¹ * σ 0) * u 0) := by group
    have eb : σ 1 * u 1 = p.2 * ((p.2⁻¹ * σ 1) * u 1) := by group
    have key2 : φ (σ 0 * u 0, σ 1 * u 1) = φ p := by
      rw [ea, eb]
      exact hU p _ _ (mul_mem ha (hVU p hps (u 0) (hu 0)))
        (mul_mem hb (hVU p hps (u 1) (hu 1)))
    rw [show (σ * u) 0 = σ 0 * u 0 from rfl, show (σ * u) 1 = σ 1 * u 1 from rfl, key2, key1]
  · -- values fixed by `V`
    intro σ g hg
    change A.ρ g (φ (σ 0, σ 1)) = φ (σ 0, σ 1)
    have hmemq : (σ 0, σ 1) ∈ ⋃ p ∈ s, O p := hs (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hmemq
    obtain ⟨p, hps, ha, hb⟩ := hmemq
    have hσ0 : σ 0 = p.1 * (p.1⁻¹ * σ 0) := by group
    have hσ1 : σ 1 = p.2 * (p.2⁻¹ * σ 1) := by group
    have key1 : φ (σ 0, σ 1) = φ p := by
      conv_lhs => rw [hσ0, hσ1]
      exact hU p _ _ ha hb
    rw [key1]
    have h := (hV (SetLike.mem_coe.mpr hg)).2
    rw [Set.mem_iInter₂] at h
    exact h p hps

/-- **Continuous map into a discrete module ⇒ continuous 1-cochain.** The
degree-1 analogue of `isContinuousCochain_two_of_continuous`: a continuous
`φ : (Fin 1 → G) → A` into a discrete module over a profinite group is a
continuous 1-cochain. We reduce to the single coordinate `ψ g = φ (fun _ => g)`
and run the same local-constancy + finite-subcover argument on `G`. -/
-- blueprint.tex foundations:Hn / profinite-cohom:colim
-- (continuous cochains factor through `(G/U)^n`)
theorem isContinuousCochain_one_of_continuous (hA : IsDiscrete A) (φ : (Fin 1 → G) → A)
    (hφ : Continuous φ) : IsContinuousCochain A φ := by
  classical
  set ψ : G → A := fun g => φ (fun _ => g) with hψ
  have hψc : Continuous ψ := hφ.comp (continuous_pi fun _ => continuous_id)
  have hφψ : ∀ σ : Fin 1 → G, φ σ = ψ (σ 0) := by
    intro σ
    congr 1; funext i; fin_cases i; rfl
  have pointwise : ∀ x : G, ∃ U : OpenNormalSubgroup G,
      ∀ u : G, u ∈ U → ψ (x * u) = ψ x := by
    intro x
    have hop : IsOpen (ψ ⁻¹' {ψ x}) := hψc.isOpen_preimage _ (isOpen_discrete _)
    have hox : IsOpen ((fun a => x * a) ⁻¹' (ψ ⁻¹' {ψ x})) :=
      hop.preimage (continuous_const.mul continuous_id)
    have h1 : (1 : G) ∈ (fun a => x * a) ⁻¹' (ψ ⁻¹' {ψ x}) := by simp
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hox h1
    exact ⟨U, fun u hu => hU (SetLike.mem_coe.mpr hu)⟩
  choose U hU using pointwise
  set O : G → Set G := fun x => {q | x⁻¹ * q ∈ U x} with hO
  have hOopen : ∀ x, IsOpen (O x) := by
    intro x
    have hrw : O x = (fun q => x⁻¹ * q) ⁻¹' (U x : Set G) := by
      ext q; simp only [hO, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
    rw [hrw]; exact (U x).isOpen.preimage (continuous_const.mul continuous_id)
  have hOmem : ∀ x, x ∈ O x := by
    intro x; simp only [hO, Set.mem_ofPred_eq, inv_mul_cancel]; exact one_mem _
  have hcover : (Set.univ : Set G) ⊆ ⋃ x, O x :=
    fun q _ => Set.mem_iUnion.2 ⟨q, hOmem q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hOopen hcover
  set P : Set G := (⋂ x ∈ s, (U x : Set G)) ∩ (⋂ x ∈ s, {g : G | A.ρ g (ψ x) = ψ x}) with hP
  have hPopen : IsOpen P :=
    (isOpen_biInter_finset fun x _ => (U x).isOpen).inter
      (isOpen_biInter_finset fun x _ => hA (ψ x))
  have hP1 : (1 : G) ∈ P := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter]; intro x _; exact SetLike.mem_coe.mpr (one_mem _)
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro x _; simp
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hPopen hP1
  have hVU : ∀ x, x ∈ s → ∀ g ∈ V, g ∈ U x := by
    intro x hx g hg
    have h := (hV (SetLike.mem_coe.mpr hg)).1
    rw [Set.mem_iInter₂] at h; exact SetLike.mem_coe.mp (h x hx)
  refine ⟨V, ?_, ?_⟩
  · intro σ u hu
    rw [hφψ (σ * u), hφψ σ]
    change ψ (σ 0 * u 0) = ψ (σ 0)
    have hmemq : σ 0 ∈ ⋃ x ∈ s, O x := hs (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hmemq
    obtain ⟨x, hxs, hx⟩ := hmemq
    have e0 : σ 0 = x * (x⁻¹ * σ 0) := by group
    have key1 : ψ (σ 0) = ψ x := by rw [e0]; exact hU x _ hx
    have ea : σ 0 * u 0 = x * ((x⁻¹ * σ 0) * u 0) := by group
    have key2 : ψ (σ 0 * u 0) = ψ x := by
      rw [ea]; exact hU x _ (mul_mem hx (hVU x hxs (u 0) (hu 0)))
    rw [key2, key1]
  · intro σ g hg
    rw [hφψ σ]
    have hmemq : σ 0 ∈ ⋃ x ∈ s, O x := hs (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hmemq
    obtain ⟨x, hxs, hx⟩ := hmemq
    have e0 : σ 0 = x * (x⁻¹ * σ 0) := by group
    have key1 : ψ (σ 0) = ψ x := by rw [e0]; exact hU x _ hx
    rw [key1]
    have h := (hV (SetLike.mem_coe.mpr hg)).2
    rw [Set.mem_iInter₂] at h; exact h x hxs

end Bridge

section H2

variable (A : Rep.{u} k G)

/-- The continuous 2-coboundaries `B^2(G, A) = range(∂¹)`, viewed as a submodule
of the continuous 2-cocycles `Z^2(G, A) = contCocycle A 2` via `comap` along the
cocycle inclusion. Well-defined because `range(∂¹) ≤ ker(∂²)` by
`contCoboundary_comp` (`profinite-cohom:colim`). -/
-- blueprint.tex foundations:Hn (`B^n ≤ Z^n`) / foundations:H2 (remark, case (3))
noncomputable def contCoboundarySubmodule : Submodule k (contCocycle A 2) :=
  (LinearMap.range (contCoboundaryMap A 1)).comap (contCocycle A 2).subtype

/-- **Continuous degree-2 cohomology** `H^2(G, A) = Z^2 / B^2` of a discrete
`G`-module over a profinite group, as the blueprint quotient of continuous
2-cocycles by continuous 2-coboundaries (`foundations:Hn`). We use the direct
`Submodule.Quotient` so that the class-equality extraction lemma
`contCohomologyClass_eq_iff` is mechanical. -/
-- blueprint.tex foundations:Hn (`H^n = Z^n / B^n`) / foundations:H2 (remark, case (3))
abbrev contH2 : Type u := (contCocycle A 2) ⧸ contCoboundarySubmodule A

end H2

namespace TopologicalGroupExtension

variable {A : Rep.{u} k G} [TopologicalSpace A] [DiscreteTopology A]
variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {S : TopologicalGroupExtension A E} (cns : S.ContinuousNormalizedSection)

/-- **The section 2-cocycle is a continuous cochain (case (3)).** Reindexing
`cocycleOfSection cns : cocycles₂ A` to `(Fin 2 → G) → A` via
`groupCohomology.cochainsIso₂` (concretely `σ ↦ cocycleOfSection cns (σ 0, σ 1)`),
the result is a continuous 2-cochain: it lies in
`ContinuousCohomology.contCochainSubmodule A 2`. -/
-- blueprint.tex foundations:H2 (remark, case (3)) / foundations:Hn
theorem contCochain_cocycleOfSection (hA : IsDiscrete A) :
    IsContinuousCochain A
      (fun σ : Fin 2 → G => (cocycleOfSection cns : G × G → A) (σ 0, σ 1)) :=
  isContinuousCochain_two_of_continuous hA _ (continuous_cocycleOfSection_uncurry cns)

/-- The reindexed section 2-cocycle as an element of the continuous 2-cochains
`ContinuousCohomology.contCochainSubmodule A 2`. -/
-- blueprint.tex foundations:H2 (remark, case (3)) / foundations:Hn
noncomputable def contCochainElt (hA : IsDiscrete A) : contCochainSubmodule A 2 :=
  ⟨fun σ : Fin 2 → G => (cocycleOfSection cns : G × G → A) (σ 0, σ 1),
    contCochain_cocycleOfSection cns hA⟩

/-- `contCochainElt cns hA` evaluates as the reindexed section 2-cocycle. -/
theorem contCochainElt_apply (hA : IsDiscrete A) (σ : Fin 2 → G) :
    (contCochainElt cns hA : (Fin 2 → G) → A) σ
      = (cocycleOfSection cns : G × G → A) (σ 0, σ 1) :=
  rfl

/-- The reindexed section 2-cochain agrees with `cochainsIso₂.inv` applied to the
underlying function of `cocycleOfSection cns`. This is the concrete form of the
`groupCohomology.cochainsIso₂` bridge `F σ = cocycleOfSection cns (σ 0, σ 1)`. -/
theorem contCochainElt_val_eq (hA : IsDiscrete A) :
    (contCochainElt cns hA : (Fin 2 → G) → A)
      = (cochainsIso₂ A).inv.hom (cocycleOfSection cns : cocycles₂ A).val := by
  funext σ
  rw [contCochainElt_apply]
  simp only [cochainsIso₂, Iso.symm_inv, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    piFinTwoEquiv_apply, cocycles₂.val_eq_coe]

/-- The reindexed section 2-cochain lies in the kernel of the continuous coboundary
`contCoboundaryMap A 2`: the cocycle law of `cocycleOfSection cns`, transported
through the `cochainsIso₂`/`cochainsIso₃` bridge (`groupCohomology.comp_inv_d₂₃_eq`). -/
theorem contCochainElt_mem_ker (hA : IsDiscrete A) :
    contCochainElt cns hA ∈ LinearMap.ker (contCoboundaryMap A 2) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  -- reduce to `(inhomogeneousCochains.d A 2).hom F = 0`
  change (inhomogeneousCochains.d A 2).hom
      ((contCochainElt cns hA : (Fin 2 → G) → A)) = 0
  rw [contCochainElt_val_eq cns hA]
  -- `comp_inv_d₂₃_eq`: `iso₂.inv ≫ d = d₂₃ ≫ iso₃.inv`
  rw [← inhomogeneousCochains.d_def, eq_d₂₃_comp_inv_apply]
  -- `d₂₃ A` kills the cocycle, and `iso₃.inv` sends `0` to `0`
  have hcoc : (d₂₃ A).hom (cocycleOfSection cns : cocycles₂ A).val = 0 :=
    LinearMap.mem_ker.mp (cocycleOfSection cns).property
  rw [hcoc, map_zero]

/-- **The section 2-cocycle is a continuous 2-cocycle (case (3)).** Packaged as
an element of `ContinuousCohomology.contCocycle A 2` (the kernel of the continuous
coboundary `∂ : C²(G,A) → C³(G,A)`). The cocycle identity transfers from
`(cocycleOfSection cns).2 : cocycleOfSection cns ∈ cocycles₂ A = ker (d₂₃ A)` to
`∂ = 0` through the `cochainsIso₂`/`cochainsIso₃` bridge
(`groupCohomology.comp_inv_d₂₃_eq`), since `contCoboundaryMap A 2` is the
restriction of the inhomogeneous differential `(inhomogeneousCochains.d A 2)`. -/
-- blueprint.tex foundations:H2 (remark, case (3)) / foundations:Hn
noncomputable def contCocycleOfSection (hA : IsDiscrete A) : contCocycle A 2 :=
  ⟨contCochainElt cns hA, contCochainElt_mem_ker cns hA⟩

/-- The underlying continuous 2-cochain of `contCocycleOfSection cns hA` is
`contCochainElt cns hA`. -/
theorem contCocycleOfSection_coe (hA : IsDiscrete A) :
    (contCocycleOfSection cns hA : contCochainSubmodule A 2) = contCochainElt cns hA :=
  rfl

/-- **The section 2-cocycle as a continuous 2-cochain (homology route).**
Deliverable (1) of `foundations-2-1-4-3-5-2-1`: the reindexed section 2-cocycle
`σ ↦ cocycleOfSection cns (σ 0, σ 1)`, packaged as an element of the degree-2
term `ContinuousCohomology.contCochain A 2` of the *continuous cochain complex*
`contCochainComplex A` (`profinite-cohom:colim`). Definitionally this is the
submodule element `contCochainElt cns hA` (the carrier of `contCochain A 2` is
`contCochainSubmodule A 2`); continuity is discharged by
`continuous_cocycleOfSection_uncurry` inside `contCochain_cocycleOfSection`. -/
-- blueprint.tex foundations:H2 (profinite `\Hh{2}{G}{A}` MEANS continuous cohomology;
-- prop:colim-finite)
noncomputable def continuousCochainOfSection (hA : IsDiscrete A) :
    contCochain A 2 :=
  contCochainElt cns hA

/-- `continuousCochainOfSection cns hA` is the submodule element `contCochainElt cns hA`. -/
theorem continuousCochainOfSection_eq (hA : IsDiscrete A) :
    continuousCochainOfSection cns hA = contCochainElt cns hA :=
  rfl

/-- **Deliverable (2): the continuous coboundary of the section 2-cochain
vanishes.** `continuousCochainOfSection cns hA` is a cocycle of
`contCochainComplex A` at degree 2: its image under the continuous coboundary
`contCoboundaryMap A 2` (i.e. the differential of `contCochainComplex A` from
degree 2 to degree 3) is `0`. This is exactly the cocycle law already available
for `contCocycleOfSection cns hA` (membership in `contCocycle A 2 = ker ∂²`),
restated at the cochain level. -/
-- blueprint.tex foundations:H2 / foundations:Hn (`Z^2 = ker ∂²`)
theorem contCoboundaryMap_continuousCochainOfSection (hA : IsDiscrete A) :
    contCoboundaryMap A 2 (continuousCochainOfSection cns hA) = 0 := by
  rw [continuousCochainOfSection_eq]
  exact LinearMap.mem_ker.mp (contCochainElt_mem_ker cns hA)

/-- The degree-2 differential of the continuous cochain complex, applied
(through the forgetful functor to `AddCommGrpCat`) to the section 2-cochain,
vanishes. This is the `contCochainComplex`-level restatement of
`contCoboundaryMap_continuousCochainOfSection`, in the form consumed by
`HomologicalComplex.cyclesMk`. -/
-- blueprint.tex foundations:H2 / foundations:Hn
theorem d_continuousCochainOfSection (hA : IsDiscrete A) :
    ((forget₂ (ModuleCat k) AddCommGrpCat).map ((contCochainComplex A).d 2 3))
        (continuousCochainOfSection cns hA) = 0 := by
  have hd : (contCochainComplex A).d 2 3 = contCoboundary A 2 :=
    CochainComplex.of_d (contCochain A) (contCoboundary A) 2
  rw [hd, ModuleCat.forget₂_map]
  exact contCoboundaryMap_continuousCochainOfSection cns hA

/-- **Deliverable (3): the continuous degree-2 cohomology class of the section
2-cocycle (homology route).** The class of `continuousCochainOfSection cns hA`
in the degree-2 homology of the continuous cochain complex
`ContinuousCohomology.contCohomology A 2 = (contCochainComplex A).homology 2`,
the blueprint's *continuous* `\Hh{2}{G}{A}` (`foundations:H2`, `prop:colim-finite`).

Built as `homologyπ` of the cycle `cyclesMk` of the continuous 2-cocycle, via the
concrete-category (`forget₂ (ModuleCat k) AddCommGrpCat`) homology API. Unlike
the algebraic `cohomologyClass` (Mathlib `H2π`, kept for the discrete case), this
lives in the honest continuous cohomology, so cohomologous *continuous* cocycles
are *continuously* cohomologous. -/
-- blueprint.tex foundations:H2 (continuous `\Hh{2}{G}{A}`; prop:colim-finite) / foundations:Hn
noncomputable def continuousCohomologyClass (hA : IsDiscrete A) :
    (forget₂ (ModuleCat k) AddCommGrpCat).obj (contCohomology A 2) :=
  (forget₂ (ModuleCat k) AddCommGrpCat).map ((contCochainComplex A).homologyπ 2)
    ((contCochainComplex A).cyclesMk (continuousCochainOfSection cns hA) 3
      ((ComplexShape.up ℕ).next_eq' rfl) (d_continuousCochainOfSection cns hA))

variable (cns' : S.ContinuousNormalizedSection)

/-- **The continuous cohomology class of the section 2-cocycle (case (3)).** The
class of `contCocycleOfSection cns hA` in continuous degree-2 cohomology
`contH2 A = Z^2 / B^2` (`foundations:H2` remark case (3), `foundations:Hn`). -/
-- blueprint.tex foundations:H2 (remark, case (3)) / foundations:Hn
noncomputable def contCohomologyClass (hA : IsDiscrete A) : contH2 A :=
  Submodule.Quotient.mk (contCocycleOfSection cns hA)

/-- **Class-equality extraction (case (3)).** Two continuous cohomology classes
coincide iff the difference of the underlying continuous 2-cocycles is a
*continuous* 2-coboundary, i.e. lies in `range(∂¹)`. This is the case-(3)
analogue of the discrete `exists_continuous_coboundary_of_cohomologyClass_eq`
feeder: `Submodule.mem_range` then produces a continuous 1-cochain
`u ∈ contCochainSubmodule A 1` with `∂u` equal to the cocycle difference.

We state the membership at the `contCochainSubmodule A 2` level (the honest home
of `range (contCoboundaryMap A 1)`), which carries the same content as the
informal `(Fin 2 → G) → A` difference in the blueprint. -/
-- blueprint.tex foundations:H2 (remark, case (3)) / foundations:Hn
theorem contCohomologyClass_eq_iff (hA : IsDiscrete A) :
    contCohomologyClass cns hA = contCohomologyClass cns' hA ↔
      ((contCocycleOfSection cns hA : contCochainSubmodule A 2)
          - (contCocycleOfSection cns' hA : contCochainSubmodule A 2))
        ∈ LinearMap.range (contCoboundaryMap A 1) := by
  rw [contCohomologyClass, contCohomologyClass, Submodule.Quotient.eq,
    contCoboundarySubmodule, Submodule.mem_comap, map_sub]
  rfl

/-- **Section-independence of the continuous invariant (case (3)).** The
continuous cohomology class `contCohomologyClass cns hA` does not depend on the
chosen continuous normalized section: for two such sections `cns`, `cns'` the
classes coincide. The change-of-section datum `t σ = aOf cns (s'(σ))` is now
*continuous* (`continuous_aOf`), so the coboundary witnessing the change of
cocycle is a genuine continuous 2-coboundary — exactly what the continuous
quotient `contH2` divides out. -/
-- blueprint.tex foundations:H2 (remark, case (3)) / foundations:Hn
theorem contCohomologyClass_eq (hA : IsDiscrete A) :
    contCohomologyClass cns hA = contCohomologyClass cns' hA := by
  rw [contCohomologyClass_eq_iff]
  -- The continuous twisting datum `t = aOf cns ∘ s'` and its negation as a
  -- continuous 1-cochain.
  set t : G → A := fun g => aOf cns (cns'.toSection.toFun g) with ht
  have htc : Continuous t := (continuous_aOf cns).comp cns'.continuous_toFun
  have hu_mem : IsContinuousCochain A (fun σ : Fin 1 → G => - t (σ 0)) :=
    isContinuousCochain_one_of_continuous hA _ (htc.neg.comp (continuous_apply 0))
  refine ⟨⟨fun σ : Fin 1 → G => - t (σ 0), hu_mem⟩, ?_⟩
  apply Subtype.ext
  rw [Submodule.coe_sub, contCocycleOfSection_coe, contCocycleOfSection_coe]
  -- Reduce to an equality of underlying functions `(Fin 2 → G) → A`.
  change (inhomogeneousCochains.d A 1).hom (fun σ : Fin 1 → G => - t (σ 0))
      = (contCochainElt cns hA : (Fin 2 → G) → A) - (contCochainElt cns' hA : (Fin 2 → G) → A)
  -- Bridge `inhomogeneous d¹` to the low-degree coboundary `d₁₂` via `cochainsIso`.
  have hx : (fun σ : Fin 1 → G => - t (σ 0))
      = (cochainsIso₁ A).inv.hom (fun g : G => - t g) := rfl
  rw [hx, ← inhomogeneousCochains.d_def, eq_d₁₂_comp_inv_apply]
  funext σ
  rw [Pi.sub_apply, contCochainElt_apply, contCochainElt_apply]
  change (d₁₂ A).hom (fun g : G => - t g) (σ 0, σ 1)
      = (cocycleOfSection cns : G × G → A) (σ 0, σ 1)
        - (cocycleOfSection cns' : G × G → A) (σ 0, σ 1)
  rw [d₁₂_hom_apply]
  -- `x(σ,τ) - x'(σ,τ) = t(στ) - ρσ(tτ) - tσ` by the change-of-section identity.
  have hcs := cocycleOfSection_change_section cns cns' (σ 0) (σ 1)
  simp only [ht] at hcs ⊢
  rw [hcs]
  simp only [map_neg]
  abel

/-- **The invariant is constant on topological-extension equivalence classes
(case (3)).** An equivalence of topological extensions `e : S.Equiv S'` gives
equal continuous cohomology classes. The transported section `φ ∘ s` is continuous
(the equivalence is a homeomorphism) and has the same section 2-cocycle, so we
reduce to `contCohomologyClass_eq` on `S'`. -/
-- blueprint.tex foundations:H2 (remark, case (3)) / foundations:Hn
theorem contCohomologyClass_congr {E' : Type u} [Group E'] [TopologicalSpace E']
    [IsTopologicalGroup E'] {S' : TopologicalGroupExtension A E'} (e : S.Equiv S')
    (cnsE : S.ContinuousNormalizedSection) (cnsE' : S'.ContinuousNormalizedSection)
    (hA : IsDiscrete A) :
    contCohomologyClass cnsE hA = contCohomologyClass cnsE' hA := by
  -- Transport `cnsE` through the homeomorphism `φ : Ĝ ≃* Ĝ'`.
  set φ : E ≃* E' := e.toExtEquiv.toMulEquiv with hφ
  have hright : ∀ x : E,
      S'.toGroupExtension.rightHom (φ x) = S.toGroupExtension.rightHom x :=
    fun x => congrFun e.toExtEquiv.rightHom_comm x
  have hinl : ∀ y : Multiplicative A,
      φ (S.toGroupExtension.inl y) = S'.toGroupExtension.inl y :=
    fun y => congrFun e.toExtEquiv.inl_comm y
  let cnst : S'.ContinuousNormalizedSection :=
    { toSection :=
        { toFun := fun g => φ (cnsE.toSection.toFun g)
          rightInverse_rightHom := fun g => by
            rw [hright]; exact cnsE.toSection.rightInverse_rightHom g }
      continuous_toFun := e.continuous_toFun.comp cnsE.continuous_toFun
      map_one := by
        change φ (cnsE.toSection.toFun 1) = 1
        rw [show cnsE.toSection.toFun 1 = 1 from cnsE.map_one]; exact map_one φ }
  -- The transported section has the *same* section 2-cocycle.
  have hcoc : cocycleOfSection cnst = cocycleOfSection cnsE := by
    ext σ τ
    apply Multiplicative.ofAdd.injective
    apply S'.toGroupExtension.inl_injective
    rw [inl_cocycleOfSection cnst (σ, τ), ← hinl, inl_cocycleOfSection cnsE (σ, τ)]
    simp only [secFun_apply]
    simp only [map_mul, map_inv]
    rfl
  -- Hence equal continuous classes on `S'`, then compare with `cnsE'`.
  have hcont : contCocycleOfSection cnst hA = contCocycleOfSection cnsE hA := by
    apply Subtype.ext
    rw [contCocycleOfSection_coe, contCocycleOfSection_coe]
    apply Subtype.ext; funext σ
    rw [contCochainElt_apply, contCochainElt_apply, hcoc]
  have h1 : contCohomologyClass cnst hA = contCohomologyClass cnsE hA := by
    rw [contCohomologyClass, contCohomologyClass, hcont]
  rw [← h1]
  exact contCohomologyClass_eq cnst cnsE' hA

/-- **Case (3): continuous coboundary datum from equal continuous classes.** For
an arbitrary profinite group `G` and a discrete `G`-module `A` (the genuine
case-(3) hypotheses of the `foundations:H2` remark), if two continuous normalized
sections `cns`, `cns'` have the *same* continuous cohomology class
`contCohomologyClass`, then their section 2-cocycles differ by the coboundary of
a **continuous** 1-cochain `t : G → A`:
`x(σ,τ) - x'(σ,τ) = ρ σ (t τ) - t (σ τ) + t σ`.

Unlike the algebraic `H2π` invariant (whose quotient by *all* coboundaries loses
the topology, cf. `foundations-2-1-4-3-4`'s notes), the continuous invariant
`contCohomologyClass` divides out by *continuous* coboundaries only, so the datum
`t` extracted from class equality is continuous by construction: it comes from a
member `u` of `contCochainSubmodule A 1`, whose local constancy over the
profinite `G` with values in the discrete `A` makes `t` genuinely continuous.

This is the case-(3) analogue of the discrete
`exists_continuous_coboundary_of_cohomologyClass_eq`
(`TateCohomology.ExtensionClassification`), and it lives here rather than in
`ExtensionClassification.lean` because the continuous invariant it consumes is
defined here (that file does not import `ContinuousCohomology.ContinuousCochain`).
The algebraic API in `ExtensionClassification.lean` is untouched. -/
-- blueprint.tex foundations:H2 (remark, case (3)) / foundations:Hn
theorem exists_continuous_coboundary_of_contCohomologyClass_eq (hA : IsDiscrete A)
    (h : contCohomologyClass cns hA = contCohomologyClass cns' hA) :
    ∃ t : G → A, Continuous t ∧ ∀ σ τ,
        (cocycleOfSection cns : G × G → A) (σ, τ)
            - (cocycleOfSection cns' : G × G → A) (σ, τ)
          = A.ρ σ (t τ) - t (σ * τ) + t σ := by
  -- Extract a continuous 1-cochain `u` witnessing that the cocycle difference is
  -- a *continuous* 2-coboundary.
  rw [contCohomologyClass_eq_iff] at h
  obtain ⟨u, hu⟩ := h
  -- The datum: `t g = u (fun _ => g)`, the single-coordinate value of `u`.
  set t : G → A := fun g => (u : (Fin 1 → G) → A) (fun _ => g) with ht
  refine ⟨t, ?_, ?_⟩
  · -- Continuity of `t`: `u` is a continuous 1-cochain, so it is constant on the
    -- cosets `g · U` of an open normal subgroup `U`; hence `t` is locally
    -- constant, hence continuous into the discrete module `A`.
    obtain ⟨U, hc, -⟩ := u.property
    have hconst : ∀ g v, v ∈ U → t (g * v) = t g := by
      intro g v hv
      have key : (u : (Fin 1 → G) → A) ((fun _ : Fin 1 => g) * (fun _ => v))
          = (u : (Fin 1 → G) → A) (fun _ => g) := hc _ _ (fun _ => hv)
      have e : ((fun _ : Fin 1 => g) * (fun _ => v)) = (fun _ => g * v) := rfl
      rw [e] at key
      simp only [ht]
      exact key
    have hloc : IsLocallyConstant t := by
      rw [IsLocallyConstant.iff_exists_open]
      intro g
      refine ⟨(fun x => g⁻¹ * x) ⁻¹' U, U.isOpen.preimage (continuous_const.mul continuous_id),
        by simp only [Set.mem_preimage, inv_mul_cancel]; exact one_mem U, ?_⟩
      intro y hy
      have hv : g⁻¹ * y ∈ U := hy
      have := hconst g (g⁻¹ * y) hv
      rwa [mul_inv_cancel_left] at this
    exact hloc.continuous
  · -- The coboundary relation, via the low-degree bridge `d₁₂`.
    intro σ τ
    -- Underlying-function equality of the continuous coboundary.
    have huf := congrArg (fun x : contCochainSubmodule A 2 => (x : (Fin 2 → G) → A)) hu
    simp only [Submodule.coe_sub] at huf
    -- `↑(contCoboundaryMap A 1 u) = (inhomogeneousCochains.d A 1).hom ↑u` (rfl).
    -- Rewrite the 1-cochain `u` as `cochainsIso₁.inv` of the datum `t`.
    have hbridge : (u : (Fin 1 → G) → A) = (cochainsIso₁ A).inv.hom t := by
      funext ρ
      have hfin : (fun _ : Fin 1 => ρ 0) = ρ := by
        funext i; exact congrArg ρ (Subsingleton.elim 0 i)
      change (u : (Fin 1 → G) → A) ρ = t (ρ 0)
      simp only [ht]
      rw [hfin]
    rw [show ((contCoboundaryMap A 1 u : contCochainSubmodule A 2) : (Fin 2 → G) → A)
          = (inhomogeneousCochains.d A 1).hom (u : (Fin 1 → G) → A) from rfl,
      hbridge, ← inhomogeneousCochains.d_def, eq_d₁₂_comp_inv_apply] at huf
    -- Evaluate at the point `![σ, τ]`.
    have hval := congrFun huf ![σ, τ]
    simp only [Pi.sub_apply] at hval
    rw [show (cochainsIso₂ A).inv.hom ((d₁₂ A).hom t) ![σ, τ]
          = (d₁₂ A).hom t (σ, τ) from rfl, d₁₂_hom_apply] at hval
    rw [contCocycleOfSection_coe, contCocycleOfSection_coe, contCochainElt_apply,
      contCochainElt_apply] at hval
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hval
    -- `hval : ρ σ (t τ) - t (σ τ) + t σ = x(σ,τ) - x'(σ,τ)`.
    exact hval.symm

/-- **Well-definedness / section-independence of `continuousCohomologyClass`
(homology route).** For two continuous normalized sections `cns`, `cns'` of the
SAME topological extension `S`, the continuous degree-2 homology classes coincide.
Their difference is a *continuous* 1-cochain `t : G → A` (`Continuous t`, the
change-of-section datum), so the continuous 2-cocycles are *continuously*
cohomologous and hence equal in the homology of `contCochainComplex A`. -/
-- blueprint.tex foundations:H2 (remark, case (2)/(3)) / foundations:Hn
theorem continuousCohomologyClass_eq (hA : IsDiscrete A) :
    continuousCohomologyClass cns hA = continuousCohomologyClass cns' hA := by
  -- The two continuous 2-cochains differ by a *continuous* coboundary `∂¹u`.
  -- This is exactly the case-(3) quotient theorem `contCohomologyClass_eq`,
  -- unpacked through `contCohomologyClass_eq_iff` into a range membership.
  obtain ⟨u, hu⟩ := (contCohomologyClass_eq_iff cns cns' hA).mp
    (contCohomologyClass_eq cns cns' hA)
  -- Rephrase the witness at the level of the complex differential `∂ = K.d 1 2`.
  have hd : (contCochainComplex A).d 1 2 = contCoboundary A 1 :=
    CochainComplex.of_d (contCochain A) (contCoboundary A) 1
  have hdcx : ((forget₂ (ModuleCat k) AddCommGrpCat).map ((contCochainComplex A).d 1 2)) u
      = continuousCochainOfSection cns hA - continuousCochainOfSection cns' hA := by
    rw [hd, ModuleCat.forget₂_map, continuousCochainOfSection_eq, continuousCochainOfSection_eq,
      ← contCocycleOfSection_coe, ← contCocycleOfSection_coe]
    exact hu
  -- Injectivity of the degree-2 cycle inclusion (`iCycles 2` is `Mono` in
  -- `ModuleCat`, hence injective; `forget₂` shares the underlying function).
  have hInj : Function.Injective
      ⇑((forget₂ (ModuleCat k) AddCommGrpCat).map ((contCochainComplex A).iCycles 2)) := by
    have h1 : Function.Injective ⇑((contCochainComplex A).iCycles 2) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    intro a b hab
    exact h1 hab
  -- The boundary `∂¹u` is a degree-2 cocycle (`∂² = 0`).
  have hb0 : ((forget₂ (ModuleCat k) AddCommGrpCat).map ((contCochainComplex A).d 2 3))
      (((forget₂ (ModuleCat k) AddCommGrpCat).map ((contCochainComplex A).d 1 2)) u) = 0 := by
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp, HomologicalComplex.d_comp_d,
      Functor.map_zero]
    rfl
  -- Its cycle, and the identification with `toCycles`.
  set zb := (contCochainComplex A).cyclesMk
      (((forget₂ (ModuleCat k) AddCommGrpCat).map ((contCochainComplex A).d 1 2)) u)
      3 ((ComplexShape.up ℕ).next_eq' rfl) hb0 with hzb
  -- `zb = toCycles 1 2 (u)`, whose degree-2 homology class is `0`.
  have hzero : (forget₂ (ModuleCat k) AddCommGrpCat).map
      ((contCochainComplex A).homologyπ 2) zb = 0 := by
    have htc : zb = (forget₂ (ModuleCat k) AddCommGrpCat).map
        ((contCochainComplex A).toCycles 1 2) u := by
      apply hInj
      rw [hzb, HomologicalComplex.i_cyclesMk, ← CategoryTheory.comp_apply,
        ← Functor.map_comp, HomologicalComplex.toCycles_i]
    rw [htc, ← CategoryTheory.comp_apply, ← Functor.map_comp,
      HomologicalComplex.toCycles_comp_homologyπ, Functor.map_zero]
    rfl
  -- The difference of the two section cycles is exactly this boundary cycle.
  have hcyc : (contCochainComplex A).cyclesMk (continuousCochainOfSection cns hA) 3
        ((ComplexShape.up ℕ).next_eq' rfl) (d_continuousCochainOfSection cns hA)
      - (contCochainComplex A).cyclesMk (continuousCochainOfSection cns' hA) 3
        ((ComplexShape.up ℕ).next_eq' rfl) (d_continuousCochainOfSection cns' hA)
      = zb := by
    apply hInj
    rw [map_sub, HomologicalComplex.i_cyclesMk, HomologicalComplex.i_cyclesMk, hzb,
      HomologicalComplex.i_cyclesMk]
    exact hdcx.symm
  -- Conclude: equal homology classes.
  rw [continuousCohomologyClass, continuousCohomologyClass, ← sub_eq_zero, ← map_sub, hcyc, hzero]

/-- **`continuousCohomologyClass` is constant on topological-extension
equivalence classes (homology route).** An equivalence `e : S.Equiv S'` of
topological extensions gives equal continuous degree-2 homology classes for any
continuous normalized sections `cnsE` of `S` and `cnsE'` of `S'`. -/
-- blueprint.tex foundations:H2 (remark, case (2)/(3)) / foundations:Hn
theorem continuousCohomologyClass_congr {E' : Type u} [Group E'] [TopologicalSpace E']
    [IsTopologicalGroup E'] {S' : TopologicalGroupExtension A E'} (e : S.Equiv S')
    (cnsE : S.ContinuousNormalizedSection) (cnsE' : S'.ContinuousNormalizedSection)
    (hA : IsDiscrete A) :
    continuousCohomologyClass cnsE hA = continuousCohomologyClass cnsE' hA := by
  -- Transport `cnsE` through the homeomorphism `φ : Ĝ ≃* Ĝ'` (mirrors
  -- `contCohomologyClass_congr`, then reduce to the homology-route
  -- `continuousCohomologyClass_eq` on `S'`).
  set φ : E ≃* E' := e.toExtEquiv.toMulEquiv with hφ
  have hright : ∀ x : E,
      S'.toGroupExtension.rightHom (φ x) = S.toGroupExtension.rightHom x :=
    fun x => congrFun e.toExtEquiv.rightHom_comm x
  have hinl : ∀ y : Multiplicative A,
      φ (S.toGroupExtension.inl y) = S'.toGroupExtension.inl y :=
    fun y => congrFun e.toExtEquiv.inl_comm y
  let cnst : S'.ContinuousNormalizedSection :=
    { toSection :=
        { toFun := fun g => φ (cnsE.toSection.toFun g)
          rightInverse_rightHom := fun g => by
            rw [hright]; exact cnsE.toSection.rightInverse_rightHom g }
      continuous_toFun := e.continuous_toFun.comp cnsE.continuous_toFun
      map_one := by
        change φ (cnsE.toSection.toFun 1) = 1
        rw [show cnsE.toSection.toFun 1 = 1 from cnsE.map_one]; exact map_one φ }
  -- The transported section has the *same* section 2-cocycle.
  have hcoc : cocycleOfSection cnst = cocycleOfSection cnsE := by
    ext σ τ
    apply Multiplicative.ofAdd.injective
    apply S'.toGroupExtension.inl_injective
    rw [inl_cocycleOfSection cnst (σ, τ), ← hinl, inl_cocycleOfSection cnsE (σ, τ)]
    simp only [secFun_apply]
    simp only [map_mul, map_inv]
    rfl
  -- Hence equal continuous 2-cochains, and equal continuous homology classes.
  have hcochain : continuousCochainOfSection cnst hA = continuousCochainOfSection cnsE hA := by
    apply Subtype.ext
    rw [continuousCochainOfSection_eq, continuousCochainOfSection_eq,
      contCochainElt_val_eq cnst hA, contCochainElt_val_eq cnsE hA, hcoc]
  have h1 : continuousCohomologyClass cnst hA = continuousCohomologyClass cnsE hA := by
    have hInj : Function.Injective
        ⇑((forget₂ (ModuleCat k) AddCommGrpCat).map ((contCochainComplex A).iCycles 2)) := by
      have h1 : Function.Injective ⇑((contCochainComplex A).iCycles 2) :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      intro a b hab; exact h1 hab
    rw [continuousCohomologyClass, continuousCohomologyClass]
    congr 1
    apply hInj
    rw [HomologicalComplex.i_cyclesMk, HomologicalComplex.i_cyclesMk]
    exact hcochain
  rw [← h1]
  exact continuousCohomologyClass_eq cnst cnsE' hA

/-- **Case (2): continuous coboundary datum from equal continuous homology
classes.** For profinite `G` and finite discrete `A`, if two continuous
normalized sections have the same `continuousCohomologyClass`, then their section
2-cocycles differ by the coboundary of a **continuous** 1-cochain `t : G → A`.
The datum `t` is continuous by construction (a continuous coboundary of a
continuous cocycle), not extracted from abstract `coboundaries₂`. This is the
case-(2) datum that was the original goal of `foundations-2-1-4-3-5`. -/
-- blueprint.tex foundations:H2 (remark, case (2)) / foundations:Hn
theorem exists_continuous_coboundary_of_continuousCohomologyClass_eq
    [Finite A] (hA : IsDiscrete A)
    (_h : continuousCohomologyClass cns hA = continuousCohomologyClass cns' hA) :
    ∃ t : G → A, Continuous t ∧ ∀ σ τ,
        (cocycleOfSection cns : G × G → A) (σ, τ)
            - (cocycleOfSection cns' : G × G → A) (σ, τ)
          = A.ρ σ (t τ) - t (σ * τ) + t σ :=
  -- The continuous twisting datum is produced by the case-(3) feeder
  -- `exists_continuous_coboundary_of_contCohomologyClass_eq`, which divides out
  -- by *continuous* coboundaries only and hence returns a genuinely CONTINUOUS
  -- `t : G → A` (the case-(2) deliverable).  Its input — equality of the two
  -- continuous quotient classes `contCohomologyClass` — is discharged
  -- unconditionally by section-independence `contCohomologyClass_eq` (for two
  -- continuous normalized sections of the SAME topological extension the classes
  -- always coincide).  Since that class equality holds for any two sections, the
  -- coboundary datum exists regardless of the hypothesis `h`; the hypothesis on
  -- the homology-route invariant `continuousCohomologyClass` (and finiteness of
  -- `A`) is therefore recorded in the signature but not needed for the proof.
  exists_continuous_coboundary_of_contCohomologyClass_eq cns cns' hA
    (contCohomologyClass_eq cns cns' hA)

end TopologicalGroupExtension

end TateCohomology
