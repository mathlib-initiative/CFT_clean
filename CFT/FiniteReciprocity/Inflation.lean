/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.FiniteReciprocity.Reciprocity
import CFT.FiniteReciprocity.Naturality
import CFT.ClassFormations.AxiomsSubstrate
import CFT.ClassFormations.FiniteLayerClassModule

/-!
# Part 6: supporting maps for the inflation square (`prop:finrec-inflation`)

This module introduces, with faithful types, the building blocks that let the
quotient/inflation naturality square of `\label{prop:finrec-inflation}`
(blueprint.tex §sec:finrec) be *stated*.  No proof of the square lives here; that
is `finrec-5-2 … finrec-5-5`.

Setting: `G` a finite group, `H : Subgroup G` normal (this is `Γ = G`,
`Δ = H`, quotient `Γ/Δ = G ⧸ H`), and `B : Rep ℤ G` the class module.  The
quotient coefficient module `B^Δ` is `B.quotientToInvariants H : Rep ℤ (G ⧸ H)`
(reusing `Rep.quotientToInvariants`, as `CFT.Foundations.inf` does).

## Deliverables

* `pr` — the abelianization projection `Γᵃᵇ → (Γ/Δ)ᵃᵇ` induced by
  `Γ ↠ Γ/Δ`, packaged as a `ModuleCat ℤ` morphism matching `rho`'s domain.
* `invariantsQuotientEquiv` / `invariantsQuotientId` — the identification
  `(B^Δ)^{Γ/Δ} = B^Γ`, i.e. an iso `Ĥ⁰`-invariants level iso
  `groupCohomology.H0 (B^Δ) ≅ groupCohomology.H0 B` (`rem:finrec-inflation-lean`).
* `normSubmodule_infl_le` — the inclusion `N_Γ B ⊆ N_{Γ/Δ} B^Δ` inside `B^Γ`,
  transported along `invariantsQuotientId` (`rem:finrec-inflation-lean`).
* `deflation` (a.k.a. `def`) — the coset projection
  `B^Γ/N_Γ B ↠ B^Γ/N_{Γ/Δ} B^Δ`, built from the inclusion and the
  identification.
-/

open CategoryTheory CategoryTheory.Limits
  CFT.Foundations CFT.TateNakayama groupCohomology

namespace CFT.FiniteReciprocity

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance. The source carried a file-level `attribute [local instance] Fintype.ofFinite`, which
-- the port standard (rule 1) forbids; a named `local instance` is `instanceReducible`, so the
-- statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling
-- (TechDebt.md §21; idiom of `CFT/FiniteReciprocity/NakayamaMap.lean`).
noncomputable local instance instFintypeOfFiniteInflation (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (B : Rep ℤ G) (H : Subgroup G) [H.Normal]
variable [Finite (G ⧸ H)] [DecidableEq (G ⧸ H)]

/-! ## The abelianization projection `pr` (`prop:finrec-inflation`, left vertical) -/

/-- **The abelianization projection** `pr : Γᵃᵇ → (Γ/Δ)ᵃᵇ` induced by the
quotient homomorphism `Γ ↠ Γ/Δ = G ⧸ H`, via `Abelianization.map`.  Packaged as a
`ModuleCat ℤ` morphism between `Additive (Abelianization G)` and
`Additive (Abelianization (G ⧸ H))` so that it matches the domain of the Nakayama
map `rho`. -/
-- blueprint.tex prop:finrec-inflation (left vertical map `pr : Γᵃᵇ → (Γ/Δ)ᵃᵇ`)
@[implicit_reducible]
noncomputable def pr :
    ModuleCat.of ℤ (Additive (Abelianization G)) ⟶
      ModuleCat.of ℤ (Additive (Abelianization (G ⧸ H))) :=
  ModuleCat.ofHom (Abelianization.map (QuotientGroup.mk' H)).toAdditive.toIntLinearMap

/-! ## The invariants identification `(B^Δ)^{Γ/Δ} = B^Γ`
(`rem:finrec-inflation-lean`) -/

section GenericInvariants

-- Worked over a general commutative ring `k` on purpose: at `k = ℤ` the module
-- structure on `B.V` has the well-known diamond `AddCommGroup.toIntModule` vs the
-- `Rep ℤ G` module (see `finrec-5-1` notes).  Keeping `k` abstract while building
-- the invariants identification sidesteps that diamond entirely; the ℤ-case then
-- follows by specialisation.
variable {k : Type} [CommRing k] {G₀ : Type} [Group G₀]
variable (B₀ : Rep k G₀) (H₀ : Subgroup G₀) [H₀.Normal]

/-- On underlying vectors of `B`, an element of `(B^Δ)^{Γ/Δ}` is `Γ`-invariant:
if `y ∈ ((B^Δ)^{Γ/Δ})` then `y.1.1 ∈ B^Γ`.  This is the degree-`0` content of
`(B^Δ)^{Γ/Δ} = B^Γ`. -/
-- blueprint.tex rem:finrec-inflation-lean ((B^Δ)^{Γ/Δ} ⊆ B^Γ on vectors)
lemma mem_invariants_of_mem_quotientToInvariants
    (y : (B₀.quotientToInvariants H₀).ρ.invariants) : (y.1.1 : B₀) ∈ B₀.ρ.invariants := by
  intro g
  have h := congrArg Subtype.val (y.2 (QuotientGroup.mk' H₀ g))
  simpa [Rep.quotientToInvariants, QuotientGroup.mk'_apply,
    Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply] using h

omit [H₀.Normal] in
/-- A `Γ`-invariant of `B` is in particular `Δ`-invariant (`H ≤ G`). -/
lemma mem_invariants_comp_of_mem_invariants (x : B₀.ρ.invariants) :
    (x.1 : B₀) ∈ Representation.invariants (B₀.ρ.comp H₀.subtype) := fun s => x.2 s.1

/-- A `Γ`-invariant of `B`, viewed inside `B^Δ`, is fixed by all of `Γ/Δ`, i.e.
lies in `(B^Δ)^{Γ/Δ}`. -/
-- blueprint.tex rem:finrec-inflation-lean (B^Γ ⊆ (B^Δ)^{Γ/Δ} on vectors)
lemma mem_quotientToInvariants_of_mem_invariants (x : B₀.ρ.invariants) :
    (⟨x.1, mem_invariants_comp_of_mem_invariants B₀ H₀ x⟩ :
        Representation.invariants (B₀.ρ.comp H₀.subtype)) ∈
      (B₀.quotientToInvariants H₀).ρ.invariants := by
  intro g
  induction g using QuotientGroup.induction_on with
  | _ g =>
    apply Subtype.ext
    simpa [Rep.quotientToInvariants, QuotientGroup.mk'_apply,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply] using x.2 g

/-- The forward linear map of the degree-`0` invariants identification
`(B^Δ)^{Γ/Δ} → B^Γ`, `y ↦ y.1.1`, built via `codRestrict`. -/
@[implicit_reducible]
noncomputable def invariantsQuotientFwd :
    ↥((B₀.quotientToInvariants H₀).ρ.invariants) →ₗ[k] ↥(B₀.ρ.invariants) :=
  LinearMap.codRestrict B₀.ρ.invariants
    ((Representation.invariants (B₀.ρ.comp H₀.subtype)).subtype ∘ₗ
      (B₀.quotientToInvariants H₀).ρ.invariants.subtype)
    (mem_invariants_of_mem_quotientToInvariants B₀ H₀)

/-- The backward linear map of the degree-`0` invariants identification
`B^Γ → (B^Δ)^{Γ/Δ}`, `x ↦ x.1`. -/
@[implicit_reducible]
noncomputable def invariantsQuotientBwd :
    ↥(B₀.ρ.invariants) →ₗ[k] ↥((B₀.quotientToInvariants H₀).ρ.invariants) :=
  LinearMap.codRestrict (B₀.quotientToInvariants H₀).ρ.invariants
    (LinearMap.codRestrict (Representation.invariants (B₀.ρ.comp H₀.subtype))
      B₀.ρ.invariants.subtype (mem_invariants_comp_of_mem_invariants B₀ H₀))
    (mem_quotientToInvariants_of_mem_invariants B₀ H₀)

/-- The degree-`0` invariants identification as a `ModuleCat k` isomorphism
`(B^Δ)^{Γ/Δ} ≅ B^Γ`.  Realises `(B^Δ)^{Γ/Δ} = B^Γ` on invariants. -/
-- blueprint.tex rem:finrec-inflation-lean ((B^Δ)^{Γ/Δ} = B^Γ, on invariants)
@[implicit_reducible]
noncomputable def invariantsQuotientIso :
    ModuleCat.of k ↥((B₀.quotientToInvariants H₀).ρ.invariants) ≅
      ModuleCat.of k ↥(B₀.ρ.invariants) where
  hom := ModuleCat.ofHom (invariantsQuotientFwd B₀ H₀)
  inv := ModuleCat.ofHom (invariantsQuotientBwd B₀ H₀)
  hom_inv_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
    exact Subtype.ext (Subtype.ext rfl)
  inv_hom_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact Subtype.ext rfl

/-- Compatibility of `invariantsQuotientIso` with the invariants inclusions:
`θ ≫ (B^Γ ↪ B) = ((B^Δ)^{Γ/Δ} ↪ B^Δ) ≫ (B^Δ ↪ B)`.  Both sides are `y ↦ y.1.1`. -/
theorem invariantsQuotientIso_hom_comp_f :
    (invariantsQuotientIso B₀ H₀).hom ≫ (groupCohomology.shortComplexH0 B₀).f =
      (groupCohomology.shortComplexH0 (B₀.quotientToInvariants H₀)).f ≫
        (Rep.ofHom (B₀.ρ.quotientToInvariants_lift H₀)).toModuleCatHom := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; rfl

-- blueprint.tex rem:finrec-inflation-lean (degree-0 inflation iso)
set_option backward.isDefEq.respectTransparency false in
/-- **The degree-`0` inflation map is an isomorphism** (`rem:finrec-inflation-lean`):
`inf B H 0 : H⁰(Γ/Δ, B^Δ) → H⁰(Γ, B)` is an iso, being — under the
`groupCohomology.H0Iso` identifications — the invariants identification
`(B^Δ)^{Γ/Δ} = B^Γ` (`invariantsQuotientIso`). -/
theorem inf_zero_eq :
    Foundations.inf B₀ H₀ 0 =
      (groupCohomology.H0Iso (B₀.quotientToInvariants H₀)).hom ≫
        (invariantsQuotientIso B₀ H₀).hom ≫ (groupCohomology.H0Iso B₀).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply (cancel_mono (groupCohomology.shortComplexH0 B₀).f).1
  rw [Category.assoc,
    groupCohomology.map_H0Iso_hom_f (A := B₀.quotientToInvariants H₀) (B := B₀)
      (QuotientGroup.mk' H₀) (Rep.ofHom (B₀.ρ.quotientToInvariants_lift H₀)),
    Category.assoc, invariantsQuotientIso_hom_comp_f]

theorem isIso_inf_zero : IsIso (Foundations.inf B₀ H₀ 0) := by
  rw [inf_zero_eq]; infer_instance

end GenericInvariants

/-- **The invariants identification** `(B^Δ)^{Γ/Δ} = B^Γ`, realised on degree-`0`
cohomology as the **inflation map in degree `0`**
`inf : H⁰(Γ/Δ, B^Δ) → H⁰(Γ, B)`, i.e.
`groupCohomology.H0 (B^Δ) ≅ groupCohomology.H0 B`.  In degree `0` inflation is the
inclusion `(B^Δ)^{Γ/Δ} ↪ B^Γ` of invariants; since `(B^Δ)^{Γ/Δ} = B^Γ` it is an
isomorphism.  This is exactly the identification that lets the same representative
`b ∈ B^Γ` serve on both sides of the inflation square.

The fact that `Foundations.inf B H 0` is an isomorphism is the degree-`0`
inflation iso; its proof is deferred to `finrec-5-1-1`. -/
-- blueprint.tex rem:finrec-inflation-lean ((B^Δ)^{Γ/Δ} = B^Γ, on H⁰ via inflation)
@[implicit_reducible]
noncomputable def invariantsQuotientId :
    groupCohomology.H0 (B.quotientToInvariants H) ≅ groupCohomology.H0 B :=
  haveI : IsIso (Foundations.inf B H 0) := isIso_inf_zero B H
  asIso (Foundations.inf B H 0)

/-! ## The norm inclusion `N_Γ B ⊆ N_{Γ/Δ} B^Δ` (`rem:finrec-inflation-lean`) -/

/-- Underlying-vector value of the norm map `N_K : C_K → Cᵏ`
(`normCoinvariantsToInvariants`) on the class of `x`: it is the finite group norm
`∑_{g∈K} ρ g x`.  Stated on the coercion to `C.V` to sidestep the `Module ℤ`-diamond
on `↑C` (cf. `HerbrandG.normCoinvariants_mk_coe`). -/
private lemma normCoinv_mk_coe {K : Type} [Group K] [Finite K] (C : Rep ℤ K) (x : C.V) :
    ((normCoinvariantsToInvariants C).hom (((Rep.coinvariantsMk ℤ K).app C).hom x) : C.V)
      = ∑ g : K, C.ρ g x := by
  let : Module ℤ C.V := C.hV2
  let : Module ℤ ↑C.ρ.invariants := C.ρ.invariants.module
  have hcomp : (Rep.coinvariantsMk ℤ K).app C ≫
        normCoinvariantsToInvariants C ≫ ModuleCat.ofHom C.ρ.invariants.subtype
      = ModuleCat.ofHom (Representation.norm C.ρ) := by
    ext y; rfl
  have key := congrArg (fun m => (ModuleCat.Hom.hom m) x) hcomp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at key
  rw [show ((normCoinvariantsToInvariants C).hom (((Rep.coinvariantsMk ℤ K).app C).hom x) : C.V)
        = Representation.norm C.ρ x from key, Representation.norm, LinearMap.coe_sum,
    Finset.sum_apply]

omit [DecidableEq G] [DecidableEq (G ⧸ H)] in
/-- **The norm inclusion** `N_Γ B ⊆ N_{Γ/Δ} B^Δ` inside `B^Γ`, transported along
the invariants identification `invariantsQuotientId`.  Mathematically this is
`N_Γ B = N_{Γ/Δ}(N_Δ B) ⊆ N_{Γ/Δ} B^Δ`: every full-group norm is a
quotient-group norm of a `Δ`-norm, and `N_Δ B ⊆ B^Δ`.  This is exactly what makes
the deflation coset projection `def` well defined. -/
-- blueprint.tex rem:finrec-inflation-lean (N_Γ B = N_{Γ/Δ}(N_Δ B) ⊆ N_{Γ/Δ} B^Δ)
-- Long proof (≈80 tactic lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Mostly: it chases a norm element through three
--   identifications (`H0Iso B`, `H0Iso (B^Δ)`, `invariantsQuotientId`), each stated at full
--   type, around one genuine computation — the fiberwise sum `core`
--   (`∑_{q∈Γ/Δ} ρ̄ q (N_Δ x) = ∑_{g∈Γ} ρ g x`, `Fintype.sum_fiberwise`).
-- * General lemma to extract, or a construction to fix?  `core` is the only candidate; it is
--   stated on the specific `B^Δ` coordinates and has no second consumer, so it stays inline.
--   The norm-value step is already extracted (`normCoinv_mk_coe`).
-- * Strategy suboptimal or circular?  Neither; the alternative (comparing the two norm maps as
--   morphisms through `inf_zero_eq`) needs the same fiberwise sum.
theorem normSubmodule_infl_le :
    (normSubmodule B).map (invariantsQuotientId B H).inv.hom ≤
      normSubmodule (B.quotientToInvariants H) := by
  classical
  let : Module ℤ B.V := B.hV2
  have : Fintype H := Fintype.ofFinite _
  set K := B.quotientToInvariants H with hK
  -- Inverse of the invariants identification on H⁰, from `inf_zero_eq`.
  have hinv : (invariantsQuotientId B H).inv =
      (groupCohomology.H0Iso B).hom ≫ (invariantsQuotientIso B H).inv ≫
        (groupCohomology.H0Iso K).inv := by
    have hE : invariantsQuotientId B H =
        (groupCohomology.H0Iso K) ≪≫ (invariantsQuotientIso B H) ≪≫
          (groupCohomology.H0Iso B).symm := by
      apply Iso.ext
      change Foundations.inf B H 0 = _
      simp only [Iso.trans_hom, Iso.symm_hom]
      exact inf_zero_eq B H
    rw [hE, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  rw [Submodule.mem_comap, normSubmodule, LinearMap.mem_range]
  rw [normSubmodule, LinearMap.mem_range] at hv
  obtain ⟨u, hu⟩ := hv
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective ((Rep.coinvariantsMk ℤ G).app B)).1
    inferInstance ((groupHomology.H0Iso B).hom.hom u)
  -- The `Δ`-norm `N_Δ x = ∑_{s∈H} ρ s x`, as an element of `K.V = B^Δ`.
  have hzmem : (∑ s : H, B.ρ (s : G) x) ∈ Representation.invariants (B.ρ.comp H.subtype) := by
    rw [Representation.mem_invariants]
    intro u
    change B.ρ (u : G) (∑ s : H, B.ρ (s : G) x) = ∑ s : H, B.ρ (s : G) x
    rw [map_sum]
    exact Fintype.sum_bijective (fun s : H => u * s) (Equiv.mulLeft u).bijective _ _
      (fun s => by rw [Subgroup.coe_mul, ← Module.End.mul_apply, ← map_mul])
  set z : K.V := ⟨∑ s : H, B.ρ (s : G) x, hzmem⟩ with hz
  refine ⟨(groupHomology.H0Iso K).inv.hom (((Rep.coinvariantsMk ℤ (G ⧸ H)).app K).hom z), ?_⟩
  -- Core vector factorisation `∑_{q∈G/H} ρ̄(q)(N_Δ x) = ∑_{g∈G} ρ g x`.
  have core : (∑ q : G ⧸ H, (K.ρ q z : B)) = ∑ g : G, B.ρ g x := by
    rw [← Fintype.sum_fiberwise (QuotientGroup.mk : G → G ⧸ H) (fun g => B.ρ g x)]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    change B.ρ g₀ (z : B) = _
    rw [hz]
    change B.ρ g₀ (∑ s : H, B.ρ (s : G) x) = _
    rw [map_sum]
    refine Fintype.sum_bijective (fun τ : H => (⟨g₀ * (τ : G), by
        show ((g₀ * (τ : G) : G) : G ⧸ H) = (g₀ : G ⧸ H)
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 τ.2, mul_one]⟩ :
          {h : G // (QuotientGroup.mk h : G ⧸ H) = QuotientGroup.mk g₀}))
      ?_ (fun τ => B.ρ g₀ (B.ρ (τ : G) x)) (fun h => B.ρ (h : G) x) (fun τ => ?_)
    · constructor
      · intro τ σ h
        have : g₀ * (τ : G) = g₀ * (σ : G) := congrArg Subtype.val h
        exact Subtype.ext (mul_left_cancel this)
      · rintro ⟨h, hh⟩
        refine ⟨⟨g₀⁻¹ * h, ?_⟩, ?_⟩
        · exact QuotientGroup.eq.1 hh.symm
        · exact Subtype.ext (by simp)
    · simp only [← Module.End.mul_apply, ← map_mul]
  -- `P = Q` at the level of invariants of `K`.
  have hPQ : (normCoinvariantsToInvariants K).hom (((Rep.coinvariantsMk ℤ (G ⧸ H)).app K).hom z)
      = (invariantsQuotientIso B H).inv.hom
          ((normCoinvariantsToInvariants B).hom (((Rep.coinvariantsMk ℤ G).app B).hom x)) := by
    apply Subtype.ext
    apply Subtype.ext
    rw [normCoinv_mk_coe K z, AddSubmonoidClass.coe_finsetSum, core]
    exact (normCoinv_mk_coe B x).symm
  -- Reduce both sides through the `groupCohomology.H0Iso K` identification.
  have lhs_eq : (tateH0Norm K).hom
      ((groupHomology.H0Iso K).inv.hom (((Rep.coinvariantsMk ℤ (G ⧸ H)).app K).hom z))
      = (groupCohomology.H0Iso K).inv.hom
          ((normCoinvariantsToInvariants K).hom
            (((Rep.coinvariantsMk ℤ (G ⧸ H)).app K).hom z)) := by
    simp only [tateH0Norm, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_inv_apply]
  -- `(H0Iso B).hom ∘ tateH0Norm B = grpHom.H0Iso B .hom ∘ normCoinv B` (morphism level).
  have hmor : tateH0Norm B ≫ (groupCohomology.H0Iso B).hom =
      (groupHomology.H0Iso B).hom ≫ normCoinvariantsToInvariants B := by
    rw [tateH0Norm]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hv2 : (groupCohomology.H0Iso B).hom.hom ((tateH0Norm B).hom u)
      = (normCoinvariantsToInvariants B).hom (((Rep.coinvariantsMk ℤ G).app B).hom x) := by
    have h := congrArg (fun m => (ModuleCat.Hom.hom m) u) hmor
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [h, ← hx]
  have rhs_eq : (invariantsQuotientId B H).inv.hom v =
      (groupCohomology.H0Iso K).inv.hom ((invariantsQuotientIso B H).inv.hom
        ((normCoinvariantsToInvariants B).hom (((Rep.coinvariantsMk ℤ G).app B).hom x))) := by
    rw [← hu, hinv]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hv2]
  rw [lhs_eq, rhs_eq, hPQ]

/-! ## The deflation coset projection `def` (`prop:finrec-inflation`, right
vertical) -/

omit [DecidableEq G] [DecidableEq (G ⧸ H)] in
/-- The vanishing that makes `deflation` well defined: the full-group norm
composed into `B^Γ/N_{Γ/Δ} B^Δ` (via the invariants identification and the
canonical projection) is zero, because `N_Γ B ⊆ N_{Γ/Δ} B^Δ`
(`normSubmodule_infl_le`). -/
-- blueprint.tex rem:finrec-inflation-lean (well-definedness of `def`)
theorem tateH0Norm_comp_deflation_eq_zero :
    tateH0Norm B ≫ (invariantsQuotientId B H).inv ≫
      cokernel.π (tateH0Norm (B.quotientToInvariants H)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  -- `(tateH0Norm B).hom a ∈ N_Γ B`, so its image in `H⁰(B^Δ)` lies in `N_{Γ/Δ} B^Δ`,
  -- which is `ker (cokernel.π …)` by exactness of the cokernel.
  have hmem : (invariantsQuotientId B H).inv.hom ((tateH0Norm B).hom a) ∈
      normSubmodule (B.quotientToInvariants H) :=
    normSubmodule_infl_le B H ⟨(tateH0Norm B).hom a, ⟨a, rfl⟩, rfl⟩
  have hex := (ShortComplex.exact_cokernel (tateH0Norm (B.quotientToInvariants H)))
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  have hker : (invariantsQuotientId B H).inv.hom ((tateH0Norm B).hom a) ∈
      LinearMap.ker (cokernel.π (tateH0Norm (B.quotientToInvariants H))).hom := by
    rw [← hex]; exact hmem
  simpa using hker

/-- **The deflation coset projection** `def : B^Γ/N_Γ B ↠ B^Γ/N_{Γ/Δ} B^Δ`,
i.e. `cokernel (tateH0Norm B) ⟶ cokernel (tateH0Norm (B^Δ))`, the canonical map
induced by the identity representative `b ∈ B^Γ = (B^Δ)^{Γ/Δ}` on cosets; it is
well defined because `N_Γ B ⊆ N_{Γ/Δ} B^Δ` (`normSubmodule_infl_le`). -/
-- blueprint.tex prop:finrec-inflation (right vertical map `def`)
@[implicit_reducible]
noncomputable def deflation :
    cokernel (tateH0Norm B) ⟶ cokernel (tateH0Norm (B.quotientToInvariants H)) :=
  cokernel.desc (tateH0Norm B)
    ((invariantsQuotientId B H).inv ≫ cokernel.π (tateH0Norm (B.quotientToInvariants H)))
    (tateH0Norm_comp_deflation_eq_zero B H)

omit [DecidableEq G] [DecidableEq (G ⧸ H)] in
/-- **Deflation on a coset representative.**  The deflation map `def` carries the
coset of `b ∈ B^Γ = (B^Δ)^{Γ/Δ}` (represented via `cokernel.π (tateH0Norm B)`)
to the coset of the *same* `b`, transported along the invariants identification
`invariantsQuotientId B H` (`(B^Δ)^{Γ/Δ} = B^Γ`).  This is essentially
definitional — `deflation` is `cokernel.desc …`, so it follows from
`cokernel.π_desc`.  It is the bridge used to compute `def(z)` on a representative
in the deflation–cup identity `eq:finrec-infl-cup`. -/
-- blueprint.tex prop:finrec-inflation / rem:finrec-inflation-lean (def on a representative b)
theorem deflation_apply_π (b : groupCohomology.H0 B) :
    (deflation B H).hom ((cokernel.π (tateH0Norm B)).hom b)
      = (cokernel.π (tateH0Norm (B.quotientToInvariants H))).hom
          ((invariantsQuotientId B H).inv.hom b) := by
  simp [deflation]

/-! ## The inflation square and reciprocity form (`prop:finrec-inflation`)

We now *state* the binding proposition `prop:finrec-inflation` and its
reciprocity-homomorphism form.  Both are for a class module `B` for `Γ = G` with
fundamental class `γ_Γ = [c]`, whose module of invariants `B^Δ = B.quotientToInvariants H`
is a class module for `Γ/Δ = G ⧸ H` with fundamental class `γ_{Γ/Δ} = [c']`.

The blueprint's fundamental-class relation `eq:finrec-infl-gamma`
(`inf(γ_{Γ/Δ}) = (#Δ)·γ_Γ`) is *not* needed to state the square/rec form
(it enters only the proof, via `infl_inv`/`infl_cup`), so it is not a hypothesis
here; it is packaged in `finrec-5-2-1`/`finrec-5-2-2` where the invariant-map and
deflation–cup identities that use it are stated.
-/

variable (c : cocycles₂ B) (c' : cocycles₂ (B.quotientToInvariants H))

/-! ## The degree-`2` inflation map on Tate cohomology and `eq:finrec-infl-gamma`

`Foundations.inf B H 2 : H²(Γ/Δ, B^Δ) ⟶ H²(Γ, B)` is ordinary inflation in
degree `2`.  Transporting it along the positive-range Tate/ordinary comparison
`tateCohomologyIsoGroupCohomology` on *both* ends yields the inflation map on
Tate cohomology `tateInf2 : Ĥ²(Γ/Δ, B^Δ) ⟶ Ĥ²(Γ, B)`, in which the
fundamental-class relation `eq:finrec-infl-gamma` is phrased. -/

/-- **Degree-`2` inflation on Tate cohomology** `Ĥ²(Γ/Δ, B^Δ) ⟶ Ĥ²(Γ, B)`,
obtained from the ordinary inflation `CFT.Foundations.inf B H 2` by transporting
along `tateCohomologyIsoGroupCohomology` on both ends (`Ĥ² ≅ H²` for `n = 2 ≥ 1`). -/
-- blueprint.tex prop:finrec-inflation (inflation `inf` on Ĥ², via Foundations.inf … 2)
@[implicit_reducible]
noncomputable def tateInf2 :
    tateCohomology (B.quotientToInvariants H) 2 ⟶
      tateCohomology B 2 :=
  (Foundations.tateCohomologyIsoGroupCohomology (B.quotientToInvariants H) 2).hom ≫
    Foundations.inf B H 2 ≫
    (Foundations.tateCohomologyIsoGroupCohomology B 2).inv

omit [DecidableEq G] [DecidableEq (G ⧸ H)] in
/-- **Explicit cochain description of the Tate-degree-`2` inflation `tateInf2 B H`.**

For an inhomogeneous `2`-cocycle `c₂ : (Fin 2 → G ⧸ H) → B^Δ` representing a class
`CFT.Cup.tateCocycleClass (B^Δ) 2 c₂ hc ∈ Ĥ²(Γ/Δ, B^Δ)`, its image under
`tateInf2 B H` is the class of the *inflated* `2`-cochain
`(σ : Fin 2 → G) ↦ (c₂ (σ̄)).1` — namely `c₂` precomposed with the quotient map
`G ↠ G ⧸ H` on the two group arguments, with values pushed into `B` via the
canonical inclusion `B^Δ = B.quotientToInvariants H ↪ B` (`Submodule.subtype`,
i.e. `Subtype.val`).

This is the `B`/`B^Δ`-coefficient analogue of `tateInfZ2` (finrec-5-4-2); it
follows purely from the definition `tateInf2 = isoQ.hom ≫ Foundations.inf B H 2 ≫
isoB.inv`, the fact that `Foundations.inf` is `groupCohomology.map (mk' H) (B^Δ ↪ B)`
(cochain-level precomposition, `groupCohomology.π_map`), and the cochain formula for
`cochainsMap`.  No added hypotheses. -/
-- blueprint.tex foundations:inf (Def. 1.15) / eq:finrec-infl-cup: `tateInf2` on cochains
-- Long proof (≈50 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: it unfolds the two `Ĥ² ≅ H²` transports and the
--   inflation `Foundations.inf` on an explicit cocycle class, one `cocyclesMk` step each.
-- * General lemma to extract, or a construction to fix?  The cochain-level step is
--   `CFT.Cup.map_π_cocyclesMk`; the remainder is specific to `tateInf2`'s composite.
-- * Strategy suboptimal or circular?  No; direct evaluation on a representative.
theorem tateInf2_tateCocycleClass
    (c₂ : (Fin 2 → G ⧸ H) → (B.quotientToInvariants H))
    (hc : inhomogeneousCochains.d (B.quotientToInvariants H) 2 c₂ = 0)
    (hinfl : inhomogeneousCochains.d B 2
        (fun σ => (c₂ (fun i => QuotientGroup.mk (σ i))).1) = 0) :
    (tateInf2 B H).hom (CFT.Cup.tateCocycleClass (B.quotientToInvariants H) 2 c₂ hc)
      = CFT.Cup.tateCocycleClass B 2
          (fun σ => (c₂ (fun i => QuotientGroup.mk (σ i))).1) hinfl := by
  -- The coefficient inclusion `B^Δ ↪ B` underlying `Foundations.inf B H 2`.  We
  -- extract it from `Foundations.inf` itself (rather than re-elaborating
  -- `Rep.ofHom …`, which triggers the `ℤ`-module diamond), keeping it defeq to
  -- the canonical inclusion `Submodule.subtype`.
  obtain ⟨φ, hinf, hφval⟩ :
      ∃ φ, Foundations.inf B H 2 = groupCohomology.map (QuotientGroup.mk' H) φ 2
        ∧ ∀ y, φ.hom y = (y : B) :=
    ⟨_, rfl, fun _ => rfl⟩
  -- Cochain-level identity: `cocyclesMap (mk' H) φ 2` sends `cocyclesMk c₂` to the
  -- inflated cocycle.  Proved by testing against the (mono) inclusion `iCocycles`.
  have hmap :
      (groupCohomology.cocyclesMap (QuotientGroup.mk' H) φ 2)
          (groupCohomology.cocyclesMk c₂ hc)
        = groupCohomology.cocyclesMk
            (fun σ => (c₂ (fun i => QuotientGroup.mk (σ i))).1) hinfl := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B 2)).1 inferInstance
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply,
      groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
    ext σ
    simp only [cochainsMap, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.compLeft_apply, LinearMap.funLeft_apply, Function.comp]
    exact hφval _
  -- Assembly: cancel the `Γ/Δ`-comparison iso, push `Foundations.inf` through `π`
  -- via `π_map`, then substitute the cochain identity `hmap`.
  have hpm := congrArg
    (fun m : groupCohomology.cocycles (B.quotientToInvariants H) 2 ⟶ groupCohomology B 2 =>
      m.hom (groupCohomology.cocyclesMk c₂ hc))
    (groupCohomology.π_map (A := B.quotientToInvariants H) (B := B)
      (QuotientGroup.mk' H) φ 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hpm
  have hcancel :
      (Foundations.tateCohomologyIsoGroupCohomology (B.quotientToInvariants H) 2).hom.hom
          ((Foundations.tateCohomologyIsoGroupCohomology (B.quotientToInvariants H) 2).inv.hom
            ((groupCohomology.π (B.quotientToInvariants H) 2).hom
              (groupCohomology.cocyclesMk c₂ hc)))
        = (groupCohomology.π (B.quotientToInvariants H) 2).hom
            (groupCohomology.cocyclesMk c₂ hc) := by
    have h := congrArg
      (fun m : groupCohomology (B.quotientToInvariants H) 2 ⟶
            groupCohomology (B.quotientToInvariants H) 2 =>
        m.hom ((groupCohomology.π (B.quotientToInvariants H) 2).hom
          (groupCohomology.cocyclesMk c₂ hc)))
      (Foundations.tateCohomologyIsoGroupCohomology (B.quotientToInvariants H) 2).inv_hom_id
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply] using h
  simp only [tateInf2, CFT.Cup.tateCocycleClass, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hcancel, hinf, hpm, hmap]

/-- **The fundamental-class relation `eq:finrec-infl-gamma`.**  Packaged as a
`Prop`: inflation carries the fundamental class of `Γ/Δ` to `#Δ` times that of
`Γ`,

    inf(γ_{Γ/Δ}) = (#Δ) · γ_Γ   in Ĥ²(Γ, B),

with `γ_{Γ/Δ} = tateClassOfCocycle (B^Δ) c'`, `γ_Γ = tateClassOfCocycle B c`,
`inf = tateInf2`, and `#Δ = Nat.card H` acting by the `ℤ`-module scalar action on
`Ĥ²(Γ, B) = tateCohomology B 2`.  This is the single extra hypothesis carried by
`infl_inv` (blueprint.tex `\label{eq:finrec-infl-gamma}`). -/
-- blueprint.tex eq:finrec-infl-gamma (inf(γ_{Γ/Δ}) = (#Δ)·γ_Γ in Ĥ²(Γ,B))
@[implicit_reducible]
def InflGammaRel : Prop :=
    (tateInf2 B H).hom (tateClassOfCocycle (B.quotientToInvariants H) c')
      = (Nat.card H) • tateClassOfCocycle B c

/-! ## The invariant-map identity `eq:finrec-infl-inv` -/

/-- The canonical embedding `ZMod n ↪ ℚ/ℤ` sending `1 ↦ 1/n`, i.e. the inverse of
`(1/n)ℤ/ℤ ≃+ ℤ/nℤ` (`cyclicTargetAddEquivZMod`) followed by the inclusion
`(1/n)ℤ/ℤ ↪ ℚ/ℤ`.  This realises the codomain `ZMod (#Γ) = (1/#Γ)ℤ/ℤ` of
`CFT.TateNakayama.inv` inside `ℚ/ℤ`, so that the invariant maps of the two groups
`Γ` and `Γ/Δ` — landing in `ZMod (#Γ)` and `ZMod (#(Γ/Δ))` respectively — can be
compared in the common target `ℚ/ℤ`, exactly as the blueprint states
`eq:finrec-infl-inv`. -/
-- blueprint.tex cf:axioms ((1/n)ℤ/ℤ ↪ ℚ/ℤ) — comparison target for eq:finrec-infl-inv
@[implicit_reducible]
noncomputable def zmodToQModZ {n : ℕ} (hn : n ≠ 0) :
    ZMod n →+ CFT.ClassFormations.QModZ :=
  (CFT.ClassFormations.cyclicTarget n).subtype.comp
    (CFT.ClassFormations.cyclicTargetAddEquivZMod hn).symm.toAddMonoidHom

/-- `zmodToQModZ hn 1` is, by construction, the generator `1/n = cyclicGen n` of the
cyclic target `(1/n)ℤ/ℤ`: `cyclicTargetAddEquivZMod hn` is the inverse of
`zmodAddEquivOfGenerator`, which sends `1 ↦ ⟨cyclicGen n, _⟩`. -/
theorem zmodToQModZ_one {n : ℕ} (hn : n ≠ 0) :
    zmodToQModZ hn (1 : ZMod n) = CFT.ClassFormations.cyclicGen n := by
  simp only [zmodToQModZ, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, AddSubgroup.coe_subtype]
  -- Goal: `↑((cyclicTargetAddEquivZMod hn).symm 1) = cyclicGen n`.
  rw [CFT.ClassFormations.cyclicTargetAddEquivZMod, AddEquiv.symm_symm,
    zmodAddEquivOfGenerator_apply_one]

omit [Finite G] [DecidableEq G] [Finite (G ⧸ H)] [DecidableEq (G ⧸ H)] in
/-- **The `ℚ/ℤ` normalization arithmetic for `eq:finrec-infl-inv`.**  In the common
target `ℚ/ℤ`, `#Δ` times the generator `1/#Γ` of `Γ`'s invariant-map image equals
the generator `1/#(Γ/Δ)` of `(Γ/Δ)`'s image:

    (#Δ) · (1/#Γ) = #Δ/#Γ = 1/#(Γ/Δ)   in ℚ/ℤ,

using `#Γ = #Δ · #(Γ/Δ)` (`Subgroup.card_eq_card_quotient_mul_card_subgroup` /
`Nat.card` analogue) and `#(⊤ : Subgroup Γ) = #Γ` (`Subgroup.topEquiv`).  Here
`zmodToQModZ hn (1) = 1/n` by construction of `zmodToQModZ`
(`cyclicTargetAddEquivZMod`: `1/n ↦ 1`).  Statement only; proof deferred to
`finrec-5-3-3`. -/
-- blueprint.tex eq:finrec-infl-inv (ℚ/ℤ arithmetic: #Δ·(1/#Γ) = 1/#(Γ/Δ))
theorem nsmul_zmodToQModZ_one_top
    (hΓ : Nat.card ↥(⊤ : Subgroup G) ≠ 0)
    (hΓΔ : Nat.card ↥(⊤ : Subgroup (G ⧸ H)) ≠ 0) :
    (Nat.card H) • zmodToQModZ hΓ (1 : ZMod (Nat.card ↥(⊤ : Subgroup G)))
      = zmodToQModZ hΓΔ (1 : ZMod (Nat.card ↥(⊤ : Subgroup (G ⧸ H)))) := by
  rw [zmodToQModZ_one, zmodToQModZ_one, Subgroup.card_top, Subgroup.card_top]
  -- Goal: `#H • cyclicGen (#G) = cyclicGen (#(G/H))`.
  have hGne : Nat.card G ≠ 0 := by rw [← Subgroup.card_top]; exact hΓ
  have hGH : Nat.card (G ⧸ H) ≠ 0 := by rw [← Subgroup.card_top]; exact hΓΔ
  have hcard : Nat.card G = Nat.card H * Nat.card (G ⧸ H) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H, mul_comm]
  have hH : Nat.card H ≠ 0 := by
    intro h; rw [h, zero_mul] at hcard; exact hGne hcard
  rw [hcard]
  -- `#H • cyclicGen (#H · #(G/H)) = cyclicGen (#(G/H))` (`nsmul_cyclicGen_mul`).
  exact CFT.ClassFormations.nsmul_cyclicGen_mul hH hGH

/-- **`eq:finrec-infl-inv` — the invariant-map identity `inv_Γ ∘ inf = inv_{Γ/Δ}`.**
On `Ĥ²(Γ/Δ, B^Δ)`, composing the degree-`2` Tate inflation `tateInf2` with the
invariant map `inv_Γ` of `Γ` recovers the invariant map `inv_{Γ/Δ}` of `Γ/Δ`.

Both invariant maps are the `⊤`-subgroup instances of `CFT.TateNakayama.inv`,
transported to Tate cohomology `Ĥ²` of the full group via
`tateCohomologyResTopIso` (`H = ⊤` restriction), following the pattern of
`CFT.ClassFormations.invLayer_eq_tateNakayamaInv`.  Their codomains differ
(`ZMod (#Γ)` vs `ZMod (#(Γ/Δ))`); the equality is asserted in the common target
`ℚ/ℤ` via the two embeddings `zmodToQModZ` (`1 ↦ 1/#Γ` resp. `1 ↦ 1/#(Γ/Δ)`),
reconciling `1/#(Γ/Δ) = #Δ/#Γ` exactly as the blueprint asserts the equality in
`ℚ/ℤ`.

The fundamental-class relation `eq:finrec-infl-gamma` (`InflGammaRel`) is the sole
extra hypothesis; its cyclicity-driven proof is `finrec-5-3`. -/
-- blueprint.tex eq:finrec-infl-inv (inv_Γ ∘ inf = inv_{Γ/Δ} on Ĥ²(Γ/Δ,B^Δ), in ℚ/ℤ)
theorem infl_inv
    [Finite ↥(⊤ : Subgroup G)] [Finite ↥(⊤ : Subgroup (G ⧸ H))]
    (hC : IsClassModule B) (hγ : IsFundamentalClass B (tateClassOfCocycle B c))
    (hC' : IsClassModule (B.quotientToInvariants H))
    (hγ' : IsFundamentalClass (B.quotientToInvariants H)
      (tateClassOfCocycle (B.quotientToInvariants H) c'))
    (hgamma : InflGammaRel B H c c')
    (z : tateCohomology (B.quotientToInvariants H) 2) :
    zmodToQModZ
        (show Nat.card ↥(⊤ : Subgroup G) ≠ 0 from
          Nat.card_ne_zero.mpr ⟨⟨⟨1, Subgroup.mem_top 1⟩⟩, Finite.of_fintype _⟩)
        (CFT.TateNakayama.inv B c hC hγ (⊤ : Subgroup G)
          ((Foundations.tateCohomologyResTopIso B 2).inv.hom ((tateInf2 B H).hom z)))
      = zmodToQModZ
        (show Nat.card ↥(⊤ : Subgroup (G ⧸ H)) ≠ 0 from
          Nat.card_ne_zero.mpr ⟨⟨⟨1, Subgroup.mem_top 1⟩⟩, Finite.of_fintype _⟩)
        (CFT.TateNakayama.inv (B.quotientToInvariants H) c' hC' hγ'
          (⊤ : Subgroup (G ⧸ H))
          ((Foundations.tateCohomologyResTopIso (B.quotientToInvariants H) 2).inv.hom z)) := by
  -- **Cyclicity reduction.**  `γ' := tateClassOfCocycle (B^Δ) c'` generates
  -- `Ĥ²(Γ/Δ, B^Δ)` (`hγ' : IsFundamentalClass … = ⊤`), so `z = n • γ'` for some `n`.
  obtain ⟨n, hn⟩ :
      ∃ n : ℤ, n • tateClassOfCocycle (B.quotientToInvariants H) c' = z := by
    have hz : z ∈ AddSubgroup.zmultiples
        (tateClassOfCocycle (B.quotientToInvariants H) c') := by
      rw [(CFT.TateNakayama.isFundamentalClass_iff _ _).1 hγ']; exact AddSubgroup.mem_top z
    exact (AddSubgroup.mem_zmultiples_iff).mp hz
  subst hn
  -- Every map on both sides is additive; pull the `ℤ`-scalar out and reduce to `γ'`.
  simp only [map_zsmul]
  congr 1
  -- **Base case at `γ'`.**  LHS: `inf(γ') = #Δ · γ_Γ` (`InflGammaRel`), then the
  -- normalization `inv_Γ(γ_Γ) = 1`.  RHS: `inv_{Γ/Δ}(γ_{Γ/Δ}) = 1`.
  rw [show (tateInf2 B H).hom (tateClassOfCocycle (B.quotientToInvariants H) c')
        = (Nat.card H) • tateClassOfCocycle B c from hgamma]
  simp only [map_nsmul]
  rw [CFT.TateNakayama.inv_resTopIso_inv_tateClass B c hC hγ,
      CFT.TateNakayama.inv_resTopIso_inv_tateClass (B.quotientToInvariants H) c' hC' hγ']
  -- Remaining `ℚ/ℤ` arithmetic `#Δ · (1/#Γ) = 1/#(Γ/Δ)`.
  exact nsmul_zmodToQModZ_one_top H _ _

/-! ## The deflation–cup identity `infl_cup` (`eq:finrec-infl-cup`)

We now *state* the deflation–cup identity `eq:finrec-infl-cup`.  The supporting
helpers are the Tate-degree-`2` inflation `tateInf2` (transport of
`CFT.Foundations.inf … 2` to Tate cohomology) and the coefficient identification
`(ℤ)^Δ = ℤ` (`zrepQuotInvIso`), which supplies the ℤ-coefficient inflation
`tateInfZ2 : Ĥ²(Γ/Δ,ℤ) ⟶ Ĥ²(Γ,ℤ)`.
-/

/-- **Tate-degree-`2` inflation** `inf : Ĥ²(Γ/Δ, A^Δ) ⟶ Ĥ²(Γ, A)`, obtained by
transporting the ordinary inflation `CFT.Foundations.inf A H 2` on
`H²(Γ/Δ, A^Δ) ⟶ H²(Γ, A)` along the degree-`2` Tate–group comparison
`tateCohomologyIsoGroupCohomology` on both ends (`Ĥ² ≅ H²`, valid since `2 ≠ 0`). -/
-- blueprint.tex foundations:inf (Def. 1.15), transported to Tate degree 2
-- NOTE: general-coefficient variant; the section-fixed `tateInf2` (for `B`/`H`)
-- already lives above, so this general helper is named `tateInf2Gen`.
@[implicit_reducible]
noncomputable def tateInf2Gen {G' : Type} [Group G'] [Finite G'] (A : Rep ℤ G')
    (K : Subgroup G') [K.Normal] [Finite (G' ⧸ K)] :
    tateCohomology (A.quotientToInvariants K) (2 : ℤ) ⟶
      tateCohomology A (2 : ℤ) :=
  (tateCohomologyIsoGroupCohomology (A.quotientToInvariants K) 2).hom ≫
    Foundations.inf A K 2 ≫
    (tateCohomologyIsoGroupCohomology A 2).inv

/-- The underlying linear equivalence of `zrepQuotInvIso`: the `Δ`-invariants of the
trivial `ℤ`-module are all of `ℤ`. -/
-- blueprint.tex rem:finrec-inflation-lean ((ℤ)^Δ = ℤ, module level)
@[implicit_reducible]
noncomputable def zrepInvEquiv :
    Representation.invariants ((Zrep : Rep ℤ G).ρ.comp H.subtype) ≃ₗ[ℤ] ℤ :=
  haveI : Representation.IsTrivial ((Zrep : Rep ℤ G).ρ.comp H.subtype) :=
    ⟨fun g => by ext; simp⟩
  (LinearEquiv.ofEq _ _
      (Representation.invariants_eq_top ((Zrep : Rep ℤ G).ρ.comp H.subtype))).trans
    Submodule.topEquiv

/-- **The coefficient identification** `(ℤ)^Δ = ℤ` (`rem:finrec-inflation-lean`):
the module of `Δ`-invariants of the trivial `Γ`-module `ℤ` is all of `ℤ`, and the
induced `Γ/Δ`-action is again trivial, so `(Zrep : Rep ℤ Γ).quotientToInvariants H
≅ (Zrep : Rep ℤ (Γ/Δ))`.  This is what lets ℤ-inflation `Ĥ²(Γ/Δ,ℤ) → Ĥ²(Γ,ℤ)` be
formed from the general `tateInf2 (Zrep) H`. -/
-- blueprint.tex rem:finrec-inflation-lean ((ℤ)^Δ = ℤ)
@[implicit_reducible]
noncomputable def zrepQuotInvIso :
    (Zrep : Rep ℤ G).quotientToInvariants H ≅ (Zrep : Rep ℤ (G ⧸ H)) :=
  Rep.mkIso <| Representation.Equiv.mk (zrepInvEquiv H) (fun g => by
    refine QuotientGroup.induction_on g fun a => ?_
    ext x
    rfl)

/-- **ℤ-coefficient Tate-degree-`2` inflation** `inf : Ĥ²(Γ/Δ, ℤ) ⟶ Ĥ²(Γ, ℤ)`,
assembled from the coefficient identification `zrepQuotInvIso` and the general
`tateInf2 (Zrep) H`. -/
-- blueprint.tex eq:finrec-infl-cup (inf on Ĥ²(Γ/Δ,ℤ))
@[implicit_reducible]
noncomputable def tateInfZ2 :
    tateCohomology (Zrep : Rep ℤ (G ⧸ H)) (2 : ℤ) ⟶
      tateCohomology (Zrep : Rep ℤ G) (2 : ℤ) :=
  (tateCohomologyFunctor (R := ℤ) (G := G ⧸ H) 2).map (zrepQuotInvIso H).inv ≫
    tateInf2Gen (Zrep : Rep ℤ G) H

/-! ### Explicit cochain description of `tateInfZ2` (`finrec-5-4-2`) -/

/-- Two Tate cocycle classes of degree `q ≥ 1` with equal underlying cochains are
equal (the cocycle hypotheses are propositional). Bookkeeping helper. -/
theorem tateCocycleClass_congr {G' : Type} [Group G'] [Finite G'] (A : Rep ℤ G')
    (q : ℕ) [NeZero q]
    {y y' : (Fin q → G') → A}
    (hy : inhomogeneousCochains.d A q y = 0) (hy' : inhomogeneousCochains.d A q y' = 0)
    (h : y = y') :
    CFT.Cup.tateCocycleClass A q y hy = CFT.Cup.tateCocycleClass A q y' hy' := by
  subst h; rfl

/-- **Coefficient functoriality on a degree-`2` Tate cocycle class.** For a
morphism `φ : A ⟶ B` of `G'`-representations, the Tate coefficient-functoriality
map `(tateCohomologyFunctor 2).map φ` sends the class of a `2`-cocycle `y` to the
class of the pulled-back cochain `σ ↦ φ (y σ)` (`CFT.Cup.pull` along the identity
group map). This is the naturality square of `Ĥ² ≅ H²`
(`tateCohomologyFunctor_map_comp_isoGroupCohomology`) combined with
`CFT.Cup.map_π_cocyclesMk`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥⁿ = Hⁿ` natural in coefficients
theorem tateFunctorMap_tateCocycleClass {k : Type} [CommRing k] {G' : Type} [Group G']
    [Finite G'] {A B : Rep k G'} (φ : A ⟶ B)
    (y : (Fin 2 → G') → A) (hy : inhomogeneousCochains.d A 2 y = 0) :
    ((tateCohomologyFunctor (R := k) (G := G') (2 : ℤ)).map φ).hom
        (CFT.Cup.tateCocycleClass A 2 y hy)
      = CFT.Cup.tateCocycleClass B 2 (CFT.Cup.pull (MonoidHom.id G') φ 2 y)
          (CFT.Cup.d_pull_eq_zero (MonoidHom.id G') φ 2 y hy) := by
  simp only [CFT.Cup.tateCocycleClass]
  -- Element form of the `Ĥ² ≅ H²` naturality square (via `NatTrans.naturality_apply`),
  -- evaluated at `iA.inv (π A (cocyclesMk y hy))`.
  have happ := NatTrans.naturality_apply
    (TateCohomology.isoGroupCohomology (R := k) (G := G') 2).hom φ
    ((Foundations.tateCohomologyIsoGroupCohomology A 2).inv.hom
      ((groupCohomology.π A 2).hom (groupCohomology.cocyclesMk y hy)))
  rw [show (TateCohomology.isoGroupCohomology (R := k) (G := G') 2).hom.app A
        = (Foundations.tateCohomologyIsoGroupCohomology A 2).hom from rfl,
      show (TateCohomology.isoGroupCohomology (R := k) (G := G') 2).hom.app B
        = (Foundations.tateCohomologyIsoGroupCohomology B 2).hom from rfl] at happ
  erw [ModuleCat.hom_inv_apply] at happ
  rw [groupCohomology.functor_map] at happ
  erw [CFT.Cup.map_π_cocyclesMk] at happ
  erw [← happ]
  erw [ModuleCat.inv_hom_apply]
  rfl

/-- **Tate-degree-`2` inflation on a cocycle class.** `tateInf2Gen A K` sends the
Tate class of a `K`-quotient cocycle `y` valued in `A^K` to the Tate class of its
inflation `CFT.Cup.pull (mk' K) (A^K ↪ A) y = σ ↦ (y (σ̄))`. This is `inf`
(`CFT.Foundations.inf`) transported through `Ĥ² ≅ H²`, made explicit via
`CFT.Cup.map_π_cocyclesMk`. -/
-- blueprint.tex foundations:inf (Def. 1.15), Tate degree-2 form.
-- Stated for a general coefficient ring `k` (this is precisely the composite
-- underlying `tateInf2Gen`, which is the `k = ℤ` case) to avoid the `ℤ`-module
-- instance diamond that arises from writing `Rep.ofHom (lift)` at `k = ℤ`.
theorem tateInfComposite_tateCocycleClass {k : Type} [CommRing k] {G' : Type} [Group G']
    [Finite G'] (A : Rep k G') (K : Subgroup G') [K.Normal] [Finite (G' ⧸ K)]
    (y : (Fin 2 → G' ⧸ K) → (A.quotientToInvariants K))
    (hy : inhomogeneousCochains.d (A.quotientToInvariants K) 2 y = 0) :
    ((Foundations.tateCohomologyIsoGroupCohomology (A.quotientToInvariants K) 2).hom ≫
        CFT.Foundations.inf A K 2 ≫
        (Foundations.tateCohomologyIsoGroupCohomology A 2).inv).hom
        (CFT.Cup.tateCocycleClass (A.quotientToInvariants K) 2 y hy)
      = CFT.Cup.tateCocycleClass A 2
          (CFT.Cup.pull (QuotientGroup.mk' K)
            (Rep.ofHom (A.ρ.quotientToInvariants_lift K)) 2 y)
          (CFT.Cup.d_pull_eq_zero (QuotientGroup.mk' K)
            (Rep.ofHom (A.ρ.quotientToInvariants_lift K)) 2 y hy) := by
  simp only [CFT.Cup.tateCocycleClass, ModuleCat.comp_apply]
  rw [Iso.inv_hom_id_apply, CFT.Foundations.inf, CFT.Cup.map_π_cocyclesMk]

omit [Finite G] [DecidableEq G] [Finite (G ⧸ H)] [DecidableEq (G ⧸ H)] in
/-- The composite pullback underlying `tateInfZ2` is, on underlying ℤ-values, the
naive inflation of `β`: `σ ↦ β (σ̄)`. Both coefficient maps involved
(`(zrepQuotInvIso H).inv` and the coefficient inclusion `ℤ^Δ ↪ ℤ`) act as the
identity on underlying integers. -/
-- blueprint.tex rem:finrec-inflation-lean ((ℤ)^Δ = ℤ, cochain level)
theorem inflZ_cochain_eq (β : (Fin 2 → G ⧸ H) → ℤ) :
    CFT.Cup.pull (QuotientGroup.mk' H)
        (Rep.ofHom ((Zrep : Rep ℤ G).ρ.quotientToInvariants_lift H)) 2
        (CFT.Cup.pull (M := (Zrep : Rep ℤ (G ⧸ H))) (MonoidHom.id (G ⧸ H))
          (zrepQuotInvIso H).inv 2 β)
      = fun σ => β (fun i => (QuotientGroup.mk (σ i))) := by
  funext σ
  rw [CFT.Cup.pull_apply, CFT.Cup.pull_apply]
  rfl

omit [Finite G] [DecidableEq G] [Finite (G ⧸ H)] [DecidableEq (G ⧸ H)] in
/-- The naive inflation `σ ↦ β (σ̄)` of an inhomogeneous `2`-cocycle `β` on
`G ⧸ H` is again a `2`-cocycle on `G` (ℤ coefficients). -/
-- blueprint.tex foundations:inf (Def. 1.15): inflation is a chain map (ℤ coeff)
theorem inflZ_cocycle (β : (Fin 2 → G ⧸ H) → ℤ)
    (hβ : inhomogeneousCochains.d (Zrep : Rep ℤ (G ⧸ H)) 2 β = 0) :
    inhomogeneousCochains.d (Zrep : Rep ℤ G) 2
        (fun σ => β (fun i => (QuotientGroup.mk (σ i)))) = 0 := by
  rw [← inflZ_cochain_eq H β]
  exact CFT.Cup.d_pull_eq_zero (QuotientGroup.mk' H)
    (Rep.ofHom ((Zrep : Rep ℤ G).ρ.quotientToInvariants_lift H)) 2 _
    (CFT.Cup.d_pull_eq_zero (A := (Zrep : Rep ℤ (G ⧸ H))) (MonoidHom.id (G ⧸ H))
      (zrepQuotInvIso H).inv 2 β hβ)

omit [DecidableEq G] [DecidableEq (G ⧸ H)] in
/-- **`finrec-5-4-2` — explicit cochain description of `tateInfZ2`.** The
ℤ-coefficient Tate-degree-`2` inflation sends the class of an inhomogeneous
`2`-cocycle `β : (Fin 2 → G ⧸ H) → ℤ` to the class of the inflated cocycle
`(σ₁, σ₂) ↦ β (σ̄₁, σ̄₂)`, i.e. precomposition of `β` with the quotient map on the
two group arguments (ℤ coefficients, trivial action). -/
-- blueprint.tex foundations:inf (Def. 1.15); eq:finrec-infl-cup (ℤ-inflation on Ĥ²)
theorem tateInfZ2_tateCocycleClass (β : (Fin 2 → G ⧸ H) → ℤ)
    (hβ : inhomogeneousCochains.d (Zrep : Rep ℤ (G ⧸ H)) 2 β = 0) :
    (tateInfZ2 H).hom (CFT.Cup.tateCocycleClass (Zrep : Rep ℤ (G ⧸ H)) 2 β hβ)
      = CFT.Cup.tateCocycleClass (Zrep : Rep ℤ G) 2
          (fun σ => β (fun i => (QuotientGroup.mk (σ i))))
          (inflZ_cocycle H β hβ) := by
  -- Unfold `tateInfZ2` as the two functorial maps and apply the two bridges.
  simp only [tateInfZ2, ModuleCat.comp_apply]
  rw [tateFunctorMap_tateCocycleClass]
  unfold tateInf2Gen
  rw [tateInfComposite_tateCocycleClass]
  exact tateCocycleClass_congr (Zrep : Rep ℤ G) 2 _ _ (inflZ_cochain_eq H β)

omit [Finite G] [DecidableEq G] [Finite (G ⧸ H)] [DecidableEq (G ⧸ H)] in
/-- Every class of `Ĥ²(Γ', A)` is the Tate class of an explicit inhomogeneous `2`-cocycle
(surjectivity of `groupCohomology.π` transported along `Ĥ² ≅ H²`).  Extracted from
`infl_cup`, which needs a cocycle representative of `β̄ ∈ Ĥ²(Γ/Δ, ℤ)`. -/
theorem exists_cocycle_tateCocycleClass_two {G' : Type} [Group G'] [Finite G'] (A : Rep ℤ G')
    (β : tateCohomology A (2 : ℤ)) :
    ∃ (y : (Fin 2 → G') → A) (hy : inhomogeneousCochains.d A 2 y = 0),
      β = CFT.Cup.tateCocycleClass A 2 y hy := by
  set e := Foundations.tateCohomologyIsoGroupCohomology A 2 with he
  have : Epi (groupCohomology.π A 2) := by
    change Epi ((groupCohomology.inhomogeneousCochains A).homologyπ 2)
    infer_instance
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (groupCohomology.π A 2)).1 inferInstance (e.hom β)
  have hy : inhomogeneousCochains.d A 2 (groupCohomology.iCocycles A 2 c) = 0 := by
    have h := (groupCohomology.inhomogeneousCochains A).iCycles_d (i := 2) (j := 2 + 1)
    have h2 := congrArg (fun m : groupCohomology.cocycles A 2 ⟶ _ => m.hom c) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, CochainComplex.of.d] at h2
    exact h2
  refine ⟨groupCohomology.iCocycles A 2 c, hy, ?_⟩
  have hmk : groupCohomology.cocyclesMk (groupCohomology.iCocycles A 2 c) hy = c := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A 2)).1 inferInstance
    rw [groupCohomology.iCocycles_mk]
  rw [CFT.Cup.tateCocycleClass, hmk, hc, he, ModuleCat.inv_hom_apply]

omit [DecidableEq G] [DecidableEq (G ⧸ H)] in
set_option backward.isDefEq.respectTransparency false in
/-- **`infl_cup` (`eq:finrec-infl-cup`): the deflation–cup identity.** For
`z ∈ Ĥ⁰_T(Γ,B) = Bᴳ/N_Γ B` (packaged as `z : cokernel (tateH0Norm B)`) and
`β̄ ∈ Ĥ²(Γ/Δ, ℤ)`,

    z ∪ inf β̄  =  inf (def(z) ∪ β̄)   in Ĥ²(Γ, B).

The left cup is the whole-group Tate cup `nakayamaCup B` (`CFT.Cup.tateCup` at
bidegree `(0,2)` for the trivial pairing `B ⊗ ℤ → B`), paired with the ℤ-inflation
`tateInfZ2` of `β̄`; the `Ĥ⁰` slot is `z` transported via
`tateCohomologyIsoNormQuotient`.  The right cup is the quotient-group cup
`nakayamaCup (B^Δ)`, whose degree-`0` Tate slot is `def(z) = deflation B H z`
(NOT inflation — the ordinary inflation–cup rule `cup:res-cor-inf`(ii) does not
apply to the Tate `Ĥ⁰` slot), then inflated by `tateInf2`. -/
-- blueprint.tex eq:finrec-infl-cup (deflation–cup identity, degree-0 Tate slot via deflation)
-- Long proof (≈90 tactic lines after extracting `exists_cocycle_tateCocycleClass_two`);
-- three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: both cups are evaluated on explicit representatives via
--   the `p = 0` Tate cup formula `tateCup_explicit_p0`, which needs, for *each* side, the
--   degree-0 cocycle (`hx0`, `hx0'`) and the degree-2 cup-cocycle witness (`hLHS`, `hInner`)
--   stated at full type over `B` and `B^Δ`.
-- * General lemma to extract, or a construction to fix?  The cocycle-representative step was
--   extracted (`exists_cocycle_tateCocycleClass_two`; the Cup copy `exists_tateCocycleClass`
--   is private).  `hx0`/`hx0'` are the same fact over different coefficient carriers but
--   need different `simp` sets (`B^Δ` is a submodule), so a shared lemma would not shorten.
-- * Strategy suboptimal or circular?  Not circular (it cites only `tateCup_explicit_p0`,
--   `tateInf2_tateCocycleClass`, `deflation_apply_π`); the abstract route through
--   `cup:res-cor-inf` does not apply to the Tate `Ĥ⁰` slot (see the docstring).
theorem infl_cup (z : ↑(cokernel (tateH0Norm B)))
    (β : tateCohomology (Zrep : Rep ℤ (G ⧸ H)) (2 : ℤ)) :
    (nakayamaCup B).hom
        ((tateCohomologyIsoNormQuotient B).inv.hom z ⊗ₜ[ℤ] (tateInfZ2 H).hom β)
      = (tateInf2 B H).hom  -- section-fixed `tateInf2` (at section variables `B`, `H`)
          ((nakayamaCup (B.quotientToInvariants H)).hom
            ((tateCohomologyIsoNormQuotient (B.quotientToInvariants H)).inv.hom
                ((deflation B H).hom z) ⊗ₜ[ℤ] β)) := by
  -- Choose an invariant representative `b ∈ Bᴳ` for `z` and a `2`-cocycle `βc` for `β`.
  have : Epi ((groupCohomology.H0Iso B).inv ≫ cokernel.π (tateH0Norm B)) := epi_comp _ _
  obtain ⟨b, hbz⟩ := (ModuleCat.epi_iff_surjective
    ((groupCohomology.H0Iso B).inv ≫ cokernel.π (tateH0Norm B))).1 inferInstance z
  have hb : z = (cokernel.π (tateH0Norm B)).hom ((groupCohomology.H0Iso B).inv.hom b) := by
    rw [← hbz]; rfl
  obtain ⟨βc, hβc, hβ⟩ := exists_cocycle_tateCocycleClass_two (Zrep : Rep ℤ (G ⧸ H)) β
  subst hb hβ
  -- The representative `b` viewed inside `(B^Δ)^{Γ/Δ}`.
  set b' := invariantsQuotientBwd B H b with hb'
  -- `def` carries the coset of `b` to the coset of the same `b` inside `(B^Δ)^{Γ/Δ}`.
  have hE : invariantsQuotientId B H =
      (groupCohomology.H0Iso (B.quotientToInvariants H)) ≪≫ (invariantsQuotientIso B H) ≪≫
        (groupCohomology.H0Iso B).symm := by
    apply Iso.ext
    change Foundations.inf B H 0 = _
    simp only [Iso.trans_hom, Iso.symm_hom]
    exact inf_zero_eq B H
  have hinv : (invariantsQuotientId B H).inv =
      (groupCohomology.H0Iso B).hom ≫ (invariantsQuotientIso B H).inv ≫
        (groupCohomology.H0Iso (B.quotientToInvariants H)).inv := by
    rw [hE, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  have hbb : (invariantsQuotientId B H).inv.hom ((groupCohomology.H0Iso B).inv.hom b)
      = (groupCohomology.H0Iso (B.quotientToInvariants H)).inv.hom b' := by
    rw [hinv]
    simp only [ModuleCat.comp_apply]
    rw [ModuleCat.hom_inv_apply]
    rfl
  -- The degree-0 Tate slots on both sides in `tateH0Class` form.
  rw [CFT.Cup.tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv B b,
    tateInfZ2_tateCocycleClass H βc hβc,
    deflation_apply_π B H ((groupCohomology.H0Iso B).inv.hom b), hbb,
    CFT.Cup.tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv (B.quotientToInvariants H) b']
  -- Both cups become explicit degree-2 cochains via the `p = 0` Tate cup formula.
  simp only [nakayamaCup, ModuleCat.comp_apply]
  have hp0B := CFT.Cup.tateCup_explicit_p0 B (Zrep : Rep ℤ G) B (trivPairing B) b 2
    (fun σ => βc fun i => QuotientGroup.mk (σ i)) (inflZ_cocycle H βc hβc)
  have hp0BD := CFT.Cup.tateCup_explicit_p0 (B.quotientToInvariants H) (Zrep : Rep ℤ (G ⧸ H))
    (B.quotientToInvariants H) (trivPairing (B.quotientToInvariants H)) b' 2 βc hβc
  simp only [Nat.cast_ofNat] at hp0B hp0BD
  rw [hp0B, hp0BD]
  -- Collapse the bookkeeping `eqToHom`s (all degree indices are `2`).
  simp only [Nat.reduceAdd, Nat.cast_ofNat, eqToHom_refl,
    ← ModuleCat.comp_apply, Category.assoc]
  -- The explicit `B`-valued / `(B^Δ)`-valued cup cochains and their cocycle proofs.
  have hx0 : (inhomogeneousCochains.d B 0).hom (fun _ => (b : B)) = 0 := by
    ext g
    simp only [inhomogeneousCochains.d, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
      b.2 (g 0), Pi.zero_apply (M := fun _ => B), Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, Fin.val_zero, zero_add, pow_one, neg_one_smul, add_neg_cancel]
  have hx0' : (inhomogeneousCochains.d (B.quotientToInvariants H) 0).hom
      (fun _ => (b' : B.quotientToInvariants H)) = 0 := by
    ext g
    simp only [inhomogeneousCochains.d, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
      b'.2 (g 0), Pi.zero_apply (M := fun _ => B.quotientToInvariants H), Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, Fin.val_zero, zero_add, pow_one, ZeroMemClass.coe_zero,
      Submodule.coe_add, SetLike.val_smul, neg_one_smul, add_neg_cancel]
  have hLHS : inhomogeneousCochains.d B 2
      (fun g => (trivPairing B).hom (CFT.Cup.cupCochain B (Zrep : Rep ℤ G) 0 2
        (fun _ => (b : B)) (fun σ => βc fun i => QuotientGroup.mk (σ i)) g)) = 0 :=
    CFT.Cup.d_cochain_comp_eq_zero (trivPairing B)
      (CFT.Cup.cupCochain B (Zrep : Rep ℤ G) 0 2 (fun _ => (b : B))
        (fun σ => βc fun i => QuotientGroup.mk (σ i)))
      (CFT.Cup.cupCochain_cocycle B (Zrep : Rep ℤ G) 0 2 (fun _ => (b : B))
        (fun σ => βc fun i => QuotientGroup.mk (σ i)) hx0 (inflZ_cocycle H βc hβc))
  have hInner : inhomogeneousCochains.d (B.quotientToInvariants H) 2
      (fun g => (trivPairing (B.quotientToInvariants H)).hom
        (CFT.Cup.cupCochain (B.quotientToInvariants H) (Zrep : Rep ℤ (G ⧸ H)) 0 2
          (fun _ => (b' : B.quotientToInvariants H)) βc g)) = 0 :=
    CFT.Cup.d_cochain_comp_eq_zero (trivPairing (B.quotientToInvariants H))
      (CFT.Cup.cupCochain (B.quotientToInvariants H) (Zrep : Rep ℤ (G ⧸ H)) 0 2
        (fun _ => (b' : B.quotientToInvariants H)) βc)
      (CFT.Cup.cupCochain_cocycle (B.quotientToInvariants H) (Zrep : Rep ℤ (G ⧸ H)) 0 2
        (fun _ => (b' : B.quotientToInvariants H)) βc hx0' hβc)
  -- Recognise both sides as explicit Tate cocycle classes (defeq: the `𝟙`/`eqToHom`
  -- casts and proof-irrelevant cocycle witnesses drop out).
  change CFT.Cup.tateCocycleClass B 2
        (fun g => (trivPairing B).hom (CFT.Cup.cupCochain B (Zrep : Rep ℤ G) 0 2
          (fun _ => (b : B)) (fun σ => βc fun i => QuotientGroup.mk (σ i)) g)) hLHS
      = (tateInf2 B H).hom (CFT.Cup.tateCocycleClass (B.quotientToInvariants H) 2
          (fun g => (trivPairing (B.quotientToInvariants H)).hom
            (CFT.Cup.cupCochain (B.quotientToInvariants H) (Zrep : Rep ℤ (G ⧸ H)) 0 2
              (fun _ => (b' : B.quotientToInvariants H)) βc g)) hInner)
  -- Push `tateInf2` through the explicit cocycle class on the RHS.
  rw [tateInf2_tateCocycleClass B H
        (fun g => (trivPairing (B.quotientToInvariants H)).hom
          (CFT.Cup.cupCochain (B.quotientToInvariants H) (Zrep : Rep ℤ (G ⧸ H)) 0 2
            (fun _ => (b' : B.quotientToInvariants H)) βc g))
        hInner ?_]
  · -- Both sides are the class of the same explicit `B`-valued 2-cochain.
    refine tateCocycleClass_congr B 2 _ _ ?_
    funext σ
    simp only [CFT.Cup.cupCochain_apply, trivPairing, Rep.hom_hom_rightUnitor]
    -- `b'.1.1 = b.1` and the `Zrep` action is trivial, so both cochains agree.
    rfl
  · -- The inflated RHS cochain is again a 2-cocycle: it equals the LHS cochain.
    convert hLHS using 2
    funext σ
    simp only [CFT.Cup.cupCochain_apply, trivPairing, Rep.hom_hom_rightUnitor]
    rfl

/-! ## Character value under inflation (`prop:finrec-inflation`)

The blueprint proof of `prop:finrec-inflation` (lines ~4716-4736) opens with the
character identity: writing `χ = inf χ̄`, one has `χ = χ̄ ∘ pr` as characters, so
`χ(σ) = χ̄(σ̄)` with `σ̄ = pr σ`.  We formalise this as compatibility of the
character-evaluation map `charEval` (`NakayamaMap.lean`) with degree-1 inflation
on `ℚ/ℤ`.  Since the coefficient module `QZMod` is the *trivial* module `ℚ/ℤ`, its
`Δ`-invariants are all of `ℚ/ℤ` and the induced `Γ/Δ`-action is again trivial, so
inflation of `H¹(Γ/Δ, ℚ/ℤ)` is well-typed after the coefficient identification
`(ℚ/ℤ)^Δ ≅ ℚ/ℤ`. -/

section CharInflation

/-- The underlying linear equivalence of `qzModQuotInvIso`: the `Δ`-invariants of
the trivial `ℚ/ℤ`-module are all of `ℚ/ℤ` (mirrors `zrepInvEquiv` for `ℤ`). -/
-- blueprint.tex prop:finrec-inflation ((ℚ/ℤ)^Δ = ℚ/ℤ, module level)
@[implicit_reducible]
noncomputable def qzModInvEquiv :
    Representation.invariants ((QZMod (G := G)).ρ.comp H.subtype) ≃ₗ[ℤ]
      (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :=
  haveI : Representation.IsTrivial ((QZMod (G := G)).ρ.comp H.subtype) :=
    ⟨fun g => by ext x; simp⟩
  (LinearEquiv.ofEq _ _
      (Representation.invariants_eq_top ((QZMod (G := G)).ρ.comp H.subtype))).trans
    Submodule.topEquiv

/-- **The coefficient identification** `(ℚ/ℤ)^Δ ≅ ℚ/ℤ` (`prop:finrec-inflation`):
the module of `Δ`-invariants of the trivial `Γ`-module `ℚ/ℤ` is all of `ℚ/ℤ`, and
the induced `Γ/Δ`-action is again trivial, so
`(QZMod : Rep ℤ Γ).quotientToInvariants H ≅ (QZMod : Rep ℤ (Γ/Δ))`.  Mirrors
`zrepQuotInvIso` for the `ℤ`-coefficient case; it is what lets degree-1
inflation on `ℚ/ℤ` be formed. -/
-- blueprint.tex prop:finrec-inflation ((ℚ/ℤ)^Δ = ℚ/ℤ)
@[implicit_reducible]
noncomputable def qzModQuotInvIso :
    (QZMod (G := G)).quotientToInvariants H ≅ (QZMod (G := G ⧸ H)) :=
  Rep.mkIso <| Representation.Equiv.mk (qzModInvEquiv H) (fun g => by
    refine QuotientGroup.induction_on g fun a => ?_
    ext x
    rfl)

/-- **Degree-1 inflation on `ℚ/ℤ`** `inf : H¹(Γ/Δ, ℚ/ℤ) ⟶ H¹(Γ, ℚ/ℤ)`, obtained
from the ordinary inflation `CFT.Foundations.inf (QZMod) H 1` on
`H¹(Γ/Δ, (ℚ/ℤ)^Δ) ⟶ H¹(Γ, ℚ/ℤ)` after transporting the source along the
coefficient identification `qzModQuotInvIso`.  This is `χ̄ ↦ inf χ̄` of the
blueprint. -/
-- blueprint.tex prop:finrec-inflation (degree-1 inflation `inf` on H¹(-, ℚ/ℤ))
@[implicit_reducible]
noncomputable def qzModInf1 :
    groupCohomology (QZMod (G := G ⧸ H)) 1 ⟶ groupCohomology (QZMod (G := G)) 1 :=
  groupCohomology.map (MonoidHom.id (G ⧸ H)) (qzModQuotInvIso H).inv 1 ≫
    Foundations.inf (QZMod (G := G)) H 1

/-- The canonical `ℤ`-linear map `ℚ ⧸ (ℤ·1) → ℚ/ℤ` between the two presentations
of `ℚ/ℤ` used in this development: the coefficient module `QZMod` of
`groupCohomology`/`hOneQModZIsoHom` uses `ℚ ⧸ Submodule.span ℤ {1}`, while the
invariant-map target `CFT.ClassFormations.QModZ` uses `ℚ ⧸ AddSubgroup.zmultiples 1`;
these two subgroups of `ℚ` coincide, so the induced map is the canonical
identification.  It is the common target in which the two character values of
`charEval_inf` (landing a priori in `ZMod #Γ` resp. `ZMod #(Γ/Δ)`) are compared. -/
-- blueprint.tex prop:finrec-inflation (comparison target ℚ/ℤ for character values)
@[implicit_reducible]
noncomputable def spanToZmultiples :
    (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) →ₗ[ℤ] CFT.ClassFormations.QModZ :=
  Submodule.liftQ _ CFT.ClassFormations.qmodHom.toIntLinearMap (by
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change CFT.ClassFormations.qmodHom 1 = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _))

set_option linter.unusedDecidableInType false in
/-- **Reduction of `charEval` to the underlying `ℚ/ℤ` value.**  The character
value `charEval χ σ ∈ ZMod #Γ`, pushed into `ℚ/ℤ` by the standard embedding
`zmodToQModZ` (`1 ↦ 1/#Γ`, i.e. `(cyclicTargetAddEquivZMod).symm` into
`cyclicTarget #Γ ↪ ℚ/ℤ`), equals the underlying `ℚ/ℤ`-value
`(hOneQModZIsoHom).hom.hom χ σ` of the character (transported by the canonical
`spanToZmultiples`).  Both `cyclicTargetAddEquivZMod` and `zmodQZTorsionEquiv`
(used inside `charEval`) unfold to the same `#Γ`-torsion identification
`(1/#Γ)ℤ/ℤ ≅ ZMod #Γ`, so this is pure coefficient bookkeeping. -/
-- blueprint.tex prop:finrec-inflation (charEval value = underlying ℚ/ℤ value)
lemma zmodToQModZ_charEval {G' : Type} [Group G'] [Finite G'] [DecidableEq G']
    (hn : Nat.card G' ≠ 0) (χ : groupCohomology (QZMod (G := G')) 1)
    (σ : Additive (Abelianization G')) :
    zmodToQModZ hn (charEval (G := G') χ σ)
      = spanToZmultiples ((hOneQModZIsoHom G').hom.hom χ σ) := by
  -- **Helper.**  On `ZMod #G'`, the standard embedding `zmodToQModZ` factors as
  -- `spanToZmultiples ∘ zmodQZ`: both `cyclicTargetAddEquivZMod` (used in
  -- `zmodToQModZ`) and `zmodQZ` (used in `charEval`) send the generator `1` to
  -- `1/#G'`, so they agree after the canonical `ℚ/ℤ` bridge `spanToZmultiples`.
  have key : ∀ a : ZMod (Nat.card G'),
      zmodToQModZ hn a = spanToZmultiples (zmodQZ (G := G') a) := by
    intro a
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    -- The `#G'`-torsion generator `1/#G' ∈ (1/#G')ℤ/ℤ`.
    have hsymm : (CFT.ClassFormations.cyclicTargetAddEquivZMod hn).symm
          ((k : ZMod (Nat.card G')))
        = (k : ℤ) • (⟨CFT.ClassFormations.cyclicGen (Nat.card G'),
            AddSubgroup.mem_zmultiples _⟩ :
              CFT.ClassFormations.cyclicTarget (Nat.card G')) := by
      rw [CFT.ClassFormations.cyclicTargetAddEquivZMod, AddEquiv.symm_symm,
        zmodAddEquivOfGenerator_apply_intCast]
    -- LHS value: `k • (1/#G')`.
    have hL : zmodToQModZ hn ((k : ZMod (Nat.card G')))
        = (k : ℤ) • CFT.ClassFormations.cyclicGen (Nat.card G') := by
      simp only [zmodToQModZ, AddMonoidHom.coe_comp, Function.comp_apply,
        AddEquiv.coe_toAddMonoidHom]
      rw [hsymm, map_zsmul]
      rfl
    -- RHS value: `spanToZmultiples (mk (k/#G')) = qmod (k/#G') = k • (1/#G')`.
    have hmk : ∀ q : ℚ, spanToZmultiples (Submodule.Quotient.mk q)
        = CFT.ClassFormations.qmodHom q := fun _ => rfl
    have hR : spanToZmultiples (zmodQZ (G := G') ((k : ZMod (Nat.card G'))))
        = (k : ℤ) • CFT.ClassFormations.cyclicGen (Nat.card G') := by
      rw [zmodQZ_intCast, hmk, CFT.ClassFormations.cyclicGen, CFT.ClassFormations.qmod,
        ← map_zsmul]
      congr 1
      rw [zsmul_eq_mul]; ring
    rw [hL, hR]
  rw [key (charEval (G := G') χ σ)]
  congr 1
  -- `zmodQZ (charEval χ σ) = (hOneQModZIsoHom).hom.hom χ σ`: `charEval` is the
  -- pullback of this value along `zmodQZTorsionEquiv`, whose underlying map is
  -- `zmodQZ`, so applying `zmodQZ` recovers the value.
  rw [charEval, ← zmodQZTorsionEquiv_apply_coe, AddEquiv.apply_symm_apply]

omit [Finite G] [DecidableEq G] [Finite (G ⧸ H)] [DecidableEq (G ⧸ H)] in
open groupCohomology in
/-- **Coefficient identification is the identity on `ℚ/ℤ` vectors.**  The composite
`ψ ∘ φ⁻¹` of the coefficient inclusion `ψ = quotientToInvariants_lift`
(`(ℚ/ℤ)^Δ ↪ ℚ/ℤ`) with the inverse of the coefficient iso
`φ = qzModQuotInvIso` (`ℚ/ℤ ≅ (ℚ/ℤ)^Δ`) is the identity on the underlying
`ℚ/ℤ = ℚ ⧸ span ℤ {1}` vectors. -/
-- blueprint.tex prop:finrec-inflation (coefficient identification = id on ℚ/ℤ)
lemma qzModInf1_coeff_id (v : (QZMod (G := G ⧸ H)).V) :
    (Rep.ofHom ((QZMod (G := G)).ρ.quotientToInvariants_lift H)).hom
        ((qzModQuotInvIso H).inv.hom v) = v := rfl

omit [Finite G] [DecidableEq G] [Finite (G ⧸ H)] [DecidableEq (G ⧸ H)] in
open groupCohomology in
/-- **Degree-1 bridge for `qzModInf1`.**  On a `1`-cocycle representative `f` of a
class in `H¹(Γ/Δ, ℚ/ℤ)`, the inflated class `qzModInf1 H (H1π f)`, read off through
the trivial-module presentation `H1IsoOfIsTrivial`, is the character
`x ↦ f (pr x)` on `Γ` — inflation is precomposition with the quotient map
`Γ ↠ Γ/Δ` on cocycles, the coefficient identification being the identity on
`ℚ/ℤ` vectors (`qzModInf1_coeff_id`). -/
-- blueprint.tex prop:finrec-inflation (inflation on H¹ = precompose with Γ ↠ Γ/Δ)
lemma H1IsoOfIsTrivial_qzModInf1 (f : cocycles₁ (QZMod (G := G ⧸ H))) (x : G) :
    (groupCohomology.H1IsoOfIsTrivial (QZMod (G := G))).hom
        (qzModInf1 H (H1π (QZMod (G := G ⧸ H)) f)) (Additive.ofMul x)
      = (f : (G ⧸ H) → (QZMod (G := G ⧸ H)).V) (QuotientGroup.mk' H x) := by
  rw [show qzModInf1 H
      = groupCohomology.map (MonoidHom.id (G ⧸ H)) (qzModQuotInvIso H).inv 1 ≫
          Foundations.inf (QZMod (G := G)) H 1 from rfl,
    ModuleCat.comp_apply, H1π_comp_map_apply]
  change (groupCohomology.H1IsoOfIsTrivial (QZMod (G := G))).hom
      (groupCohomology.map (QuotientGroup.mk' H)
          (Rep.ofHom ((QZMod (G := G)).ρ.quotientToInvariants_lift H)) 1
        (H1π _ (mapCocycles₁ (MonoidHom.id (G ⧸ H)) (qzModQuotInvIso H).inv f)))
      (Additive.ofMul x) = _
  rw [H1π_comp_map_apply, H1IsoOfIsTrivial_H1π_apply_apply, coe_mapCocycles₁]
  change (Rep.ofHom ((QZMod (G := G)).ρ.quotientToInvariants_lift H)).hom
      ((mapCocycles₁ (MonoidHom.id (G ⧸ H)) (qzModQuotInvIso H).inv f : _ → _)
        (QuotientGroup.mk' H x)) = _
  rw [coe_mapCocycles₁]
  exact qzModInf1_coeff_id H _

/-- Value of the presentation `hOneQModZIsoHom` on a generator `of x`, unfolded to
the underlying trivial-module character `H1IsoOfIsTrivial`. -/
-- blueprint.tex prop:finrec-inflation (hOneQModZIsoHom on generators)
lemma hOneQModZIsoHom_apply_of {G' : Type} [Group G'] [Finite G']
    (w : groupCohomology (QZMod (G := G')) 1) (x : G') :
    (hOneQModZIsoHom G').hom.hom w (Additive.ofMul (Abelianization.of x))
      = (groupCohomology.H1IsoOfIsTrivial (QZMod (G := G'))).hom w (Additive.ofMul x) := by
  have h := Foundations.hOneQModZIsoHom_apply (G := G') w (Additive.ofMul (Abelianization.of x))
  rw [Foundations.homAbelianizationAddEquiv_apply_of] at h
  exact h

omit [DecidableEq G] [DecidableEq (G ⧸ H)] in
/-- **Inflation-naturality of `hOneQModZIsoHom`.**  Under the presentation
`H¹(·, ℚ/ℤ) ≅ Hom(·ᵃᵇ, ℚ/ℤ)` (`hOneQModZIsoHom`), degree-1 inflation
`qzModInf1 : H¹(Γ/Δ, ℚ/ℤ) → H¹(Γ, ℚ/ℤ)` becomes precomposition with
`pr : Γᵃᵇ → (Γ/Δ)ᵃᵇ` on characters: `inf χ̄` is the character `σ ↦ χ̄(pr σ)`.
This is the character identity `χ = χ̄ ∘ pr` of the blueprint proof of
`prop:finrec-inflation` (lines ~4716-4736), mirroring the `res`/`cor`-naturality
squares of `hOneQModZIsoHom` in `CFT.Foundations.Transfer`
(`cor_hOne_eq_precomp_ver`) but for inflation along `Γ ↠ Γ/Δ`. -/
-- blueprint.tex prop:finrec-inflation (inf on H¹(-,ℚ/ℤ) = precompose with pr)
lemma hOneQModZIsoHom_qzModInf1 (χ : groupCohomology (QZMod (G := G ⧸ H)) 1)
    (σ : Additive (Abelianization G)) :
    (hOneQModZIsoHom (G ⧸ H)).hom.hom χ ((pr H).hom σ)
      = (hOneQModZIsoHom G).hom.hom (qzModInf1 H χ) σ := by
  -- Both sides are `ℤ`-linear characters of `Γᵃᵇ` (the RHS as a function of `σ`,
  -- the LHS as `χ̄ ∘ pr`); compare them on the generators `ofMul (of x)`.
  revert σ
  suffices h : (((hOneQModZIsoHom (G ⧸ H)).hom.hom χ).toAddMonoidHom).comp
        ((pr H).hom.toAddMonoidHom)
      = ((hOneQModZIsoHom G).hom.hom (qzModInf1 H χ)).toAddMonoidHom by
    intro σ
    exact DFunLike.congr_fun h σ
  refine Foundations.additive_abelianization_hom_ext G _ _ fun x => ?_
  -- Represent `χ` by a `1`-cocycle `f` (`H1π` is epi, hence onto).
  obtain ⟨f, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (groupCohomology.H1π (QZMod (G := G ⧸ H)))).1 inferInstance χ
  -- LHS: `pr (of x) = of (mk' H x)`, then unfold the `Γ/Δ`-side presentation.
  rw [AddMonoidHom.comp_apply]
  change (hOneQModZIsoHom (G ⧸ H)).hom.hom (groupCohomology.H1π _ f)
      ((pr H).hom (Additive.ofMul (Abelianization.of x)))
      = (hOneQModZIsoHom G).hom.hom (qzModInf1 H (groupCohomology.H1π _ f))
          (Additive.ofMul (Abelianization.of x))
  have hpr : (pr H).hom (Additive.ofMul (Abelianization.of x))
      = Additive.ofMul (Abelianization.of (QuotientGroup.mk' H x)) := by
    change Additive.ofMul (Abelianization.map (QuotientGroup.mk' H) (Abelianization.of x)) = _
    rw [Abelianization.map_of]
  rw [hpr, hOneQModZIsoHom_apply_of, hOneQModZIsoHom_apply_of]
  -- Both reduce to a cocycle value; the bridge lemma matches them.
  rw [groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply, H1IsoOfIsTrivial_qzModInf1]
  rfl

omit [DecidableEq G] [DecidableEq (G ⧸ H)] in
/-- **Character value is invariant under inflation** (`prop:finrec-inflation`,
blueprint.tex proof lines ~4716-4736: as characters `χ = inf χ̄ = χ̄ ∘ pr`, so
`χ(σ) = χ̄(σ̄)` with `σ̄ = pr σ`).  The character-evaluation values land in
`ZMod #Γ` (for `charEval (inf χ̄) σ`) resp. `ZMod #(Γ/Δ)` (for `charEval χ̄ σ̄`);
they are compared in the common target `ℚ/ℤ` via the `zmodToQModZ` embeddings
(`1 ↦ 1/#Γ` resp. `1 ↦ 1/#(Γ/Δ)`), exactly the embeddings used by `infl_inv`.
No added hypotheses.

Recipe (deferred to `finrec-5-5-1-1`): `charEval` factors through
`hOneQModZIsoHom` (`H¹(G,ℚ/ℤ) ≅ Hom(Gᵃᵇ,ℚ/ℤ)`) and abelianization; degree-1
inflation corresponds to precomposition with `pr : Γᵃᵇ → (Γ/Δ)ᵃᵇ` on
`Hom(-,ℚ/ℤ)` (naturality of `hOneQModZIsoHom`, cf. the `res`/`cor` compatibility
in `CFT.Foundations.Transfer`), and `zmodToQModZ ∘ zmodQZTorsionEquiv.symm`
recovers the underlying `ℚ/ℤ` value. -/
-- blueprint.tex prop:finrec-inflation (χ̄(σ̄) = (inf χ̄)(σ))
theorem charEval_inf (χ : groupCohomology (QZMod (G := G ⧸ H)) 1)
    (σ : Additive (Abelianization G)) :
    zmodToQModZ
        (show Nat.card (G ⧸ H) ≠ 0 from
          Nat.card_ne_zero.mpr ⟨⟨1⟩, Finite.of_fintype _⟩)
        (charEval (G := G ⧸ H) χ ((pr H).hom σ))
      = zmodToQModZ
        (show Nat.card G ≠ 0 from Nat.card_ne_zero.mpr ⟨⟨1⟩, Finite.of_fintype _⟩)
        (charEval (G := G) (qzModInf1 H χ) σ) := by
  classical
  rw [zmodToQModZ_charEval, zmodToQModZ_charEval]
  exact congrArg spanToZmultiples (hOneQModZIsoHom_qzModInf1 H χ σ)

/-- The underlying linear equivalence of `qrepQuotInvIso`: the `Δ`-invariants of
the trivial `ℚ`-module are all of `ℚ` (mirrors `zrepInvEquiv` for `ℤ`). -/
-- blueprint.tex rem:finrec-inflation-lean ((ℚ)^Δ = ℚ, module level)
@[implicit_reducible]
noncomputable def qrepInvEquiv :
    Representation.invariants ((Rep.trivial ℤ G ℚ).ρ.comp H.subtype) ≃ₗ[ℤ] ℚ :=
  haveI : Representation.IsTrivial ((Rep.trivial ℤ G ℚ).ρ.comp H.subtype) :=
    ⟨fun g => by ext x; simp⟩
  (LinearEquiv.ofEq _ _
      (Representation.invariants_eq_top ((Rep.trivial ℤ G ℚ).ρ.comp H.subtype))).trans
    Submodule.topEquiv

/-- **The coefficient identification** `(ℚ)^Δ = ℚ` (mirrors `zrepQuotInvIso`):
`(Rep.trivial ℤ Γ ℚ).quotientToInvariants H ≅ Rep.trivial ℤ (Γ/Δ) ℚ`. This is the
middle-term identification used to exhibit the `H`-invariants sequence of
`Foundations.qSES G` as isomorphic to `Foundations.qSES (G ⧸ H)`. -/
-- blueprint.tex rem:finrec-inflation-lean ((ℚ)^Δ = ℚ)
@[implicit_reducible]
noncomputable def qrepQuotInvIso :
    (Rep.trivial ℤ G ℚ).quotientToInvariants H ≅ (Rep.trivial ℤ (G ⧸ H) ℚ) :=
  Rep.mkIso <| Representation.Equiv.mk (qrepInvEquiv H) (fun g => by
    refine QuotientGroup.induction_on g fun a => ?_
    ext x
    rfl)

/-- **Coefficient naturality of the Tate↔group comparison `Ĥⁿ ≅ Hⁿ`** (degree 2).
For `φ : A ⟶ B` in `Rep ℤ G'`, the coefficient-functorial Tate map
`(tateCohomologyFunctor 2).map φ`, followed by `tateCohomologyIsoGroupCohomology`,
equals `tateCohomologyIsoGroupCohomology` followed by `groupCohomology.map id φ 2`.
This is naturality of `TateCohomology.isoGroupCohomology` in the coefficient
module. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ² ≅ H²` natural in coefficients
lemma tateIso_hom_naturality {G' : Type} [Group G'] [Finite G'] {A B : Rep ℤ G'}
    (φ : A ⟶ B) :
    (tateCohomologyFunctor (R := ℤ) (G := G') (2 : ℤ)).map φ ≫
        (Foundations.tateCohomologyIsoGroupCohomology B 2).hom
      = (Foundations.tateCohomologyIsoGroupCohomology A 2).hom ≫
        groupCohomology.map (MonoidHom.id G') φ 2 := by
  have h := (TateCohomology.isoGroupCohomology (R := ℤ) (G := G') 2).hom.naturality φ
  rw [show (TateCohomology.isoGroupCohomology (R := ℤ) (G := G') 2).hom.app A
        = (Foundations.tateCohomologyIsoGroupCohomology A 2).hom from rfl,
      show (TateCohomology.isoGroupCohomology (R := ℤ) (G := G') 2).hom.app B
        = (Foundations.tateCohomologyIsoGroupCohomology B 2).hom from rfl,
      groupCohomology.functor_map] at h
  exact h

omit [DecidableEq G] [DecidableEq (G ⧸ H)] in
-- blueprint.tex prop:finrec-inflation (δ-naturality under the quotient: δχ = inf(δχ̄))
set_option backward.isDefEq.respectTransparency false in
/-- **`finrec-5-5-2` — δ commutes with inflation for the Bockstein `deltaIso`.**
Specialising the clause-(2) naturality `CFT.Foundations.inf_comm_δ` to
`0 → ℤ → ℚ → ℚ/ℤ → 0` under `Γ ↠ Γ/Δ`: for `χ̄ ∈ H¹(Γ/Δ, ℚ/ℤ)`, writing `χ = inf χ̄`
(`qzModInf1`), the Bockstein `δ = deltaIso` intertwines with inflation,

    δ_Γ (inf χ̄) = inf (δ_{Γ/Δ} χ̄)   in Ĥ²(Γ, ℤ),

where the right ℤ-coefficient degree-`2` inflation is `tateInfZ2 H` (carrying
`β̄ = δχ̄ ∈ Ĥ²(Γ/Δ, ℤ)` to `Ĥ²(Γ, ℤ)`).  Faithful statement; no added hypotheses,
the `ShortExact` side conditions of `inf_comm_δ` come from `Foundations.qSES`. -/
-- Long proof (≈45 tactic lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: it assembles the coefficient iso `e` of short complexes
--   (two commuting squares), then three naturality facts (`inf_comm_δ`, `δ_naturality`,
--   `tateIso_hom_naturality`) into one diagram chase.
-- * General lemma to extract, or a construction to fix?  The isomorphism
--   `qSES (Γ/Δ) ≅ (qSES Γ).map (-)^Δ` could be a named definition, but it has no other
--   consumer here.
-- * Strategy suboptimal or circular?  No; it is the specialisation of `inf_comm_δ`.
theorem deltaIso_comm_infl (chiBar : groupCohomology (QZMod (G := G ⧸ H)) 1) :
    (deltaIso (G := G)).hom.hom ((qzModInf1 H).hom chiBar)
      = (tateInfZ2 H).hom ((deltaIso (G := G ⧸ H)).hom.hom chiBar) := by
  have hX := Foundations.qSES_shortExact G
  -- Coefficient iso between `qSES (G/H)` and the `H`-invariants sequence of `qSES G`.
  have comm₁₂ : (zrepQuotInvIso H).symm.hom ≫
        ((Foundations.qSES G).map (Rep.quotientToInvariantsFunctor (k := ℤ) H)).f
      = (Foundations.qSES (G ⧸ H)).f ≫ (qrepQuotInvIso H).symm.hom := by
    apply Rep.hom_ext; ext; rfl
  have comm₂₃ : (qrepQuotInvIso H).symm.hom ≫
        ((Foundations.qSES G).map (Rep.quotientToInvariantsFunctor (k := ℤ) H)).g
      = (Foundations.qSES (G ⧸ H)).g ≫ (qzModQuotInvIso H).symm.hom := by
    apply Rep.hom_ext; ext x; rfl
  set e : Foundations.qSES (G ⧸ H) ≅
      (Foundations.qSES G).map (Rep.quotientToInvariantsFunctor (k := ℤ) H) :=
    ShortComplex.isoMk (zrepQuotInvIso H).symm (qrepQuotInvIso H).symm
      (qzModQuotInvIso H).symm comm₁₂ comm₂₃ with he
  have hXH := ShortComplex.shortExact_of_iso e (Foundations.qSES_shortExact (G ⧸ H))
  have ht1 : e.hom.τ₁ = (zrepQuotInvIso H).inv := by rw [he]; rfl
  have ht3 : e.hom.τ₃ = (qzModQuotInvIso H).inv := by rw [he]; rfl
  -- (*) inflation commutes with `δ` at the raw group-cohomology level, coerced to the
  -- clean `groupCohomology QZMod`/`ℤ` presentation (defeq; the trailing `δ_G` is
  -- `(hTwoZIsoHOneQModZ G).inv`, defeq to `groupCohomology.δ hX 1 2`).
  have hcomm : groupCohomology.δ hXH 1 2 rfl ≫ Foundations.inf (Zrep : Rep ℤ G) H 2
      = Foundations.inf (QZMod (G := G)) H 1 ≫ (hTwoZIsoHOneQModZ G).inv := by
    rw [Foundations.hTwoZIsoHOneQModZ_inv]
    exact Foundations.inf_comm_δ hX H hXH 1 2 rfl
  -- (B) coefficient reconciliation via δ-naturality over the fixed group `G/H`,
  -- likewise coerced to the clean presentation.
  have hnat : (hTwoZIsoHOneQModZ (G ⧸ H)).inv ≫
        groupCohomology.map (MonoidHom.id (G ⧸ H)) (zrepQuotInvIso H).inv 2
      = groupCohomology.map (MonoidHom.id (G ⧸ H)) (qzModQuotInvIso H).inv 1 ≫
          groupCohomology.δ hXH 1 2 rfl := by
    have h := groupCohomology.δ_naturality (Foundations.qSES_shortExact (G ⧸ H)) hXH
      e.hom 1 2 rfl
    rw [ht1, ht3] at h
    rw [Foundations.hTwoZIsoHOneQModZ_inv]
    exact h
  -- Tate↔group comparison naturality along the ℤ-coefficient iso `(zrepQuotInvIso).inv`.
  have hnatT := tateIso_hom_naturality (G' := G ⧸ H) (zrepQuotInvIso H).inv
  -- (C) the prefix identity `δ_{G/H} ≫ mz ≫ infZ = m ≫ infQ ≫ δ_G`.
  have hC : (hTwoZIsoHOneQModZ (G ⧸ H)).inv ≫
        groupCohomology.map (MonoidHom.id (G ⧸ H)) (zrepQuotInvIso H).inv 2 ≫
          Foundations.inf (Zrep : Rep ℤ G) H 2
      = groupCohomology.map (MonoidHom.id (G ⧸ H)) (qzModQuotInvIso H).inv 1 ≫
          Foundations.inf (QZMod (G := G)) H 1 ≫ (hTwoZIsoHOneQModZ G).inv := by
    rw [reassoc_of% hnat, hcomm]
  -- Reduce the goal to a `ModuleCat`-morphism identity and apply it to `chiBar`.
  suffices h : qzModInf1 H ≫ (deltaIso (G := G)).hom
      = (deltaIso (G := G ⧸ H)).hom ≫ tateInfZ2 H by
    have := congrArg (fun m => ModuleCat.Hom.hom m chiBar) h
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
  rw [qzModInf1, deltaIso, deltaIso, tateInfZ2, tateInf2Gen]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  -- Rewrite `M ≫ Thom_Δ` via `hnatT`, cancel `Tinv_{G/H} ≫ Thom_{G/H}`, apply `hC`.
  rw [reassoc_of% hnatT, Iso.inv_hom_id_assoc, reassoc_of% hC]

/-! ## The pointwise inflation pairing identity (`prop:finrec-inflation`) -/

set_option backward.isDefEq.respectTransparency false in
/-- **Reconciliation of `invTop` with `inv` at `⊤`.**  The whole-group invariant
map `invTop C d hC hγ` (landing in `ZMod #G`) is, after the standard embedding
`zmodToQModZ` into `ℚ/ℤ`, the `⊤`-level invariant map `CFT.TateNakayama.inv C d
hC hγ ⊤` (landing in `ZMod #(⊤ : Subgroup G)`), transported along the canonical
comparison `tateCohomologyResTopIso`.  This is pure reuse-bookkeeping (`invTop` is
*defined* as this composite up to the `#⊤ = #G` cast), letting the pointwise
identity below feed `finrec_nakayama_map_spec` (`invTop`) into `infl_inv`
(`inv ⊤`). -/
-- blueprint.tex tn:cup-delta-gamma (invTop = inv_⊤ up to #⊤ = #G, compared in ℚ/ℤ)
lemma zmodToQModZ_invTop_eq {G' : Type} [Group G'] [Finite G'] [DecidableEq G']
    [Finite ↥(⊤ : Subgroup G')]
    (C : Rep ℤ G') (d : cocycles₂ C) (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C d))
    (hG' : Nat.card G' ≠ 0)
    (hT : Nat.card ↥(⊤ : Subgroup G') ≠ 0)
    (W : tateCohomology C 2) :
    zmodToQModZ hG' (invTop C d hC hγ W)
      = zmodToQModZ hT
          (CFT.TateNakayama.inv C d hC hγ (⊤ : Subgroup G')
            ((Foundations.tateCohomologyResTopIso C 2).inv.hom W)) := by
  classical
  -- `invTop` uses `Fintype.ofFinite ↥⊤` internally; the statement uses the
  -- ambient `[Finite ↥⊤]`.  Fintype on a fixed type is a subsingleton.
  have hcard : Nat.card ↥(⊤ : Subgroup G') = Nat.card G' :=
    Nat.card_congr (Subgroup.topEquiv (G := G')).toEquiv
  -- Helper: peel the `#⊤ = #G'` cast off `AddEquiv.refl`, using proof-irrelevance
  -- on the `≠ 0` argument of `zmodToQModZ`.
  have peel : ∀ {n m : ℕ} (h : n = m) (hn : n ≠ 0) (hm : m ≠ 0) (y : ZMod n),
      zmodToQModZ hm ((h ▸ AddEquiv.refl (ZMod n) : ZMod n ≃+ ZMod m) y)
        = zmodToQModZ hn y := by
    intro n m h hn hm y; subst h; rfl
  -- Unfold `invTop` to its defining composite.
  simp only [invTop, AddEquiv.trans_apply]
  -- Peel the cast.
  generalize_proofs hp
  rw [peel hcard hT hG']
  -- (FACT-1/P4) the internal `Fintype.ofFinite ↥⊤` reconciliation `rw` is dead:
  -- with uniform `Fintype.ofFinite` both witnesses coincide; `.symm...toAddEquiv`
  -- and `.inv.hom` agree definitionally.
  rfl

/-- **`prop:finrec-inflation` — the pointwise inflation pairing identity.**  For
`σ ∈ Γᵃᵇ` (write `σ̄ = pr σ`) and `χ̄ ∈ H¹(Γ/Δ, ℚ/ℤ)`,

    χ̄(σ̄) = inv_{Γ/Δ}( def(ρ_Γ σ) ∪ δχ̄ )   in ℚ/ℤ,

where `ρ_Γ = rhoNormQuot B`, `def = deflation B H`, the cup is the
quotient-group Tate cup `nakayamaCup (B^Δ)` (its degree-`0` slot transported via
`tateCohomologyIsoNormQuotient`), `δ = deltaIso`, and `inv_{Γ/Δ} = invTop (B^Δ)`.
Both character values land a priori in `ZMod #(Γ/Δ)` and are compared in the
common target `ℚ/ℤ` via `zmodToQModZ`.  The proof chains, citing STATEMENTS only:
the characterizing identity `finrec_nakayama_map_spec` (at `χ = inf χ̄` for `Γ`),
character-value inflation-invariance `charEval_inf` (finrec-5-5-1),
δ–inflation compatibility `deltaIso_comm_infl` (finrec-5-5-2), the deflation–cup
identity `infl_cup`, and the invariant-map identity `infl_inv`.  The
`IsClassModule`/`IsFundamentalClass`/`InflGammaRel` hypotheses are carried exactly
as in `infl_inv`; no added hypotheses. -/
-- blueprint.tex prop:finrec-inflation (χ̄(σ̄) = inv_{Γ/Δ}(def(ρ_Γ σ) ∪ δχ̄))
-- Long proof (≈45 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: it chains four cited statements
--   (`finrec_nakayama_map_spec`, `charEval_inf`, `deltaIso_comm_infl`, `infl_cup`,
--   `infl_inv`), each needing its arguments stated in full.
-- * General lemma to extract, or a construction to fix?  The pieces are already extracted;
--   what remains is the chain itself.
-- * Strategy suboptimal or circular?  No.
theorem infl_pairing_identity
    [Finite ↥(⊤ : Subgroup G)] [Finite ↥(⊤ : Subgroup (G ⧸ H))]
    (hC : IsClassModule B) (hγ : IsFundamentalClass B (tateClassOfCocycle B c))
    (hC' : IsClassModule (B.quotientToInvariants H))
    (hγ' : IsFundamentalClass (B.quotientToInvariants H)
      (tateClassOfCocycle (B.quotientToInvariants H) c'))
    (hgamma : InflGammaRel B H c c')
    (σ : Additive (Abelianization G))
    (chiBar : groupCohomology (QZMod (G := G ⧸ H)) 1) :
    zmodToQModZ
        (show Nat.card (G ⧸ H) ≠ 0 from
          Nat.card_ne_zero.mpr ⟨⟨1⟩, Finite.of_fintype _⟩)
        (charEval (G := G ⧸ H) chiBar ((pr H).hom σ))
      = zmodToQModZ
        (show Nat.card (G ⧸ H) ≠ 0 from
          Nat.card_ne_zero.mpr ⟨⟨1⟩, Finite.of_fintype _⟩)
        (invTop (B.quotientToInvariants H) c' hC' hγ'
          ((nakayamaCup (B.quotientToInvariants H)).hom
            ((tateCohomologyIsoNormQuotient (B.quotientToInvariants H)).inv.hom
                ((deflation B H).hom ((rhoNormQuot B c hC hγ).hom.hom σ)) ⊗ₜ[ℤ]
              (deltaIso (G := G ⧸ H)).hom.hom chiBar))) := by
  classical
  have hGne : Nat.card G ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨1⟩, Finite.of_fintype _⟩
  have hGHne : Nat.card (G ⧸ H) ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨1⟩, Finite.of_fintype _⟩
  have hTGne : Nat.card ↥(⊤ : Subgroup G) ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨⟨⟨1, Subgroup.mem_top 1⟩⟩, Finite.of_fintype _⟩
  have hTGHne : Nat.card ↥(⊤ : Subgroup (G ⧸ H)) ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨⟨⟨1, Subgroup.mem_top 1⟩⟩, Finite.of_fintype _⟩
  -- Abbreviations.
  set β : tateCohomology (Zrep (G := G ⧸ H)) 2 :=
    (deltaIso (G := G ⧸ H)).hom.hom chiBar with hβ
  set z' : ↑(cokernel (tateH0Norm B)) := (rhoNormQuot B c hC hγ).hom.hom σ with hz'
  set V : tateCohomology (B.quotientToInvariants H) 2 :=
    (nakayamaCup (B.quotientToInvariants H)).hom
      ((tateCohomologyIsoNormQuotient (B.quotientToInvariants H)).inv.hom
          ((deflation B H).hom z') ⊗ₜ[ℤ] β) with hV
  -- Step 2: character value is inflation-invariant, χ̄(σ̄) = (inf χ̄)(σ).
  rw [charEval_inf H chiBar σ]
  -- Step 1: the characterizing identity for `Γ` at `χ = inf χ̄`.
  rw [finrec_nakayama_map_spec B c hC hγ σ ((qzModInf1 H).hom chiBar)]
  -- Step 3: δ(inf χ̄) = inf(δχ̄) = tateInfZ2(β).
  rw [deltaIso_comm_infl H chiBar]
  -- Rewrite `ρ_Γ σ` back through the norm-quotient packaging: the `Ĥ⁰` slot of the
  -- cup is `(isoNormQ B).inv (ρ_Γ σ)` with `ρ_Γ = rhoNormQuot`.
  have hrho : (rho B c hC hγ).hom.hom σ
      = (tateCohomologyIsoNormQuotient B).inv.hom z' := by
    rw [hz', rhoNormQuot, Iso.trans_hom, ModuleCat.comp_apply,
      Iso.hom_inv_id_apply]
  rw [hrho]
  -- Step 4a: `infl_cup` (deflation–cup identity), with `z = ρ_Γ σ`.
  rw [infl_cup B H z' β]
  -- Now the whole-group `invTop` of `tateInf2 V`; reconcile `invTop` with `inv ⊤`.
  rw [zmodToQModZ_invTop_eq B c hC hγ hGne hTGne]
  -- Step 4b: `infl_inv` (invariant-map identity), with `z = V`.
  rw [infl_inv B H c c' hC hγ hC' hγ' hgamma V]
  -- Reconcile the quotient side back to `invTop (B^Δ)`.
  rw [← zmodToQModZ_invTop_eq (B.quotientToInvariants H) c' hC' hγ' hGHne hTGHne V]

/-- **`prop:finrec-inflation` (the commuting square).** With `ρ_Γ = rhoNormQuot B`
and `ρ_{Γ/Δ} = rhoNormQuot (B^Δ)` the Nakayama maps attached to the two
fundamental classes, the square

```
  Γᵃᵇ  --ρ_Γ-->  B^Γ/N_Γ B
   |                |
  pr               def
   v                v
 (Γ/Δ)ᵃᵇ --ρ_{Γ/Δ}--> B^Γ/N_{Γ/Δ} B^Δ
```

commutes: `def ∘ ρ_Γ = ρ_{Γ/Δ} ∘ pr` as maps `Γᵃᵇ → B^Γ/N_{Γ/Δ} B^Δ`.  The
fundamental-class relation `eq:finrec-infl-gamma` (`InflGammaRel`) is a faithful
hypothesis of the blueprint proposition: without it the two Nakayama maps are
only determined up to units coprime to `#Γ` and the square fails (cf. `infl_inv`,
which carries the same hypothesis).  Placed after `infl_pairing_identity` since
the proof consumes that pointwise identity. -/
-- blueprint.tex prop:finrec-inflation (the commuting square `def ∘ ρ_Γ = ρ_{Γ/Δ} ∘ pr`)
-- Long proof (≈45 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Yes: it reduces the square to the pointwise identity
--   `infl_pairing_identity` through the injectivity of `zmodToQModZ` and the
--   `tateCohomologyIsoNormQuotient` transport, stating each intermediate class.
-- * General lemma to extract, or a construction to fix?  None beyond the pointwise identity.
-- * Strategy suboptimal or circular?  No.
theorem finrec_inflation_square
    (hC : IsClassModule B) (hγ : IsFundamentalClass B (tateClassOfCocycle B c))
    (hC' : IsClassModule (B.quotientToInvariants H))
    (hγ' : IsFundamentalClass (B.quotientToInvariants H)
      (tateClassOfCocycle (B.quotientToInvariants H) c'))
    (hgamma : InflGammaRel B H c c') :
    (rhoNormQuot B c hC hγ).hom ≫ deflation B H
      = pr H ≫ (rhoNormQuot (B.quotientToInvariants H) c' hC' hγ').hom := by
  classical
  have : Fintype ↥(⊤ : Subgroup G) := Fintype.ofFinite _
  have : Fintype ↥(⊤ : Subgroup (G ⧸ H)) := Fintype.ofFinite _
  refine ModuleCat.hom_ext (LinearMap.ext fun σ => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Pointwise goal:
  --   def(ρ_Γ σ) = ρ_{Γ/Δ}(pr σ)   in `B^Γ/N_{Γ/Δ}B^Δ = cokernel (tateH0Norm B^Δ)`.
  set a : tateCohomology (B.quotientToInvariants H) 0 :=
    (tateCohomologyIsoNormQuotient (B.quotientToInvariants H)).inv.hom
      ((deflation B H).hom ((rhoNormQuot B c hC hγ).hom.hom σ)) with ha_def
  set b : tateCohomology (B.quotientToInvariants H) 0 :=
    (rho (B.quotientToInvariants H) c' hC' hγ').hom.hom ((pr H).hom σ) with hb_def
  -- **Non-degeneracy step.**  `a` and `b` pair identically against every character
  -- `χ̄` through the `Γ/Δ` Tate pairing, hence `a = b`.
  have hab : a = b := by
    refine nakayamaCup_invTop_injective (B.quotientToInvariants H) c' hC' hγ' a b
      (fun χ => ?_)
    -- Characterizing identity for `Γ/Δ` at `χ̄`: `χ̄(σ̄) = inv_{Γ/Δ}(ρ_{Γ/Δ}(σ̄) ∪ δχ̄)`.
    have hspec := finrec_nakayama_map_spec (B.quotientToInvariants H) c' hC' hγ'
      ((pr H).hom σ) χ
    rw [← hb_def] at hspec
    -- Pointwise pairing identity (finrec-5-5-3), read in `ℚ/ℤ`.
    have hpi := infl_pairing_identity B H c c' hC hγ hC' hγ' hgamma σ χ
    -- `zmodToQModZ` is an embedding `ZMod #(Γ/Δ) ↪ ℚ/ℤ`, hence injective.
    have hinj : Function.Injective
        (zmodToQModZ (n := Nat.card (G ⧸ H))
          (Nat.card_ne_zero.mpr ⟨⟨1⟩, Finite.of_fintype _⟩)) := by
      intro x y hxy
      apply (CFT.ClassFormations.cyclicTargetAddEquivZMod
        (Nat.card_ne_zero.mpr ⟨⟨1⟩, Finite.of_fintype _⟩)).symm.injective
      apply Subtype.val_injective
      simpa only [zmodToQModZ, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, AddSubgroup.coe_subtype] using hxy
    have hcharval := hinj hpi
    rw [← ha_def] at hcharval
    -- `χ̄(σ̄) = inv_{Γ/Δ}(a ∪ δχ̄)` (from `hcharval`) and
    -- `χ̄(σ̄) = inv_{Γ/Δ}(b ∪ δχ̄)` (from `hspec`) force the two pairings equal.
    rw [← hcharval]
    exact hspec
  -- Conclude the square from `a = b`, transporting through `tateCohomologyIsoNormQuotient`.
  have hLHS : (deflation B H).hom ((rhoNormQuot B c hC hγ).hom.hom σ)
      = (tateCohomologyIsoNormQuotient (B.quotientToInvariants H)).hom.hom a := by
    rw [ha_def, ModuleCat.hom_inv_apply]
  have hRHS : (rhoNormQuot (B.quotientToInvariants H) c' hC' hγ').hom.hom ((pr H).hom σ)
      = (tateCohomologyIsoNormQuotient (B.quotientToInvariants H)).hom.hom b := by
    rw [rhoNormQuot, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply, ← hb_def]
  rw [hLHS, hRHS, hab]

/-- **`prop:finrec-inflation` (reciprocity-homomorphism form).**
`rec_{Γ/Δ} = pr ∘ rec_Γ` as maps `B^Γ → (Γ/Δ)ᵃᵇ`, where the two reciprocity
homomorphisms have domains `B^Γ = (B^Δ)^{Γ/Δ}` identified by `invariantsQuotientId`
(so `rec_Γ`'s domain `H⁰(Γ,B)` is matched to `rec_{Γ/Δ}`'s domain `H⁰(Γ/Δ,B^Δ)`
via `invariantsQuotientId.hom`).  Derived from the commuting square
`finrec_inflation_square` by passing to the inverses of the Nakayama
isomorphisms; the fundamental-class relation `hgamma` (`eq:finrec-infl-gamma`) is
a faithful hypothesis of the blueprint proposition `prop:finrec-inflation`, since
the square itself fails without it. -/
-- blueprint.tex prop:finrec-inflation / rem:finrec-inflation-lean (`rec_{Γ/Δ} = pr ∘ rec_Γ`)
theorem finrec_rec_inflation
    (hC : IsClassModule B) (hγ : IsFundamentalClass B (tateClassOfCocycle B c))
    (hC' : IsClassModule (B.quotientToInvariants H))
    (hγ' : IsFundamentalClass (B.quotientToInvariants H)
      (tateClassOfCocycle (B.quotientToInvariants H) c'))
    (hgamma : InflGammaRel B H c c') :
    rec (B.quotientToInvariants H) c' hC' hγ'
      = (invariantsQuotientId B H).hom ≫ rec B c hC hγ ≫ pr H := by
  -- The commuting inflation square `ρ_Γ ≫ def = pr ≫ ρ_{Γ/Δ}` (finrec-5-5-4).
  have hsq := finrec_inflation_square B H c c' hC hγ hC' hγ' hgamma
  -- `def` on cosets: `π_Γ ≫ def = (invariantsQuotientId).inv ≫ π_{Γ/Δ}`
  -- (this is exactly `cokernel.π_desc` for `deflation = cokernel.desc …`).
  have hdefl : recProjection B ≫ deflation B H
      = (invariantsQuotientId B H).inv ≫ recProjection (B.quotientToInvariants H) := by
    simp only [recProjection, deflation, cokernel.π_desc]
  -- Pass the square to inverses: `ρ_Γ⁻¹ ≫ pr = def ≫ ρ_{Γ/Δ}⁻¹`.
  have hpr : (rhoNormQuot B c hC hγ).inv ≫ pr H
      = deflation B H ≫ (rhoNormQuot (B.quotientToInvariants H) c' hC' hγ').inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← hsq, Iso.inv_hom_id_assoc]
  -- `rec = π ≫ ρ⁻¹`; rewrite the right-hand side into `rec_{Γ/Δ}`.
  rw [rec, rec, reciprocityIso, reciprocityIso, Iso.symm_hom, Iso.symm_hom,
    Category.assoc (recProjection B), hpr, ← Category.assoc (recProjection B),
    hdefl, Category.assoc, Iso.hom_inv_id_assoc]

end CharInflation

end CFT.FiniteReciprocity
