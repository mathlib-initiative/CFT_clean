/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjection

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TateNegOnePresentation

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationTateNegOne


/-!
# `tateSurjDeflation` cochain form at Tate degree `q = -1`

blueprint.tex `profinite-cohom:deflation` (clause (iii): degree `-1`);
`eq:finrec-infl-cup` (A-side quotient deflation, general degree).

This module supplies the **Tate degree `q = -1` branch** of the general `q ≤ 0`
deflation cochain form (parent
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-1`), the deflation analog of
`tateSurjInflation_tateCocycleClass_gen`.

At `q = -1` the honest surjection deflation `tateSurjDeflation π hπ Y (-1)` does
**not** factor through `deflationChainsTerm` (the `≤ -2` inhomogeneous-chains
model).  Its chain model is the **coefficient norm** `N_{ker π}` on norm-kernels
modulo augmentation (`{}_{N_{Γ'}}(Res_π Y) / I_{Γ'}(Res_π Y)`), realized by
`ContinuousCohomology.deflationTateNegOne` and, in conjugated `mapQ` form
(`deflationTateNegOne_conj`), by `coeffNormNormKer`.

The main lemma `tateSurjDeflation_negOne_eq` reconciles the surjection-framework
deflation `tateSurjDeflation π hπ Y (-1)` (which is transported back to `Y` along
the compatible pair `(kerQuotEquiv π hπ, resFixedTrivIso …)`) with the
subgroup-quotient degree-`(-1)` deflation `deflationTateNegOne (Rep.res π Y) π.ker`
for the normal subgroup `ker π ⊴ Γ'`: it is exactly `deflationTateNegOne` followed
by the compatible-pair `.inv` relabel.  Its conjugated `coeffNormNormKer` form is
then immediate by composing with the already-established `deflationTateNegOne_conj`
(so the coefficient-norm cochain content is fully available downstream without
re-stating the `Submodule.mapQ`, which at `k = ℤ` would trigger the `Module ℤ`
diamond).  The element-level corollary `tateSurjDeflation_negOne_apply` records
the same fact for an individual degree-`(-1)` class.
-/

@[expose] public section

open CategoryTheory MonoidalCategory groupCohomology
open TateCohomology ContinuousCohomology

namespace ClassFieldTheory

/-- Module-local `Fintype` from `Finite` (replaces port-source's file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD rule 1). -/
noncomputable local instance instFintypeOfFiniteDCPNO (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-- The compatible pair `(kerQuotEquiv π hπ, resFixedTrivIso …)` relabeling
`Ĥ⁻¹(Γ' ⧸ ker π, (Rep.res π Y)^{ker π})` back to `Ĥ⁻¹(Γ, Y)` — the exact relabel
appearing in the definition of `tateSurjDeflation`. -/
noncomputable def negOneKerCompatIso (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) :
    tateCohomology Y (-1) ≅
      tateCohomology (Rep.quotientToInvariants (Rep.res π Y) π.ker) (-1) :=
  TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
    (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) Y) (-1)

-- A transparent wrapper (a relabel of `tateCohomologyIsoOfCompatiblePair` at degree `-1`):
-- tagged so consumers unfold it at `.implicit` (PORT_STANDARD rule 3).
attribute [implicit_reducible] negOneKerCompatIso

-- blueprint.tex profinite-cohom:deflation (clause (iii), degree -1); eq:finrec-infl-cup
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Degree-`(-1)` reconciliation of the honest surjection deflation.**
For a surjection `π : Γ' ↠ Γ` and a `Γ`-module `Y`, the honest quotient deflation
`tateSurjDeflation π hπ Y (-1)` at Tate degree `-1` equals the subgroup-quotient
coefficient-norm deflation `deflationTateNegOne (Rep.res π Y) π.ker` (for the
normal subgroup `ker π ⊴ Γ'`) followed by the compatible-pair `.inv` relabel back
to `Y` (`negOneKerCompatIso`).  This is the `q = -1` branch of the general `q ≤ 0`
deflation cochain form; the coefficient-norm (`coeffNormNormKer`) cochain content
of `deflationTateNegOne` is supplied by `deflationTateNegOne_conj`. -/
theorem tateSurjDeflation_negOne_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) :
    tateSurjDeflation π hπ Y (-1) (by norm_num)
      = deflationTateNegOne (Rep.res π Y) π.ker
        ≫ (negOneKerCompatIso π hπ Y).inv := by
  rw [tateSurjDeflation_eq_deflation_comp_deflCoeffIso_inv, deflation_apply_negOne, deflCoeffIso_eq,
    negOneKerCompatIso]

-- blueprint.tex profinite-cohom:deflation (clause (iii), degree -1); eq:finrec-infl-cup
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Degree-`(-1)` class-level cochain form of the honest surjection deflation.**
Element-level reading of `tateSurjDeflation_negOne_eq`: on any degree-`(-1)` class
`w ∈ Ĥ⁻¹(Γ', Rep.res π Y)`, the honest surjection deflation is the coefficient-norm
deflation `deflationTateNegOne (Rep.res π Y) π.ker` applied to `w`, relabeled back
to `Y` by the compatible-pair `.inv`. -/
theorem tateSurjDeflation_negOne_apply (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) (w : tateCohomology (Rep.res π Y) (-1)) :
    (tateSurjDeflation π hπ Y (-1) (by norm_num)).hom w
      = (negOneKerCompatIso π hπ Y).inv.hom
          ((deflationTateNegOne (Rep.res π Y) π.ker).hom w) := by
  have happ := congrArg
    (fun m : tateCohomology (Rep.res π Y) (-1) ⟶
        tateCohomology Y (-1) => m.hom w) (tateSurjDeflation_negOne_eq π hπ Y)
  simpa only [ModuleCat.comp_apply] using happ

-- blueprint.tex profinite-cohom:deflation (clause (iii), degree -1); eq:finrec-infl-cup
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Coefficient-norm cochain content of the degree-`(-1)` surjection deflation.**
Reading `tateSurjDeflation π hπ Y (-1)` on the source through the degree-`(-1)`
modified-homology presentation `modifiedHomologyZeroIsoTateNegOne (Rep.res π Y)`
and cancelling the compatible-pair relabel (`negOneKerCompatIso`) back into the
fixed-module presentation, the deflation is the plain conjugated
`deflationTateNegOne (Rep.res π Y) π.ker` — which by `deflationTateNegOne_conj` is
the `Submodule.mapQ` induced by the coefficient norm
`coeffNormNormKer (Rep.res π Y) π.ker` on the norm-kernel / augmentation
quotients.  (The `coeffNormNormKer` `mapQ` is left as the RHS of
`deflationTateNegOne_conj` rather than re-stated, because re-stating it at
`k = ℤ` would trigger the `Module ℤ` diamond.)  This exhibits the coefficient-norm
cochain content of the `q = -1` branch. -/
theorem tateSurjDeflation_negOne_conj (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) :
    (modifiedHomologyZeroIsoTateNegOne (Rep.res π Y)).hom
        ≫ tateSurjDeflation π hπ Y (-1) (by norm_num)
        ≫ (negOneKerCompatIso π hπ Y).hom
        ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants (Rep.res π Y) π.ker)).inv
      = (modifiedHomologyZeroIsoTateNegOne (Rep.res π Y)).hom
          ≫ deflationTateNegOne (Rep.res π Y) π.ker
          ≫ (modifiedHomologyZeroIsoTateNegOne
              (Rep.quotientToInvariants (Rep.res π Y) π.ker)).inv := by
  rw [tateSurjDeflation_negOne_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

section
open ContinuousCohomology

-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
/-- **Compatible-pair Tate iso at degree `-1` on an explicit norm-kernel class.**
For a group isomorphism `e : H₁ ≃* H₂`, `A : Rep ℤ H₁`, `B : Rep ℤ H₂` and a
compatible coefficient iso `φ : Rep.res e B ≅ A`, the degree-`(-1)` compatible-pair
Tate iso `tateCohomologyIsoOfCompatiblePair e φ (-1)` sends the explicit class
`tateNegOneClass B b hb` (`Ĥ⁻¹(H₂, B)` represented by a norm-kernel element
`b ∈ ₙB`) to the class `tateNegOneClass A (φ.hom.hom b) hb'` (`Ĥ⁻¹(H₁, A)`
represented by the transported vector `φ.hom.hom b ∈ A`).  This is the degree-`(-1)`
analogue of `tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass`; it is the
cochain form of the `.hom` conjugation `tateCohomologyIsoOfCompatiblePair_negOne_conj`
(the `Submodule.mapQ` of `compatibleNormKerMap e φ`), pushed through the explicit
modified-homology representative `modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass`.
Proved exactly as `deflationTateNegOne_tateNegOneClass`. -/
theorem tateCohomologyIsoOfCompatiblePair_negOne_tateNegOneClass
    {k H₁ H₂ : Type} [CommRing k] [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (b : B)
    (hb : (TateCohomology.normCoinvariantsToInvariants B).hom
            (((Rep.coinvariantsMk k H₂).app B).hom b) = 0)
    (hb' : (TateCohomology.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k H₁).app A).hom (φ.hom.hom b)) = 0) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ (-1)).hom.hom
        (groupCohomology.tateNegOneClass B b hb)
      = groupCohomology.tateNegOneClass A (φ.hom.hom b) hb' := by
  -- Presentation representatives on both slots and the conjugated `.hom` form.
  have hB := modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass B b hb
  have hA := modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass A (φ.hom.hom b) hb'
  have hconj := ContinuousCohomology.tateCohomologyIsoOfCompatiblePair_negOne_conj e φ
  -- The source class equals `M(B).hom` of its explicit representative `[⟨b, _⟩]`.
  have hclass : groupCohomology.tateNegOneClass B b hb
      = (modifiedHomologyZeroIsoTateNegOne B).hom.hom
          (Submodule.Quotient.mk
            (⟨b, mem_normKer_of_normCoinvariants_eq_zero B b hb⟩ :
              ContinuousCohomology.normKer B)) := by
    rw [← hB, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  -- Cancel the injective `M(A).inv`, fold the composite, and apply the conjugation.
  apply (ModuleCat.mono_iff_injective (modifiedHomologyZeroIsoTateNegOne A).inv).1 inferInstance
  rw [hA, hclass, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, hconj, ModuleCat.ofHom_apply,
    Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (compatibleNormKerMap_coe e φ _))

-- blueprint.tex profinite-cohom:deflation (clause (iii), degree -1) — deflation on explicit class
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Degree-`(-1)` honest surjection deflation on an explicit norm-kernel class.**
Combined class-level cochain form: for a surjection `π : Γ' ↠ Γ`, a `Γ`-module `A`
and a norm-kernel element `α ∈ ₙ(Rep.res π A)` representing `tateNegOneClass (res A) α`,
the honest quotient deflation `tateSurjDeflation π hπ A (-1)` sends this class to
`tateNegOneClass A (normEndo (Rep.res π A) π.ker α)` — the class of the coefficient
norm `N_{ker π} α ∈ A` (`normEndo`, whose codomain-restriction to `(res A)^{ker π}`
is `normToInvariants`).  This is the `q = -1` analogue of
`tateSurjDeflation_tateH0Class`: `tateSurjDeflation_negOne_apply` rewrites the
honest deflation to `deflationTateNegOne (res A) ker` followed by the compatible-pair
relabel; `deflationTateNegOne_tateNegOneClass` computes the coefficient-norm
deflation on the explicit class; and the compatible-pair `.inv` relabel is dispatched
by `tateCohomologyIsoOfCompatiblePair_negOne_tateNegOneClass` (via injectivity of the
iso `.hom`), whose coefficient transport `resFixedTrivIso` is the identity on
underlying `A`-vectors.  The two norm-kernel side conditions `ha'` (layer) and `ha₀`
(descended, in `A`) are taken as hypotheses (they are `Prop`s; the class is
independent of the proof). -/
theorem tateSurjDeflation_negOne_tateNegOneClass (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (A : Rep ℤ Γ) (α : (Rep.res π A))
    (hα : (TateCohomology.normCoinvariantsToInvariants (Rep.res π A)).hom
            (((Rep.coinvariantsMk ℤ Γ').app (Rep.res π A)).hom α) = 0)
    (ha' : (TateCohomology.normCoinvariantsToInvariants
              (Rep.quotientToInvariants (Rep.res π A) π.ker)).hom
            (((Rep.coinvariantsMk ℤ (Γ' ⧸ π.ker)).app
                (Rep.quotientToInvariants (Rep.res π A) π.ker)).hom
              (normToInvariants (Rep.res π A) π.ker α)) = 0)
    (ha₀ : (TateCohomology.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk ℤ Γ).app A).hom
              (normEndo (Rep.res π A) π.ker α)) = 0) :
    (tateSurjDeflation π hπ A (-1) (by norm_num)).hom
        (groupCohomology.tateNegOneClass (Rep.res π A) α hα)
      = groupCohomology.tateNegOneClass A (normEndo (Rep.res π A) π.ker α) ha₀ := by
  rw [tateSurjDeflation_negOne_apply,
    ContinuousCohomology.deflationTateNegOne_tateNegOneClass (Rep.res π A) π.ker α hα ha']
  -- Cancel the injective compatible-pair iso `.hom` and apply the negOne cochain form.
  apply (ModuleCat.mono_iff_injective (negOneKerCompatIso π hπ A).hom).1 inferInstance
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  -- The coefficient relabel `resFixedTrivIso` is the identity on vectors (its API lemma).
  have hval : (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A).hom.hom
      (normEndo (Rep.res π A) π.ker α) = normToInvariants (Rep.res π A) π.ker α :=
    Subtype.ext (by rw [resFixedTrivIso_hom_hom_apply, normToInvariants_coe])
  rw [negOneKerCompatIso,
    tateCohomologyIsoOfCompatiblePair_negOne_tateNegOneClass (hb' := by rw [hval]; exact ha')]
  simp only [hval]

end

section
-- `port-source` pinned `attribute [local instance 100000] Rep.hV2` here; deleted in the port: dead
-- since `Rep.hV2` carries priority 1100 in Mathlib (`TechDebt.md` §C17).

open groupCohomology in
-- blueprint.tex profinite-cohom:deflation (clause iii, deg -1) — descended coeff-norm lies in ₙA
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Descended coefficient norm lies in the norm kernel.**  For a surjection
`π : Γ' ↠ Γ` and a norm-kernel element `α ∈ ₙ(res A)` (`hα`), the coefficient norm
`N_{ker π} α = normEndo (res A) (ker π) α ∈ A` lies in `ₙA = ker N_Γ`, packaged as
`N_Γ [N_{ker} α] = 0` in `Aᴳ`.  This is the descended-representative norm-kernel
side condition of `tateSurjDeflation_negOne_tateNegOneClass` (the honest deflation of
`tateNegOneClass (res A) α` is `tateNegOneClass A (N_{ker} α)`, a genuine `Ĥ⁻¹(Γ, A)`
class, so its representative is automatically in `ₙA`).  Its content is the
fibrewise norm identity `N_Γ ∘ N_{ker π} = N_{Γ'}` (deflation clause (iii)), so
`N_Γ(N_{ker} α) = N_{Γ'} α = 0`.  Proof deferred to child
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2-2-1-2`. -/
theorem normEndo_ker_normCoinvariants_eq_zero (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (A : Rep ℤ Γ) (α : (Rep.res π A))
    (hα : (TateCohomology.normCoinvariantsToInvariants (Rep.res π A)).hom
            (((Rep.coinvariantsMk ℤ Γ').app (Rep.res π A)).hom α) = 0) :
    (TateCohomology.normCoinvariantsToInvariants A).hom
        (((Rep.coinvariantsMk ℤ Γ).app A).hom (normEndo (Rep.res π A) π.ker α)) = 0 := by
  classical
  -- Reduce the packaged `N_Γ [N_{ker} α] = 0` to the sum form
  -- `∑_{σ∈Γ} A.ρ σ (N_{ker} α) = 0` (`normCoinvariants_eq_zero_of_sum_rho`).
  apply groupCohomology.normCoinvariants_eq_zero_of_sum_rho A
  -- `hα` says the layer norm sum over `Γ'` vanishes: `N_{Γ'} α = 0` in `A`.
  have hzero := groupCohomology.sum_rho_eq_zero_of_normCoinvariants_eq_zero (Rep.res π A) α hα
  rw [← hzero]
  -- Expand `N_{ker} α = ∑_{u∈ker π} (res A).ρ u α`, distribute `A.ρ σ`, and unfold
  -- `(res A).ρ · = A.ρ (π ·)` on both sides.
  simp only [normEndo_apply, map_sum, MonoidHom.comp_apply]
  -- Fibrewise reindexing: `∑_{τ'∈Γ'} A.ρ (π τ') α = ∑_{t∈Γ} ∑_{τ' fiber t} A.ρ (π τ') α`.
  rw [← Fintype.sum_fiberwise π (fun τ' => A.ρ (π τ') α)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  -- Pick a section `g₀` of the surjection over `σ`; the fibre over `σ = π g₀` is the
  -- coset `g₀ · ker π`, giving the bijection `u ↦ g₀ · u` from `ker π`.
  obtain ⟨g₀, rfl⟩ := hπ σ
  -- Reindex the fibre `{a // π a = π g₀}` by the coset bijection `u ↦ g₀ · u`
  -- (`Finset.sum_nbij'`, operating on the goal's own finsets so no fibre `Fintype`
  -- instance is re-synthesised).
  refine Finset.sum_nbij'
    (fun u : π.ker => (⟨g₀ * (u : Γ'), by
        rw [map_mul, MonoidHom.mem_ker.1 u.2, mul_one]⟩ : {a : Γ' // π a = π g₀}))
    (fun τ' : {a : Γ' // π a = π g₀} => (⟨g₀⁻¹ * (τ' : Γ'), by
        rw [MonoidHom.mem_ker, map_mul, map_inv, τ'.2, inv_mul_cancel]⟩ : π.ker))
    (fun u _ => Finset.mem_univ _) (fun τ' _ => Finset.mem_univ _)
    (fun u _ => Subtype.ext (by group)) (fun τ' _ => Subtype.ext (by group))
    (fun u _ => ?_)
  -- Summand match: both reduce to `A.ρ (π g₀) α` (since `π u = 1`).
  change A.ρ (π g₀) (A.ρ (π (u : Γ')) α) = A.ρ (π (g₀ * (u : Γ'))) α
  rw [map_mul, map_mul, Module.End.mul_apply]

end

-- blueprint.tex profinite-cohom:deflation (clause iii) — fibrewise reindexing over a surjection
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Fibrewise reindexing of a group sum along a surjection.**  For a surjective
group hom `π : Γ' ↠ Γ` and any function `f : Γ → M` into an additive commutative
monoid, summing `f (π τ')` over `τ' ∈ Γ'` equals summing `f t` over `t ∈ Γ` with an
inner sum over `π.ker` (each fibre of `π` is a coset of `ker π`, hence has the same
cardinality as `ker π`).  This is the coefficient-agnostic combinatorial core of the
`N_Γ ∘ N_{ker π} = N_{Γ'}` fibre-sum identity (deflation clause (iii)). -/
theorem sum_comp_eq_sum_ker {M : Type*} [AddCommMonoid M] (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (f : Γ → M) :
    ∑ τ' : Γ', f (π τ') = ∑ t : Γ, ∑ _u : π.ker, f t := by
  classical
  rw [← Fintype.sum_fiberwise' π f]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ]
  congr 1
  obtain ⟨τ₀, rfl⟩ := hπ t
  exact Fintype.card_congr
    { toFun := fun x => ⟨τ₀⁻¹ * x.1, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, x.2, inv_mul_cancel]⟩
      invFun := fun u => ⟨τ₀ * u.1, by
        simp only [map_mul, MonoidHom.mem_ker.1 u.2, mul_one]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun u => by ext; simp }

section

attribute [local implicit_reducible] LinearMap.ofClass Representation.tprod in
open groupCohomology in
-- blueprint.tex eq:finrec-infl-cup — residual q = -1 deflation–cup cochain identity
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Residual `q = -1` deflation–cup cochain identity.**  The concrete cochain-level
residual left by `deflCupProj_negOne` after the representatives are extracted, the
inflation is pushed through the `B`-slot, the deflation is pushed through the
`A`-slot (`tateSurjDeflation_negOne_tateNegOneClass`), and both explicit cups
(`tateCup_explicit_pNegOne_q_ge_two`) and the outer inflation
(`tateSurjInflation_tateCocycleClass_gen`) are made explicit: the two resulting
`(m+1)`-cochains into `res C` agree.  On a tuple `σ : Fin (m+1) → Γ'` this is the
fibrewise reindexing `∑_{τ' ∈ Γ'} = ∑_{t ∈ Γ} ∑_{u ∈ ker π}` (`sum_comp_eq_sum_ker`)
combined with the coefficient-norm evaluation `N_{ker π} α = ∑_{u ∈ ker π} α` (each
`(res A).ρ u = A.ρ (π u) = A.ρ 1 = id`, deflation clause (iii)). -/
theorem deflCupProj_negOne_cochain (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A B C : Rep ℤ Γ) (φ : A ⊗ B ⟶ C) (m : ℕ)
    (α : (Rep.res π A)) (βc : (Fin (m + 2) → Γ) → B) :
    tateNegOneCupCochain (Rep.res π A) (Rep.res π B) (Rep.res π C)
        ((Rep.resFunctor π).map φ) (m + 1) α (pull π (𝟙 (Rep.res π B)) (m + 2) βc)
      = pull π (𝟙 (Rep.res π C)) (m + 1)
          (tateNegOneCupCochain A B C φ (m + 1) (normEndo (Rep.res π A) π.ker α) βc) := by
  funext σ
  -- Reduce both cochains to explicit group sums; the outer/inner `𝟙`-pullbacks are
  -- the identity, and the outer `pull` reindexes the `Γ`-tuple `σ ↦ π ∘ σ`.
  simp only [tateNegOneCupCochain_apply, groupCohomology.pull_id_apply]
  -- Pushing `π` through a prepended argument: `π ∘ (a, v) = (π a, π ∘ v)`.
  have hcons : ∀ (a : Γ') (v : Fin (m + 1) → Γ'),
      (fun i => π ((Fin.cons a v : Fin (m + 2) → Γ') i))
        = Fin.cons (π a) (fun i => π (v i)) := by
    intro a v; funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp
  calc
    -- LHS: each `τ' ∈ Γ'` term matches `f (π τ')` (restricted actions/pairing share
    -- underlying data with `A.ρ (π ·)`, `B.ρ (π ·)`, `φ`; the pulled inner tuple
    -- `π ∘ (τ'⁻¹, σ)` folds to `((π τ')⁻¹, π ∘ σ)`).
    _ = ∑ τ' : Γ', φ.hom (A.ρ (π τ') α ⊗ₜ[ℤ]
          B.ρ (π τ') (βc (Fin.cons (π τ')⁻¹ (fun i => π (σ i))))) := by
        refine Finset.sum_congr rfl (fun τ' _ => ?_)
        rw [hcons, map_inv]
        rfl
    -- Fibrewise reindexing `∑_{τ' ∈ Γ'} = ∑_{t ∈ Γ} ∑_{u ∈ ker π}`.
    _ = ∑ t : Γ, ∑ _u : π.ker, φ.hom (A.ρ t α ⊗ₜ[ℤ]
          B.ρ t (βc (Fin.cons t⁻¹ (fun i => π (σ i))))) :=
        sum_comp_eq_sum_ker π hπ (fun t => φ.hom (A.ρ t α ⊗ₜ[ℤ]
          B.ρ t (βc (Fin.cons t⁻¹ (fun i => π (σ i))))))
    -- RHS: `A.ρ t (N_{ker} α)` distributes over the kernel sum; each kernel term
    -- collapses to `f t` since `(res A).ρ u = A.ρ (π u) = A.ρ 1 = id` for `u ∈ ker π`.
    _ = _ := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [normEndo_apply, map_sum, TensorProduct.sum_tmul, map_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have hu : (Rep.res π A).ρ (u : Γ') α = α := by
          rw [Rep.coe_res_obj_ρ', MonoidHom.mem_ker.1 u.2, map_one, Module.End.one_apply]
        rw [hu]

end

-- blueprint.tex profinite-cohom:deflation (clause iii) — layer norm-kernel of `N_U`, general `k`
/-- The layer coefficient norm `N_U α = normToInvariants A U α` of a norm-kernel
element `α ∈ ₙA` lies in `ₙ(A^U) = ker N_{G/U}` (packaged as `N_{G/U}[N_U α] = 0`).
Stated at general `k` (so the statement is free of the `ℤ`-module diamond that
afflicts the `k = ℤ` specialisation) and proved from `normToInvariants_mem_normKer`
(`N_{G/U} ∘ N_U = N_G`, deflation clause (iii)) with the packaging companion
`normCoinvariants_eq_zero_of_sum_rho`. -/
theorem normToInvariants_normCoinvariants_eq_zero {k G : Type} [CommRing k] [Group G]
    [Finite G] (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U]
    (α : A) (hα : α ∈ normKer A) :
    (TateCohomology.normCoinvariantsToInvariants (Rep.quotientToInvariants A U)).hom
        (((Rep.coinvariantsMk k (G ⧸ U)).app (Rep.quotientToInvariants A U)).hom
          (normToInvariants A U α)) = 0 := by
  have hmem := normToInvariants_mem_normKer A U ⟨α, hα⟩
  have hsum := LinearMap.mem_ker.1 hmem
  rw [Representation.norm, LinearMap.sum_apply] at hsum
  exact groupCohomology.normCoinvariants_eq_zero_of_sum_rho _ _ hsum

section

open groupCohomology in
-- blueprint.tex eq:finrec-infl-cup — native `(-1, p)` deflation–cup projection (q = -1 residual)
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **`deflCupProj_negOne` — the deflation–cup projection identity at the native
`(-1, p)` orientation (the genuine `q = -1` per-branch content).**  For a
surjection `π : Γ' ↠ Γ`, modules `A B C` and a pairing `φ : A ⊗ B ⟶ C`, a class
`a ∈ Ĥ⁻¹(Γ', res A)` and `b ∈ Ĥ^p(Γ, B)` with `p ≥ 3`,

  `a ∪ inf b  =  inf (defl a ∪ b)`   in `Ĥ^{p-1}(Γ', res C)`,

with the degree-`(-1)` quotient deflation `tateSurjDeflation π hπ A (-1)` on the
first (`A`) slot, honest inflation `tateSurjInflation` on the degree-`p` `B`-slot
(second) and the outer inflation `tateSurjInflation π C` on the target.  This is the
`q = -1` analogue of `inflCupProj` (the `(0, 2)` native-orientation base of the
`q = 0` branch): it is the residual, native-orientation projection that the braided
leg lemma `deflCupAt_negOne` dispatches to after `tateCup_graded_comm` turns the
mixed `(p, -1)` deflation-slot orientation into the negative-first-slot `(-1, p)`
orientation.  Its cochain content is the coefficient-norm (`coeffNormNormKer`)
deflation cochain form `tateSurjDeflation_negOne_apply` on the `A`-slot together
with the explicit negative-first-slot cup formula
`groupCohomology.tateCup_explicit_pNegOne_q_ge_two` and the general-degree inflation cochain
form `tateSurjInflation_tateCocycleClass_gen`.  Machine-checked reduction: after
extracting representatives (`exists_tateNegOneClass`, `exists_tateCocycleClass`),
pushing the honest inflation through the `B`-slot and the honest deflation through
the `A`-slot (`tateSurjDeflation_negOne_tateNegOneClass`), applying both explicit
cups and the outer inflation, and cancelling the degree bridge, the identity
reduces to the coefficient side condition `normEndo_ker_normCoinvariants_eq_zero`
and the residual cochain identity `deflCupProj_negOne_cochain` (both deferred). -/
theorem deflCupProj_negOne (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A B C : Rep ℤ Γ) (φ : A ⊗ B ⟶ C) (p : ℤ) (hp : 3 ≤ p)
    (a : tateCohomology (Rep.res π A) (-1))
    (b : tateCohomology B p) :
    (groupCohomology.tateCup (Rep.res π A) (Rep.res π B) (Rep.res π C)
        ((Rep.resFunctor π).map φ) (-1) p).hom
        (a ⊗ₜ[ℤ] (tateSurjInflation π B p (by omega)).hom b)
      = (tateSurjInflation π C (-1 + p) (by omega)).hom
          ((groupCohomology.tateCup A B C φ (-1) p).hom
            ((tateSurjDeflation π hπ A (-1) (by norm_num)).hom a ⊗ₜ[ℤ] b)) := by
  -- Length (~55 lines): necessary — degree bookkeeping (`p = m + 2`), representative extraction,
  -- the two explicit-cup folds `hcupL`/`hcupR` (each a 10-line statement of the folded class), and
  -- the reduction to the cochain identity `deflCupProj_negOne_cochain`. General lemma extracted:
  -- the degree-cast commutation `tateSurjInflation_eqToHom_apply` (was a local `infEq`, duplicated
  -- in six proofs). Strategy: the blueprint's direct one, not circular (the cochain heart is a
  -- separate lemma).
  -- Write `p = m + 2` with `m ≥ 1` (from `p ≥ 3`).
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = ((m + 2 : ℕ) : ℤ) :=
    ⟨(p - 2).toNat, by
      have h2 : (0 : ℤ) ≤ p - 2 := by omega
      have hc := Int.toNat_of_nonneg h2
      push_cast [hc]; omega⟩
  -- Extract explicit representatives of `a` and `b`.
  obtain ⟨α, hα, rfl⟩ := ContinuousCohomology.exists_tateNegOneClass (Rep.res π A) a
  obtain ⟨βc, hβc, rfl⟩ := ContinuousCohomology.exists_tateCocycleClass B (m + 2) b
  -- Coefficient-norm side conditions for the descended representative.
  have ha₀ := normEndo_ker_normCoinvariants_eq_zero π hπ A α hα
  have ha' := normToInvariants_normCoinvariants_eq_zero (Rep.res π A) π.ker α
    (ContinuousCohomology.mem_normKer_of_normCoinvariants_eq_zero (Rep.res π A) α hα)
  -- Degree bridge.
  have hbridge : ((m + 1 : ℕ) : ℤ) = (-1) + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
  -- Push honest inflation on the `B`-slot and honest deflation on the `A`-slot.
  rw [tateSurjInflation_tateCocycleClass_gen π B (m + 2) (by omega) βc hβc,
    tateSurjDeflation_negOne_tateNegOneClass π hπ A α hα ha' ha₀]
  -- Both explicit cups, folded to `eqToHom` of a `tateCocycleClass` (definitional fold).
  have hcupL : (groupCohomology.tateCup (Rep.res π A) (Rep.res π B) (Rep.res π C)
        ((Rep.resFunctor π).map φ) (-1) ((m + 2 : ℕ) : ℤ)).hom
        (groupCohomology.tateNegOneClass (Rep.res π A) α hα ⊗ₜ[ℤ]
          groupCohomology.tateCocycleClass (Rep.res π B) (m + 2)
            (groupCohomology.pull π (𝟙 (Rep.res π B)) (m + 2) βc)
            (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π B)) (m + 2) βc hβc))
      = (eqToHom (congrArg (tateCohomology (Rep.res π C)) hbridge)).hom
          (groupCohomology.tateCocycleClass (Rep.res π C) (m + 1)
            (tateNegOneCupCochain (Rep.res π A) (Rep.res π B) (Rep.res π C)
              ((Rep.resFunctor π).map φ) (m + 1) α
              (groupCohomology.pull π (𝟙 (Rep.res π B)) (m + 2) βc))
            (tateNegOneCupCochain_isCocycle (Rep.res π A) (Rep.res π B) (Rep.res π C)
              ((Rep.resFunctor π).map φ) α hα m
              (groupCohomology.pull π (𝟙 (Rep.res π B)) (m + 2) βc)
              (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π B)) (m + 2) βc hβc))) := by
    rw [groupCohomology.tateCup_explicit_pNegOne_q_ge_two (Rep.res π A) (Rep.res π B) (Rep.res π C)
      ((Rep.resFunctor π).map φ) α hα m (groupCohomology.pull π (𝟙 (Rep.res π B)) (m + 2) βc)
      (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π B)) (m + 2) βc hβc)]
    rfl
  have hcupR : (groupCohomology.tateCup A B C φ (-1) ((m + 2 : ℕ) : ℤ)).hom
        (groupCohomology.tateNegOneClass A (normEndo (Rep.res π A) π.ker α) ha₀ ⊗ₜ[ℤ]
          groupCohomology.tateCocycleClass B (m + 2) βc hβc)
      = (eqToHom (congrArg (tateCohomology C) hbridge)).hom
          (groupCohomology.tateCocycleClass C (m + 1)
            (tateNegOneCupCochain A B C φ (m + 1) (normEndo (Rep.res π A) π.ker α) βc)
            (tateNegOneCupCochain_isCocycle A B C φ (normEndo (Rep.res π A) π.ker α) ha₀ m βc
              hβc)) := by
    rw [groupCohomology.tateCup_explicit_pNegOne_q_ge_two A B C φ
      (normEndo (Rep.res π A) π.ker α) ha₀ m βc hβc]
    rfl
  rw [hcupL, hcupR, tateSurjInflation_eqToHom_apply π C hbridge (by omega) (by omega),
    tateSurjInflation_tateCocycleClass_gen π C (m + 1) (by omega) _ _]
  -- Both sides: `eqToHom` of a `tateCocycleClass (res C) (m+1)`; reduce to the cochain identity.
  congr 1
  rw [ClassFieldTheory.tateCocycleClass_congr (Rep.res π C) (m + 1) _ _
    (deflCupProj_negOne_cochain π hπ A B C φ m α βc)]

end

set_option backward.isDefEq.respectTransparency false in
open groupCohomology in
-- blueprint.tex eq:finrec-infl-cup — deflation–cup leg, q = -1 branch (braid to (-1, p))
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **`deflCupAt_negOne` — the `q = -1` branch of the deflation–cup leg.**  For a
surjection `π : Γ' ↠ Γ` and `p ≥ 3` (so `p + q = p - 1 ≥ 2`), the deflation–cup
projection identity `DeflCupAt π hπ p (-1)` holds uniformly over all `Γ`-modules
`X Y Z` and pairings `φ : X ⊗ Y ⟶ Z`: honest inflation `tateSurjInflation` on the
`X`/`Z` slots (degree `p` / `p - 1`), quotient deflation `tateSurjDeflation` on the
degree-`(-1)` `Y`-slot.

**Machine-checked reduction** (mirrors `deflCupAt_base`, the `(2, 0)` branch of the
`q = 0` leg).  Graded-commutativity of the Tate cup product
(`groupCohomology.tateCup_graded_comm`) moves the special factors to the front on both
cups; the shared sign `(-1)^{(p·(-1)).natAbs}` cancels on both sides (it is the
same `(p, -1)` on each cup), turning the mixed `(p, -1)` deflation-slot orientation
into the native negative-first-slot `(-1, p)` orientation (`p ≥ 3 ⇒` second slot
`≥ 2`); the restricted swapped pairing equals `res` of the swapped pairing because
`Rep.res` is braided monoidal (`hψ`, `Rep.hom_ext; rfl`); the residual
negative-first-slot projection identity is `deflCupProj_negOne` (child
`…-4-3-2-2-2-1`), and a degree-cast reconciliation (`infEq`) matches the outer
inflation. -/
theorem deflCupAt_negOne (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (p : ℤ) (hp : 3 ≤ p) :
    DeflCupAt π hπ p (-1) (by omega) (by norm_num) (by omega) := by
  intro X Y Z φ x y
  -- `Rep.res` is braided monoidal: the restricted swapped pairing is the
  -- restriction of the swapped pairing (both carry `TensorProduct.comm`).
  have hψ : (β_ (Rep.res π Y) (Rep.res π X)).hom ≫ (Rep.resFunctor π).map φ
      = (Rep.resFunctor π).map ((β_ Y X).hom ≫ φ) := by
    apply Rep.hom_ext; rfl
  -- Degree-cast compatibility of the outer inflation.
  have infEq : ∀ {m n : ℤ} (h : m = n) (hm : 2 ≤ m) (hn : 2 ≤ n)
      (t : tateCohomology Z m),
      (eqToHom (congrArg (tateCohomology (Rep.res π Z)) h)).hom
          ((tateSurjInflation π Z m hm).hom t)
        = (tateSurjInflation π Z n hn).hom
            ((eqToHom (congrArg (tateCohomology Z) h)).hom t) := by
    intro m n h hm hn t; subst h; rfl
  -- Move the special factors to the front by graded commutativity on both cups.
  rw [groupCohomology.tateCup_graded_comm (Rep.res π X) (Rep.res π Y) (Rep.res π Z)
        ((Rep.resFunctor π).map φ) p (-1),
      groupCohomology.tateCup_graded_comm X Y Z φ p (-1), hψ]
  -- Push the composite / braiding through; keep the (nonzero) sign symbolic.
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
  -- Apply the native negative-first-slot `(-1, p)` projection identity, then
  -- reconcile the outer inflation degree cast and the shared sign.
  rw [deflCupProj_negOne π hπ Y X Z ((β_ Y X).hom ≫ φ) p hp y x,
    infEq (show (-1 : ℤ) + p = p + (-1) by ring) (by omega) (by omega),
    LinearMap.map_smul]

end ClassFieldTheory
