/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
import CFT.Foundations.ChangeOfGroup
import CFT.Foundations.Corestriction
import Mathlib.GroupTheory.DoubleCoset

/-!
# Foundations: double-coset formula — coefficient/type infrastructure

This module assembles the *well-typed building blocks* needed to state the
double-coset formula `foundations:double-coset` (blueprint.tex:824):
\[
  \res^G_U\circ\cor^V_G
  =\sum_\sigma\ \cor^{U\cap\sigma V\sigma^{-1}}_U\circ\sigma_\ast\circ
  \res^V_{V\cap\sigma^{-1}U\sigma},
\]
summed over representatives `σ` of the finite double-coset decomposition
`G = ⊔_σ U σ V`.  The statement itself (`res^G_U ∘ cor^V_G = Σ_σ dcTerm`) is
`foundations-9-2-2`; here we only provide:

* `Fintype (DoubleCoset.Quotient ↑U ↑V)` (finite double-coset index) and a
  representative function `dcRep`;
* the intersection subgroups `Ksub = V ∩ σ⁻¹Uσ`, `Lsub = U ∩ σVσ⁻¹` with
  `Ksub ≤ V`, `Lsub ≤ U`;
* the conjugation bookkeeping identity `conjSubgroup Ksub σ = Lsub`;
* the composite term
  `dcTerm A U V σ n : Hⁿ(V,A) ⟶ Hⁿ(U,A)`, namely
  `cor^{Lσ}_U ∘ σ_* ∘ res^V_{Kσ}`.

## Reuse

`res`, `conj (σ_*)`, `conjSubgroup` are reused from
`CFT/Foundations/ChangeOfGroup.lean`; `cor` from
`CFT/Foundations/Corestriction.lean`; `DoubleCoset.Quotient` from
`Mathlib/GroupTheory/DoubleCoset.lean`.
-/

open CategoryTheory Rep

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G]

section

variable (U V : Subgroup G)

/-! ## Finiteness of the double-coset index -/

-- blueprint.tex foundations:double-coset (Prop.) — the double-coset set `U\G/V`
-- is finite because `V` is open (finite index).
/-- A left coset `aV` determines a double coset `UaV`, giving a surjection
`G ⧸ V → U\G/V`; hence the double-coset set is finite when `V` has finite
index. -/
lemma dcMk_out_mk (a : G) :
    DoubleCoset.mk U V (Quotient.out (QuotientGroup.mk (s := V) a)) = DoubleCoset.mk U V a := by
  have h : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk (s := V) a)) : G ⧸ V)
      = QuotientGroup.mk a := Quotient.out_eq _
  rw [QuotientGroup.eq] at h
  rw [DoubleCoset.eq]
  exact ⟨1, U.one_mem, _, h, by group⟩

instance instFiniteDoubleCoset [Finite (G ⧸ V)] :
    Finite (DoubleCoset.Quotient (U : Set G) V) :=
  Finite.of_surjective
    (fun x : G ⧸ V => DoubleCoset.mk U V (Quotient.out x))
    (fun d => ⟨QuotientGroup.mk (Quotient.out d), by
      change DoubleCoset.mk U V (Quotient.out (QuotientGroup.mk (s := V) (Quotient.out d))) = d
      rw [dcMk_out_mk U V (Quotient.out d)]
      exact DoubleCoset.out_eq' U V d⟩)

noncomputable instance instFintypeDoubleCoset [Fintype (G ⧸ V)] :
    Fintype (DoubleCoset.Quotient (U : Set G) V) :=
  Fintype.ofFinite _

/-- A choice of representative `σ ∈ G` for each double coset in `U\G/V`. -/
-- blueprint.tex foundations:double-coset — the representatives `σ`.
noncomputable def dcRep (q : DoubleCoset.Quotient (U : Set G) V) : G := Quotient.out q

/-! ## The intersection subgroups -/

-- blueprint.tex foundations:double-coset — `Kσ = V ∩ σ⁻¹Uσ`.
/-- `Kσ := V ⊓ conjSubgroup U σ⁻¹`, i.e. `V ∩ σ⁻¹Uσ`. -/
def Ksub (σ : G) : Subgroup G := V ⊓ conjSubgroup U σ⁻¹

-- blueprint.tex foundations:double-coset — `Lσ = U ∩ σVσ⁻¹`.
/-- `Lσ := U ⊓ conjSubgroup V σ`, i.e. `U ∩ σVσ⁻¹`. -/
def Lsub (σ : G) : Subgroup G := U ⊓ conjSubgroup V σ

lemma Ksub_le_V (σ : G) : Ksub U V σ ≤ V := inf_le_left

lemma Lsub_le_U (σ : G) : Lsub U V σ ≤ U := inf_le_left

/-- Conjugation bookkeeping: `σ (V ∩ σ⁻¹Uσ) σ⁻¹ = U ∩ σVσ⁻¹`. This is what lets
`σ_*` land in `Hⁿ(Lσ, A)`. -/
-- blueprint.tex foundations:double-coset — `conjSubgroup Kσ σ = Lσ`.
theorem conjSubgroup_Ksub (σ : G) : conjSubgroup (Ksub U V σ) σ = Lsub U V σ := by
  rw [Ksub, conjSubgroup, Subgroup.map_inf _ _ _ (MulAut.conj σ).injective]
  change conjSubgroup V σ ⊓ conjSubgroup (conjSubgroup U σ⁻¹) σ = Lsub U V σ
  rw [conjSubgroup_conjSubgroup, mul_inv_cancel, conjSubgroup_one, Lsub, inf_comm]

/-! ## Finite index of `Lσ` inside `U` -/

/-- `conjSubgroup V σ` has finite index when `V` does (conjugation preserves
index). -/
instance instFiniteIndexConjSubgroup [Finite (G ⧸ V)] (σ : G) :
    (conjSubgroup V σ).FiniteIndex := by
  have hV : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨?_⟩
  rw [conjSubgroup, Subgroup.index_map_equiv V (MulAut.conj σ)]
  exact hV.index_ne_zero

/-- `(Lσ).subgroupOf U = (conjSubgroup V σ).subgroupOf U`. -/
lemma Lsub_subgroupOf (σ : G) :
    (Lsub U V σ).subgroupOf U = (conjSubgroup V σ).subgroupOf U := by
  rw [Lsub, Subgroup.inf_subgroupOf_left]

instance instFiniteIndexLsubSubgroupOf [Finite (G ⧸ V)] (σ : G) :
    ((Lsub U V σ).subgroupOf U).FiniteIndex := by
  rw [Lsub_subgroupOf]
  infer_instance

noncomputable instance instFintypeQuotLsub [Fintype (G ⧸ V)] (σ : G) :
    Fintype (U ⧸ (Lsub U V σ).subgroupOf U) := by
  have : Finite (U ⧸ (Lsub U V σ).subgroupOf U) := Subgroup.finite_quotient_of_finiteIndex
  exact Fintype.ofFinite _

/-! ## The composite term `dcTerm` -/

variable (A : Rep k G)

/-- Internal restriction `res^V_{Kσ} : Hⁿ(V, A) → Hⁿ(Kσ, A)`, along the
inclusion `Kσ ↪ V`, in the `res_trans` style. -/
-- blueprint.tex foundations:double-coset — the `res^V_{V∩σ⁻¹U}` factor.
noncomputable def dcRes (σ : G) (n : ℕ) :
    groupCohomology (Rep.res V.subtype A) n ⟶ groupCohomology (Rep.res (Ksub U V σ).subtype A) n :=
  groupCohomology.map (Subgroup.inclusion (Ksub_le_V U V σ)) (𝟙 _) n

/-- Coefficient transport `Hⁿ(Lσ, A) → Hⁿ(Lσ.subgroupOf U, A|_U)` along the
isomorphism `Lσ.subgroupOf U ≃* Lσ`. This identifies the abstract group `↥Lσ`
with `Lσ` regarded as a subgroup of `U`, so that `cor` (which lives over the
ambient group `↥U`) can be applied. -/
-- blueprint.tex foundations:double-coset — `subgroupOf` identification for `cor`.
noncomputable def dcTransport (σ : G) (n : ℕ) :
    groupCohomology (Rep.res (Lsub U V σ).subtype A) n ⟶
      groupCohomology (Rep.res ((Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype A)) n :=
  groupCohomology.map
    (Subgroup.subgroupOfEquivOfLe (Lsub_le_U U V σ)).toMonoidHom
    (eqToHom (by
      rw [show Rep.res (Subgroup.subgroupOfEquivOfLe (Lsub_le_U U V σ)).toMonoidHom
            (Rep.res (Lsub U V σ).subtype A)
          = Rep.res ((Lsub U V σ).subtype.comp
              (Subgroup.subgroupOfEquivOfLe (Lsub_le_U U V σ)).toMonoidHom) A from rfl,
        show Rep.res ((Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype A)
          = Rep.res (U.subtype.comp ((Lsub U V σ).subgroupOf U).subtype) A from rfl]
      congr 1))
    n

/-- The composite double-coset term
`dcTerm A U V σ n = cor^{Lσ}_U ∘ σ_* ∘ res^V_{Kσ} : Hⁿ(V, A) → Hⁿ(U, A)`. -/
-- blueprint.tex foundations:double-coset (Prop.) — one summand of the RHS.
noncomputable def dcTerm [Fintype (G ⧸ V)] (σ : G) (n : ℕ) :
    groupCohomology (Rep.res V.subtype A) n ⟶ groupCohomology (Rep.res U.subtype A) n :=
  dcRes U V A σ n ≫
    conj A (Ksub U V σ) σ n ≫
    eqToHom (by rw [conjSubgroup_Ksub]) ≫
    dcTransport U V A σ n ≫
    cor (Rep.res U.subtype A) ((Lsub U V σ).subgroupOf U) n

/-! ## The double-coset formula -/

-- blueprint.tex foundations:double-coset (blueprint.tex:824, Prop.)
-- **Double-coset formula** `res^G_U ∘ cor^V_G = Σ_σ dcTerm A U V σ n`.
-- The statement and its proof (`res_cor_eq_sum_dcTerm`) live in
-- `CFT/Foundations/ChangeCompat.lean`: the all-degree proof is the
-- dimension-shift induction (`foundations-9-2-3-2`) that tiles the per-factor
-- δ-naturality squares (`dcRes_shiftUp_δ_naturality`,
-- `dcTransport_shiftUp_δ_naturality`, `conj_shiftUp_δ_naturality`, `cor_δ`,
-- `res_comm_δ`) over the degree-0 base case `res_cor_eq_sum_dcTerm_zero` below.
-- Those δ-naturality lemmas are `groupCohomology.map`/`δ` facts that depend on
-- the long-exact-sequence and dimension-shift machinery, which imports this
-- file; the theorem is therefore assembled downstream in `ChangeCompat.lean`
-- rather than here (a local proof would need a circular import).

/-! ### Degree-0 base case of the double-coset formula

The base case `n = 0` of `res_cor_eq_sum_dcTerm` is the module-level **norm
identity**
\[
  N_{G/V}\,a \;=\; \sum_\sigma N_{U/L_\sigma}(\sigma\,a),
  \qquad a\in A^V,
\]
transported through the identifications `H⁰ ≅ (-)ᴳ`.  It splits into two pieces:

* `corNormRaw_eq_sum_dcTerm_zero` — the purely module/combinatorial identity
  (`foundations-9-2-3-1-1`), whose heart is the double-coset representative
  bijection `V\G ≅ ⊔_σ (Lσ\U)`, `u ↦ V σ⁻¹ u`;
* `res_cor_eq_sum_dcTerm_zero` — the degree-0 cohomological transport reducing
  the `n = 0` case to the above identity (`foundations-9-2-3-1-2`), via
  `cor_zero`, `map_H0Iso_hom_f` (for `res`, `conj` and the inner `cor`) and the
  degree-0 descriptions of each factor of `dcTerm`.
-/

-- blueprint.tex foundations:double-coset — module-level norm identity
--   `N_{G/V} a = Σ_σ N_{U/Lσ}(σ a)`, the combinatorial heart of the degree-0
--   base case.
/-- **Norm identity (module level).**  For an `V`-invariant `a`, the norm
`N_{G/V} a = Σ_{c∈V\G} c̄⁻¹·a` decomposes over the double cosets as
`Σ_σ N_{U/Lσ}(σ·a)`, where each inner norm sums over `Lσ\U` inside `U`.

The key combinatorial fact is the bijection `V\G ≅ ⊔_σ (Lσ\U)`, `u ↦ V σ⁻¹ u`,
repackaging the double-coset partition `G = ⊔_σ U σ V` (equivalently
`G = ⊔_σ V σ⁻¹ U`); `V`-invariance of `a` makes each summand independent of the
chosen coset representative. -/
theorem corNormRaw_eq_sum_dcTerm_zero [Fintype (G ⧸ V)]
    (a : (Rep.res V.subtype A).ρ.invariants) :
    corNormRaw A V (a : A)
      = ∑ q : DoubleCoset.Quotient (U : Set G) V,
          corNormRaw (Rep.res U.subtype A) ((Lsub U V (dcRep U V q)).subgroupOf U)
            (A.ρ (dcRep U V q) (a : A)) := by
  classical
  set aa : A := (a : A) with haa
  have hVinv : ∀ v : G, v ∈ V → A.ρ v aa = aa := fun v hv => a.2 ⟨v, hv⟩
  -- Membership characterisation of the conjugate subgroup `σ V σ⁻¹`.
  have hmem_conj : ∀ g σ : G, g ∈ conjSubgroup V σ ↔ σ⁻¹ * g * σ ∈ V := by
    intro g σ
    constructor
    · intro hg
      rw [conjSubgroup, Subgroup.mem_map] at hg
      obtain ⟨w, hw, rfl⟩ := hg
      have hval : (MulAut.conj σ : G →* G) w = σ * w * σ⁻¹ := MulAut.conj_apply σ w
      have hh : σ⁻¹ * ((MulAut.conj σ : G →* G) w) * σ = w := by rw [hval]; group
      rw [hh]; exact hw
    · intro h
      rw [conjSubgroup, Subgroup.mem_map]
      refine ⟨σ⁻¹ * g * σ, h, ?_⟩
      have hval : (MulAut.conj σ : G →* G) (σ⁻¹ * g * σ) = σ * (σ⁻¹ * g * σ) * σ⁻¹ :=
        MulAut.conj_apply σ _
      rw [hval]; group
  -- The function `g ↦ A.ρ g⁻¹ a` factors through the right cosets `V \ G`
  -- (because `a` is `V`-invariant).
  set F : G → A := fun g => A.ρ g⁻¹ aa with hFdef
  have hFrel : ∀ x y : G, (QuotientGroup.rightRel V) x y → F x = F y := by
    intro x y hxy
    rw [QuotientGroup.rightRel_apply] at hxy
    have hyx : y⁻¹ = x⁻¹ * (y * x⁻¹)⁻¹ := by group
    change A.ρ x⁻¹ aa = A.ρ y⁻¹ aa
    rw [hyx, map_mul, Module.End.mul_apply, hVinv _ (V.inv_mem hxy)]
  set Fbar : Quotient (QuotientGroup.rightRel V) → A := Quotient.lift F hFrel with hFbardef
  -- The reindexing map `⊔_σ (Lσ \ U) → V \ G`, `u ↦ V σ⁻¹ u`.
  set φ : (Σ q : DoubleCoset.Quotient (U : Set G) V,
      Quotient (QuotientGroup.rightRel ((Lsub U V (dcRep U V q)).subgroupOf U))) →
      Quotient (QuotientGroup.rightRel V) :=
    fun x => Quotient.mk _ ((dcRep U V x.1)⁻¹ *
      ((corRep ((Lsub U V (dcRep U V x.1)).subgroupOf U) x.2 : U) : G)) with hφdef
  -- The left-hand side as a sum of `Fbar`.
  have hLHS : corNormRaw A V aa = ∑ c, Fbar c := by
    simp only [corNormRaw, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    show A.ρ (corRep V c)⁻¹ aa = Fbar c
    conv_rhs => rw [← corRep_spec V c]
    rfl
  -- Each inner summand equals `Fbar (φ ⟨q, p⟩)`.
  have hInner : ∀ (q : DoubleCoset.Quotient (U : Set G) V)
      (p : Quotient (QuotientGroup.rightRel ((Lsub U V (dcRep U V q)).subgroupOf U))),
      (Rep.res U.subtype A).ρ (corRep ((Lsub U V (dcRep U V q)).subgroupOf U) p)⁻¹
          (A.ρ (dcRep U V q) aa)
        = Fbar (φ ⟨q, p⟩) := by
    intro q p
    set up : G := ((corRep ((Lsub U V (dcRep U V q)).subgroupOf U) p : U) : G) with hupdef
    have key : (Rep.res U.subtype A).ρ (corRep ((Lsub U V (dcRep U V q)).subgroupOf U) p)⁻¹
        = A.ρ up⁻¹ := by
      rw [Rep.res_obj_ρ, MonoidHom.comp_apply, map_inv]
      rfl
    have hval : Fbar (φ ⟨q, p⟩) = A.ρ (up⁻¹ * dcRep U V q) aa := by
      change A.ρ ((dcRep U V q)⁻¹ * up)⁻¹ aa = A.ρ (up⁻¹ * dcRep U V q) aa
      rw [mul_inv_rev, inv_inv]
    rw [key, ← Module.End.mul_apply, ← map_mul, hval]
  -- The right-hand side as a double sum of `Fbar ∘ φ`.
  have hR : (∑ q : DoubleCoset.Quotient (U : Set G) V,
        corNormRaw (Rep.res U.subtype A) ((Lsub U V (dcRep U V q)).subgroupOf U)
          (A.ρ (dcRep U V q) aa))
      = ∑ q, ∑ p, Fbar (φ ⟨q, p⟩) := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [corNormRaw, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    exact hInner q p
  -- Repackage the double sum as a sum over the sigma type.
  have hsig : (∑ x : (Σ q : DoubleCoset.Quotient (U : Set G) V,
        Quotient (QuotientGroup.rightRel ((Lsub U V (dcRep U V q)).subgroupOf U))),
        Fbar (φ x))
      = ∑ q, ∑ p, Fbar (φ ⟨q, p⟩) := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  -- The reindexing map is a bijection.
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨q1, p1⟩ ⟨q2, p2⟩ hxy
      have hxy2 : Quotient.mk (QuotientGroup.rightRel V)
          ((dcRep U V q1)⁻¹ *
            ((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p1 : U) : G))
          = Quotient.mk _
            ((dcRep U V q2)⁻¹ *
              ((corRep ((Lsub U V (dcRep U V q2)).subgroupOf U) p2 : U) : G)) := hxy
      have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy2)
      -- Double-coset equality forces `q1 = q2`.
      have hUmem : ((corRep ((Lsub U V (dcRep U V q2)).subgroupOf U) p2 : U) : G) *
          ((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p1 : U) : G)⁻¹ ∈ U :=
        U.mul_mem (SetLike.coe_mem _) (U.inv_mem (SetLike.coe_mem _))
      have hdc : DoubleCoset.mk U V (dcRep U V q1) = DoubleCoset.mk U V (dcRep U V q2) := by
        rw [DoubleCoset.eq]
        exact ⟨_, hUmem, _, V.inv_mem hrel, by group⟩
      have hq : q1 = q2 := by
        have e1 : DoubleCoset.mk U V (dcRep U V q1) = q1 := DoubleCoset.out_eq' U V q1
        have e2 : DoubleCoset.mk U V (dcRep U V q2) = q2 := DoubleCoset.out_eq' U V q2
        rw [← e1, ← e2, hdc]
      subst hq
      -- With `q1 = q2`, the correction lies in `Lσ`, forcing `p1 = p2`.
      have hconj : ((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p2 : U) : G) *
          ((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p1 : U) : G)⁻¹
          ∈ conjSubgroup V (dcRep U V q1) := by
        rw [hmem_conj]
        have hcalc : (dcRep U V q1)⁻¹ *
            (((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p2 : U) : G) *
              ((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p1 : U) : G)⁻¹) * (dcRep U V q1)
            = (dcRep U V q1)⁻¹ * ((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p2 : U) : G) *
              ((dcRep U V q1)⁻¹ *
                ((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p1 : U) : G))⁻¹ := by group
        rw [hcalc]; exact hrel
      have hLmem : ((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p2 : U) : G) *
          ((corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p1 : U) : G)⁻¹
          ∈ Lsub U V (dcRep U V q1) :=
        Subgroup.mem_inf.mpr
          ⟨U.mul_mem (SetLike.coe_mem _) (U.inv_mem (SetLike.coe_mem _)), hconj⟩
      have hmemH : (corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p2 *
          (corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p1)⁻¹)
          ∈ (Lsub U V (dcRep U V q1)).subgroupOf U := by
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
        exact hLmem
      have hp : p1 = p2 := by
        have hs' : Quotient.mk (QuotientGroup.rightRel ((Lsub U V (dcRep U V q1)).subgroupOf U))
            (corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p1)
            = Quotient.mk _ (corRep ((Lsub U V (dcRep U V q1)).subgroupOf U) p2) :=
          Quotient.sound (QuotientGroup.rightRel_apply.mpr hmemH)
        rwa [corRep_spec, corRep_spec] at hs'
      rw [hp]
    · intro c
      set g0 : G := corRep V c with hg0
      have hg0c : Quotient.mk (QuotientGroup.rightRel V) g0 = c := corRep_spec V c
      set q : DoubleCoset.Quotient (U : Set G) V := DoubleCoset.mk U V g0⁻¹ with hqdef
      have hdc : DoubleCoset.mk U V (dcRep U V q) = DoubleCoset.mk U V g0⁻¹ := by
        rw [show DoubleCoset.mk U V (dcRep U V q) = q from DoubleCoset.out_eq' U V q, hqdef]
      rw [DoubleCoset.eq] at hdc
      obtain ⟨h, hh, kk, hk, heq⟩ := hdc
      refine ⟨⟨q, Quotient.mk _ (⟨h⁻¹, U.inv_mem hh⟩ : U)⟩, ?_⟩
      change Quotient.mk (QuotientGroup.rightRel V)
          ((dcRep U V q)⁻¹ *
            ((corRep ((Lsub U V (dcRep U V q)).subgroupOf U)
              (Quotient.mk _ (⟨h⁻¹, U.inv_mem hh⟩ : U)) : U) : G)) = c
      set s : G := dcRep U V q with hsdef
      set p : Quotient (QuotientGroup.rightRel ((Lsub U V s).subgroupOf U)) :=
        Quotient.mk _ (⟨h⁻¹, U.inv_mem hh⟩ : U) with hpdef
      set up : G := ((corRep ((Lsub U V s).subgroupOf U) p : U) : G) with hupdef
      have hrel0 : h⁻¹ * up⁻¹ ∈ Lsub U V s := by
        have hex : Quotient.mk (QuotientGroup.rightRel ((Lsub U V s).subgroupOf U))
            (corRep ((Lsub U V s).subgroupOf U) p) = p := corRep_spec _ p
        have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact (hex.trans hpdef))
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hmem
        exact hmem
      have hconj : h⁻¹ * up⁻¹ ∈ conjSubgroup V s := (inf_le_right : Lsub U V s ≤ _) hrel0
      rw [hmem_conj] at hconj
      rw [← hg0c]
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      have hg0eq : g0 = kk⁻¹ * s⁻¹ * h⁻¹ := by
        rw [← inv_inv g0, heq]; group
      rw [hg0eq]
      have hEq : (kk⁻¹ * s⁻¹ * h⁻¹) * (s⁻¹ * up)⁻¹
          = kk⁻¹ * (s⁻¹ * (h⁻¹ * up⁻¹) * s) := by group
      rw [hEq]
      exact V.mul_mem (V.inv_mem hk) hconj
  -- Assemble.
  rw [hLHS, hR, ← hsig]
  exact (Fintype.sum_bijective φ hφ (fun x => Fbar (φ x)) Fbar (fun _ => rfl)).symm

-- blueprint.tex foundations:double-coset (blueprint.tex:824) — degree-0 transport
--   of a single double-coset summand `dcTerm … 0` through `H⁰ ≅ (-)ᴳ`.
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-0 transport of one double-coset summand.**  Read through the
identifications `H⁰ ≅ (-)ᴳ` and pushed into the ambient module `A`, the summand
`dcTerm U V A σ 0` is the endomorphism `a ↦ N_{U/Lσ}(σ · a)`.  Each of the four
`groupCohomology.map` factors (`dcRes`, `conj`, `dcTransport`) and the `eqToHom`
is read off via `map_H0Iso_hom_f`, while the inner `cor` uses `cor_zero`. -/
theorem dcTerm_zero_transport [Fintype (G ⧸ V)] (σ : G) :
    dcTerm U V A σ 0
        ≫ (groupCohomology.H0Iso (Rep.res U.subtype A)).hom
        ≫ (groupCohomology.shortComplexH0 (Rep.res U.subtype A)).f
      = (groupCohomology.H0Iso (Rep.res V.subtype A)).hom
          ≫ (groupCohomology.shortComplexH0 (Rep.res V.subtype A)).f
          ≫ ModuleCat.ofHom
              (LinearMap.comp
                (corNormRaw (Rep.res U.subtype A) ((Lsub U V σ).subgroupOf U)) (A.ρ σ)) := by
  -- `dcRes` (φ = 𝟙): identity on carriers.
  have h1 : dcRes U V A σ 0
        ≫ (groupCohomology.H0Iso (Rep.res (Ksub U V σ).subtype A)).hom
        ≫ (groupCohomology.shortComplexH0 (Rep.res (Ksub U V σ).subtype A)).f
      = (groupCohomology.H0Iso (Rep.res V.subtype A)).hom
          ≫ (groupCohomology.shortComplexH0 (Rep.res V.subtype A)).f :=
    groupCohomology.map_H0Iso_hom_f (A := Rep.res V.subtype A)
      (B := Rep.res (Ksub U V σ).subtype A)
      (f := Subgroup.inclusion (Ksub_le_V U V σ)) (φ := 𝟙 (Rep.res (Ksub U V σ).subtype A))
  -- `conj` (φ = conjCoeff): `a ↦ A.ρ σ a`.
  have h2 : conj A (Ksub U V σ) σ 0
        ≫ (groupCohomology.H0Iso (Rep.res (conjSubgroup (Ksub U V σ) σ).subtype A)).hom
        ≫ (groupCohomology.shortComplexH0 (Rep.res (conjSubgroup (Ksub U V σ) σ).subtype A)).f
      = (groupCohomology.H0Iso (Rep.res (Ksub U V σ).subtype A)).hom
          ≫ (groupCohomology.shortComplexH0 (Rep.res (Ksub U V σ).subtype A)).f
          ≫ ModuleCat.ofHom (A.ρ σ) :=
    groupCohomology.map_H0Iso_hom_f (A := Rep.res (Ksub U V σ).subtype A)
      (B := Rep.res (conjSubgroup (Ksub U V σ) σ).subtype A)
      (f := conjHom (Ksub U V σ) σ) (φ := conjCoeff A (Ksub U V σ) σ)
  -- The `eqToHom` between the equal restricted representations acts as the identity.
  have key3 : ∀ (K₁ K₂ : Subgroup G) (_ : K₁ = K₂)
      (p : groupCohomology (Rep.res K₁.subtype A) 0 = groupCohomology (Rep.res K₂.subtype A) 0),
      eqToHom p ≫ (groupCohomology.H0Iso (Rep.res K₂.subtype A)).hom
            ≫ (groupCohomology.shortComplexH0 (Rep.res K₂.subtype A)).f
        = (groupCohomology.H0Iso (Rep.res K₁.subtype A)).hom
            ≫ (groupCohomology.shortComplexH0 (Rep.res K₁.subtype A)).f := by
    rintro K₁ K₂ rfl p
    simp
  have h3 := key3 (conjSubgroup (Ksub U V σ) σ) (Lsub U V σ) (conjSubgroup_Ksub U V σ)
      (by rw [conjSubgroup_Ksub])
  -- `dcTransport` (φ = eqToHom): identity on carriers.
  have h4 : dcTransport U V A σ 0
        ≫ (groupCohomology.H0Iso
            (Rep.res ((Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype A))).hom
        ≫ (groupCohomology.shortComplexH0
            (Rep.res ((Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype A))).f
      = (groupCohomology.H0Iso (Rep.res (Lsub U V σ).subtype A)).hom
          ≫ (groupCohomology.shortComplexH0 (Rep.res (Lsub U V σ).subtype A)).f := by
    rw [dcTransport, groupCohomology.map_H0Iso_hom_f]
    congr 1
  -- The inner `cor`: `cor_zero` gives the norm `corNormRaw`.
  have h5 : cor (Rep.res U.subtype A) ((Lsub U V σ).subgroupOf U) 0
        ≫ (groupCohomology.H0Iso (Rep.res U.subtype A)).hom
        ≫ (groupCohomology.shortComplexH0 (Rep.res U.subtype A)).f
      = (groupCohomology.H0Iso
            (Rep.res ((Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype A))).hom
          ≫ (groupCohomology.shortComplexH0
              (Rep.res ((Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype A))).f
          ≫ ModuleCat.ofHom (corNormRaw (Rep.res U.subtype A)
              ((Lsub U V σ).subgroupOf U)) := by
    have hc := cor_zero (Rep.res U.subtype A) ((Lsub U V σ).subgroupOf U)
    have hstep : cor (Rep.res U.subtype A) ((Lsub U V σ).subgroupOf U) 0
          ≫ (groupCohomology.H0Iso (Rep.res U.subtype A)).hom
        = (groupCohomology.H0Iso
            (Rep.res ((Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype A))).hom
            ≫ ModuleCat.ofHom
                (corNorm (Rep.res U.subtype A) ((Lsub U V σ).subgroupOf U)) := by
      rw [← hc]; simp
    rw [← Category.assoc, hstep, Category.assoc]
    congr 1
  calc dcTerm U V A σ 0
        ≫ (groupCohomology.H0Iso (Rep.res U.subtype A)).hom
        ≫ (groupCohomology.shortComplexH0 (Rep.res U.subtype A)).f
      = dcRes U V A σ 0 ≫ conj A (Ksub U V σ) σ 0 ≫ eqToHom (by rw [conjSubgroup_Ksub])
          ≫ dcTransport U V A σ 0
          ≫ (cor (Rep.res U.subtype A) ((Lsub U V σ).subgroupOf U) 0
              ≫ (groupCohomology.H0Iso (Rep.res U.subtype A)).hom
              ≫ (groupCohomology.shortComplexH0 (Rep.res U.subtype A)).f) := by
        rw [dcTerm]; simp only [Category.assoc]
    _ = (groupCohomology.H0Iso (Rep.res V.subtype A)).hom
          ≫ (groupCohomology.shortComplexH0 (Rep.res V.subtype A)).f
          ≫ ModuleCat.ofHom
              (LinearMap.comp
                (corNormRaw (Rep.res U.subtype A) ((Lsub U V σ).subgroupOf U)) (A.ρ σ)) := by
        rw [h5, reassoc_of% h4, reassoc_of% h3, reassoc_of% h2, reassoc_of% h1,
          ← ModuleCat.ofHom_comp]

-- blueprint.tex foundations:double-coset (blueprint.tex:824) — degree-0 base case
set_option backward.isDefEq.respectTransparency false in
/-- **Double-coset formula, degree-0 base case.**  The specialisation of
`res_cor_eq_sum_dcTerm` to `n = 0`; equivalently the norm identity
`N_{G/V} a = Σ_σ N_{U/Lσ}(σ a)` of `corNormRaw_eq_sum_dcTerm_zero` transported
through `H⁰ ≅ (-)ᴳ`.  Consumed by the dimension-shift induction
`foundations-9-2-3-2`. -/
theorem res_cor_eq_sum_dcTerm_zero [Fintype (G ⧸ V)] :
    cor A V 0 ≫ res A U 0
      = ∑ q : DoubleCoset.Quotient (U : Set G) V,
          dcTerm U V A (dcRep U V q) 0 := by
  have hmono : Mono ((groupCohomology.H0Iso (Rep.res U.subtype A)).hom
      ≫ (groupCohomology.shortComplexH0 (Rep.res U.subtype A)).f) := by
    have : Mono (groupCohomology.shortComplexH0 (Rep.res U.subtype A)).f := inferInstance
    exact mono_comp _ _
  rw [← cancel_mono ((groupCohomology.H0Iso (Rep.res U.subtype A)).hom
      ≫ (groupCohomology.shortComplexH0 (Rep.res U.subtype A)).f)]
  -- `cor` in degree 0 solved for `cor ≫ H0Iso.hom`.
  have hcorV : cor A V 0 ≫ (groupCohomology.H0Iso A).hom
      = (groupCohomology.H0Iso (Rep.res V.subtype A)).hom
          ≫ ModuleCat.ofHom (corNorm A V) := by
    rw [← cor_zero A V]; simp
  -- Degree-0 restriction transported through `H0Iso` (via `map_H0Iso_hom_f`,
  -- since `res = map H.subtype 𝟙`), landing on the ambient inclusion `Aᴳ ↪ A`.
  have hres : res A U 0 ≫ (groupCohomology.H0Iso (Rep.res U.subtype A)).hom
        ≫ (groupCohomology.shortComplexH0 (Rep.res U.subtype A)).f
      = (groupCohomology.H0Iso A).hom ≫ (groupCohomology.shortComplexH0 A).f := by
    exact groupCohomology.map_H0Iso_hom_f (A := A) (B := Rep.res U.subtype A)
      (f := U.subtype) (φ := 𝟙 (Rep.res U.subtype A))
  -- The LHS `cor ≫ res`, transported, is the ambient norm `corNormRaw A V`.
  have hLHS : (cor A V 0 ≫ res A U 0)
        ≫ (groupCohomology.H0Iso (Rep.res U.subtype A)).hom
        ≫ (groupCohomology.shortComplexH0 (Rep.res U.subtype A)).f
      = (groupCohomology.H0Iso (Rep.res V.subtype A)).hom
          ≫ (groupCohomology.shortComplexH0 (Rep.res V.subtype A)).f
          ≫ ModuleCat.ofHom (corNormRaw A V) := by
    rw [Category.assoc, hres, ← Category.assoc (cor A V 0), hcorV]
    simp only [Category.assoc, groupCohomology.shortComplexH0_f]
    congr 1
  rw [hLHS, Preadditive.sum_comp,
    Finset.sum_congr rfl (fun q _ => dcTerm_zero_transport U V A (dcRep U V q))]
  -- Normalise the invariants inclusion so `H0Iso.hom` factors out of the sum.
  simp only [groupCohomology.shortComplexH0_f, ← Preadditive.comp_sum]
  -- Cancel the isomorphism and reduce to the module-level norm identity.
  congr 1
  apply ModuleCat.hom_ext
  ext a
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_sum,
    LinearMap.comp_apply, LinearMap.sum_apply]
  exact corNormRaw_eq_sum_dcTerm_zero U V A a

end

end CFT.Foundations
