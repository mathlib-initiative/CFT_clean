/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneCounit

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneShapiro


/-!
# The coset-sum and Shapiro degree-`(-1)` quotient maps are mutually inverse

This module proves — purely at the module (modified-homology) level — that the
two concrete degree-`(-1)` (`H₀`) quotient maps on the modified-homology
presentation `{}_{N}(-)/I(-)` of `ModifiedHomologyZero.lean` are **mutually
inverse** isomorphisms `Ĥ₀(G, Coind B) ≅ Ĥ₀(H, B)`:

* `cosetSumModHomZero B : Ĥ₀(G, Coind B) → Ĥ₀(H, B)` — the counit / coset-sum
  (trace) direction (`CFT/ProfiniteCohomology/TateNegOneCounit.lean`), and
* `shapiroModHomZero B : Ĥ₀(H, B) → Ĥ₀(G, Coind B)` — the `Submodule.mapQ`
  induced by the Shapiro concentration section `shapiroNegOneNormKer B`
  (`CFT/ProfiniteCohomology/TateNegOneShapiro.lean`).

## Route (cycle level, then descend to the quotient)

* **`cosetSum ∘ shapiro`** (`cosetSumCoeff_shapiroCoeff_sub_mem`): the
  concentrated function `shapiroCoeff B b` is supported on `H` with value
  `B.ρ ⟨x⟩ b` at `x ∈ H`, and `cosetSumCoeff` sums over the transversal
  representatives `q.out`.  Only the identity right-coset `q₀ = ⟦1⟧` contributes,
  giving `B.ρ ⟨q₀.out⟩ b`; on the quotient `B.ρ ⟨q₀.out⟩ b ≡ b mod I_H B` via
  `Coinvariants.sub_mem_ker`.  So the composite is the identity on `Ĥ₀(H, B)`.
* **`shapiro ∘ cosetSum`** (`shapiroCoeff_cosetSumCoeff_sub_mem`): the genuine
  Tate-Shapiro surjectivity direction.  Decompose `w` along the right-coset
  partition `G = ⊔_q H·(q.out)` as `w = ∑_q e_q`, where `e_q` is `w` supported on
  the coset `H·(q.out)`.  Right-translating `e_q` by `q.out` lands it on the
  identity coset and, by the coinduction left-equivariance
  `w(↑h·x) = B.ρ h (w x)`, identifies it with `shapiroCoeff (w q.out)`.  Since
  `(Coind B).ρ (q.out) e_q ≡ e_q mod I_G(Coind B)`, summing gives
  `w ≡ ∑_q shapiroCoeff (w q.out) = shapiroCoeff (cosetSumCoeff w) mod I_G`.

## Nodes

* `shapiroModHomZero B` — the `Submodule.mapQ` Shapiro-concentration quotient map.
* `cosetSumCoeff_shapiroCoeff_sub_mem` — `cosetSum ∘ shapiro ≡ id` (cycle level).
* `shapiroCoeff_cosetSumCoeff_sub_mem` — `shapiro ∘ cosetSum ≡ id` (cycle level).
* `cosetSumModHomZero_comp_shapiroModHomZero` — `cosetSum ∘ shapiro = id` on `Ĥ₀(H,B)`.
* `shapiroModHomZero_comp_cosetSumModHomZero` — `shapiro ∘ cosetSum = id` on `Ĥ₀(G,Coind B)`.
* `cosetSumModHomZeroEquiv B` — the packaged `LinearEquiv` `Ĥ₀(G,Coind B) ≃ₗ Ĥ₀(H,B)`.
  -- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — coset-sum ≅ Shapiro inverse
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology groupHomology
open TateCohomology

namespace ContinuousCohomology

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Fintype G]
variable {H : Subgroup G} [Fintype ↥H]

/-- **The Shapiro-concentration modified-homology quotient map**
`Ĥ₀(H, B) → Ĥ₀(G, Coind B)`, i.e. the `Submodule.mapQ` induced by
`shapiroNegOneNormKer B` with the augmentation side condition
`shapiroNegOneNormKer_augmentation_le`.  This is the section direction dual to
`cosetSumModHomZero B`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — Shapiro concentration quotient map
@[implicit_reducible]
noncomputable def shapiroModHomZero (B : Rep k ↥H) :
    (↥(normKer B) ⧸ (Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype) →ₗ[k]
      (↥(normKer (Rep.coind H.subtype B)) ⧸
        (Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
          (normKer (Rep.coind H.subtype B)).subtype) :=
  Submodule.mapQ
    ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
    ((Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
      (normKer (Rep.coind H.subtype B)).subtype)
    (shapiroNegOneNormKer B)
    (shapiroNegOneNormKer_augmentation_le B)

open scoped Classical in
omit [Fintype ↥H] in
/-- **`cosetSum ∘ shapiro ≡ id` at cycle level.**

For `b : B.V`, `cosetSumCoeff B (shapiroCoeff B b) - b ∈ I_H B`.  The coset-sum
of the concentrated function `shapiroCoeff B b` collapses to the single identity
right-coset `q₀ = ⟦1⟧`, giving `B.ρ ⟨q₀.out⟩ b`, and `B.ρ ⟨q₀.out⟩ b - b` is an
augmentation generator. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — coset-sum ∘ shapiro ≡ id
lemma cosetSumCoeff_shapiroCoeff_sub_mem (B : Rep k ↥H) (b : B.V) :
    cosetSumCoeff B (shapiroCoeff B b) - b ∈ Representation.Coinvariants.ker B.ρ := by
  let _ : Setoid G := QuotientGroup.rightRel H
  -- the identity right-coset and the membership of its chosen representative
  set q₀ : rightCosets H := Quotient.mk'' (1 : G) with hq₀def
  have hq₀ : q₀.out ∈ H := by
    have hrel : (QuotientGroup.rightRel H) q₀.out (1 : G) := by
      rw [hq₀def]; exact Quotient.mk_out (s := QuotientGroup.rightRel H) (1 : G)
    have := (QuotientGroup.rightRel_apply).1 hrel
    simpa using this
  -- only the identity coset contributes to the coset-sum
  have hsum : cosetSumCoeff B (shapiroCoeff B b)
      = B.ρ ⟨q₀.out, hq₀⟩ b := by
    rw [cosetSumCoeff_apply]
    rw [Finset.sum_eq_single q₀]
    · rw [shapiroCoeff_coe_apply, dite_eq_left hq₀]
    · intro q _ hq
      rw [shapiroCoeff_coe_apply]
      have hqout : q.out ∉ H := by
        intro hmem
        apply hq
        have hrel : (QuotientGroup.rightRel H) q.out (1 : G) := by
          rw [QuotientGroup.rightRel_apply]; simpa using hmem
        have : (Quotient.mk'' q.out : rightCosets H) = q₀ := by
          rw [hq₀def]; exact Quotient.sound' hrel
        rwa [Quotient.out_eq'] at this
      rw [dite_eq_right hqout]
    · intro h; exact absurd (Finset.mem_univ q₀) h
  rw [hsum]
  exact Representation.Coinvariants.sub_mem_ker (⟨q₀.out, hq₀⟩ : ↥H) b

-- Long proof (PORT_STANDARD rule 7, ~75 tactic lines).  Is the length necessary?  Yes: it proves
-- three independent facts about the coset decomposition of `w` — that each coset restriction is
-- coinduced (`hmem`), that the restrictions sum to `w` (`hsum_e`), and that their right-translates
-- sum to `shapiroCoeff (cosetSumCoeff w)` (`hsum_trans`) — after which the difference is a sum of
-- augmentation generators in one line.  Is there a general lemma to extract, or a construction to
-- fix?  The three facts are all stated in terms of the locally `set` family `e q` (the restriction
-- of `w` to the coset `q`), so extracting them means promoting `e` to a public definition used
-- nowhere else; the genuinely general steps are already library lemmas (`Finset.sum_ite_eq`,
-- `Representation.Coinvariants.sub_mem_ker`, `QuotientGroup.rightRel_apply`).  Is the strategy
-- suboptimal or circular?  Neither: decompose-translate-reassemble is the standard Shapiro
-- argument, and the opposite direction (`cosetSumCoeff_shapiroCoeff_sub_mem`) is proved
-- independently, so nothing here is proved from the theorem it serves.
open scoped Classical in
omit [Fintype ↥H] in
/-- **`shapiro ∘ cosetSum ≡ id` at cycle level.**

For `w : (Coind B).V`, `shapiroCoeff B (cosetSumCoeff B w) - w ∈ I_G (Coind B)`.
Decomposing `w = ∑_q e_q` along the right cosets and right-translating each
`e_q` onto the identity coset realises the difference as a sum of augmentation
generators `(Coind B).ρ (q.out) e_q - e_q`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — shapiro ∘ cosetSum ≡ id
lemma shapiroCoeff_cosetSumCoeff_sub_mem (B : Rep k ↥H)
    (w : (Rep.coind H.subtype B).V) :
    shapiroCoeff B (cosetSumCoeff B w) - (w : (Rep.coind H.subtype B).V)
      ∈ Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ := by
  let _ : Setoid G := QuotientGroup.rightRel H
  -- `w` supported on the coset of `q`
  have hmem : ∀ q : rightCosets H,
      (fun x => if Quotient.mk'' x = q then (w : G → B.V) x else 0)
        ∈ Representation.coindV H.subtype B.ρ := by
    intro q
    rw [Representation.mem_coindV]
    intro g x
    have hqe : (Quotient.mk'' (H.subtype g * x) : rightCosets H) = Quotient.mk'' x := by
      apply Quotient.sound'
      rw [QuotientGroup.rightRel_apply]
      have : x * (H.subtype g * x)⁻¹ = (H.subtype g)⁻¹ := by group
      rw [this]; exact H.inv_mem g.property
    by_cases hx : (Quotient.mk'' x : rightCosets H) = q
    · rw [hqe, ite_eq_left hx, ite_eq_left hx]
      exact w.property g x
    · rw [hqe, ite_eq_right hx, ite_eq_right hx, map_zero]
  set e : rightCosets H → Representation.coindV H.subtype B.ρ :=
    fun q => (⟨fun x => if Quotient.mk'' x = q then (w : G → B.V) x else 0, hmem q⟩ :
      Representation.coindV H.subtype B.ρ) with hedef
  -- `∑_q e_q = w`
  have hsum_e : ∑ q : rightCosets H, e q = w := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext x
    rw [Finset.sum_apply]
    have : ∀ q : rightCosets H, ((e q : (Rep.coind H.subtype B).V) : G → B.V) x
        = if Quotient.mk'' x = q then (w : G → B.V) x else 0 := fun q => rfl
    rw [Finset.sum_congr rfl (fun q _ => this q)]
    rw [Finset.sum_ite_eq Finset.univ (Quotient.mk'' x) (fun _ => (w : G → B.V) x)]
    rw [ite_eq_left (Finset.mem_univ _)]
  -- `∑_q (Coind B).ρ (q.out) e_q = shapiroCoeff (cosetSumCoeff w)`
  have hsum_trans : ∑ q : rightCosets H,
      (Rep.coind H.subtype B).ρ q.out (e q)
      = shapiroCoeff B (cosetSumCoeff B w) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext x
    rw [Finset.sum_apply]
    have hterm : ∀ q : rightCosets H,
        (((Rep.coind H.subtype B).ρ q.out (e q) : (Rep.coind H.subtype B).V) : G → B.V) x
          = if Quotient.mk'' (x * q.out) = q then (w : G → B.V) (x * q.out) else 0 := fun q => rfl
    rw [Finset.sum_congr rfl (fun q _ => hterm q)]
    rw [shapiroCoeff_coe_apply]
    by_cases hx : x ∈ H
    · rw [dite_eq_left hx, cosetSumCoeff_apply, map_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      have hcos : (Quotient.mk'' (x * q.out) : rightCosets H) = q := by
        have : (Quotient.mk'' (x * q.out) : rightCosets H) = Quotient.mk'' q.out := by
          apply Quotient.sound'
          rw [QuotientGroup.rightRel_apply]
          have : q.out * (x * q.out)⁻¹ = x⁻¹ := by group
          rw [this]; exact H.inv_mem hx
        rwa [Quotient.out_eq'] at this
      rw [ite_eq_left hcos]
      have hev : (w : G → B.V) (x * q.out) = B.ρ ⟨x, hx⟩ ((w : G → B.V) q.out) := by
        have := w.property ⟨x, hx⟩ q.out
        simpa using this
      rw [hev]
    · rw [dite_eq_right hx]
      refine Finset.sum_eq_zero (fun q _ => ?_)
      have hne : (Quotient.mk'' (x * q.out) : rightCosets H) ≠ q := by
        intro hcos
        apply hx
        have hcos' : (Quotient.mk'' (x * q.out) : rightCosets H) = Quotient.mk'' q.out := by
          rw [hcos, Quotient.out_eq']
        have hrel : (QuotientGroup.rightRel H) (x * q.out) q.out := Quotient.exact' hcos'
        rw [QuotientGroup.rightRel_apply] at hrel
        have : q.out * (x * q.out)⁻¹ = x⁻¹ := by group
        rw [this] at hrel
        simpa using H.inv_mem hrel
      rw [ite_eq_right hne]
  -- assemble the difference as a sum of augmentation generators
  have key : shapiroCoeff B (cosetSumCoeff B w) - (w : (Rep.coind H.subtype B).V)
      = ∑ q : rightCosets H, ((Rep.coind H.subtype B).ρ q.out (e q) - e q) := by
    rw [Finset.sum_sub_distrib, hsum_trans, hsum_e]
  rw [key]
  exact Submodule.sum_mem _ (fun q _ =>
    Representation.Coinvariants.sub_mem_ker q.out (e q))

/-- **`cosetSum ∘ shapiro = id` on `Ĥ₀(H, B)`.** -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
theorem cosetSumModHomZero_comp_shapiroModHomZero (B : Rep k ↥H) :
    (cosetSumModHomZero B).comp (shapiroModHomZero B) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  unfold shapiroModHomZero cosetSumModHomZero
  rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
    cosetSumNormKer_coe, shapiroNegOneNormKer_coe]
  exact cosetSumCoeff_shapiroCoeff_sub_mem B (x : B.V)

/-- **`shapiro ∘ cosetSum = id` on `Ĥ₀(G, Coind B)`.** -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
theorem shapiroModHomZero_comp_cosetSumModHomZero (B : Rep k ↥H) :
    (shapiroModHomZero B).comp (cosetSumModHomZero B) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  unfold shapiroModHomZero cosetSumModHomZero
  rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
    shapiroNegOneNormKer_coe, cosetSumNormKer_coe]
  exact shapiroCoeff_cosetSumCoeff_sub_mem B (x : (Rep.coind H.subtype B).V)

/-- **The coset-sum / Shapiro modified-homology isomorphism**
`Ĥ₀(G, Coind B) ≃ₗ Ĥ₀(H, B)`, packaging `cosetSumModHomZero B` and
`shapiroModHomZero B` as mutually inverse linear equivalences. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-(-1) Tate-Shapiro iso
noncomputable def cosetSumModHomZeroEquiv (B : Rep k ↥H) :
    (↥(normKer (Rep.coind H.subtype B)) ⧸
        (Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
          (normKer (Rep.coind H.subtype B)).subtype) ≃ₗ[k]
      (↥(normKer B) ⧸ (Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype) :=
  LinearEquiv.ofLinearMap (cosetSumModHomZero B) (shapiroModHomZero B)
    (cosetSumModHomZero_comp_shapiroModHomZero B)
    (shapiroModHomZero_comp_cosetSumModHomZero B)

@[simp]
lemma cosetSumModHomZeroEquiv_apply (B : Rep k ↥H)
    (x : ↥(normKer (Rep.coind H.subtype B)) ⧸
        (Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
          (normKer (Rep.coind H.subtype B)).subtype) :
    cosetSumModHomZeroEquiv B x = cosetSumModHomZero B x := rfl

@[simp]
lemma cosetSumModHomZeroEquiv_symm_apply (B : Rep k ↥H)
    (x : ↥(normKer B) ⧸ (Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype) :
    (cosetSumModHomZeroEquiv B).symm x = shapiroModHomZero B x := rfl

end ContinuousCohomology
