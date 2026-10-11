/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionBaseTransferSum

public import CFT.RepresentationTheory.Homological.TateCohomology.DoubleCoset


/-!
# Homology double-coset apparatus and the coefficient-preserving homology Mackey statement

DEFINITIONS + SCAFFOLD (task `…-honest-ses-2-1`) for the corrected,
**coefficient-preserving** homology Mackey/double-coset identity — the literal
homology dual of `TateCohomology.res_cor_eq_sum_dcTerm`
(`Foundations/ChangeCompat.lean:1236`).

For a finite group `G`, `A : Rep k G`, and subgroups `U H ≤ G` we build, on group
*homology*, the change-of-group maps and the double-coset term dual to
`TateCohomology.dcTerm`, then *state* the main identity with its proof deferred to
`…-honest-ses-2-5`.

## Change-of-group maps (homology)

* `corHomology A H n : Hₙ(H, A|_H) ⟶ Hₙ(G, A)` — the homology functorial/transfer
  map along the inclusion `H.subtype`, i.e. `groupHomology.map H.subtype (𝟙 _) n`.
  Homology dual of cohomology `cor`.
* `resHomology A U n : Hₙ(G, A) ⟶ Hₙ(U, A|_U)` — reuse
  `ContinuousCohomology.homologyRes A U n` (thin abbrev only).  Homology dual of
  cohomology `res`.

## The homology double-coset term (dual of `TateCohomology.dcTerm`)

`dcTermHomology U H A σ n : Hₙ(H, A|_H) ⟶ Hₙ(U, A|_U)`.  **Variance reversal** vs
cohomology: in homology the `res`/`cor` roles swap, but the composite still runs
`Hₙ(H) → Hₙ(U)`:

1. homology `res`-*transfer* `Hₙ(H) → Hₙ(Kσ)` (finite-index transfer along
   `Kσ ≤ H`, via `homologyRes` on ambient `↥H` + a `subgroupOf` coefficient
   relabel);
2. homology conjugation `σ_* : Hₙ(Kσ) → Hₙ(Lσ)` (homology dual of
   `TateCohomology.conj`, built from the *forward* conjugation group iso
   `H ≃* σHσ⁻¹` + the coefficient iso `a ↦ σ·a`, with `conjSubgroup_Ksub`);
3. homology *functorial* map `Hₙ(Lσ) → Hₙ(U)` (`groupHomology.map` along
   `Lσ ↪ U`; homology dual of cohomology `cor`).

All group-level pieces (`Ksub`, `Lsub`, `Ksub_le_V`, `Lsub_le_U`,
`conjSubgroup_Ksub`) are coefficient-free and REUSED from `TateCohomology`; the
module `A` never changes (coefficient-preserving).

## Reuse

* `homologyRes` from `CFT/ProfiniteCohomology/HomologyRestriction.lean`;
* `Ksub`, `Lsub`, `dcRep`, `conjSubgroup`, `conjSubgroup_Ksub`,
  `subtype_comp_subgroupOf_subtype` from `TateCohomology`;
* `groupHomology.map` (Mathlib functoriality) for every functorial step.

-- blueprint.tex profinite-cohom:functor-limit (b); foundations:double-coset (Prop.);
-- foundations:cor-res (Cor. 1.21)
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-! ## Homology conjugation coefficient datum

Homology dual of `TateCohomology.conjCoeff`.  The cohomology conjugation
`σ_* : Hⁿ(H,A) → Hⁿ(σHσ⁻¹,A)` is `groupCohomology.map` along the *reverse* group
hom `conjHom : σHσ⁻¹ →* H` (contravariance).  On homology the functorial map is
covariant, so we use the *forward* conjugation iso `H ≃* σHσ⁻¹`; the coefficient
morphism is again `a ↦ σ·a`. -/

/-- The forward conjugation group homomorphism `H →* σHσ⁻¹`, `τ ↦ στσ⁻¹`, i.e.
the underlying map of the conjugation iso `(MulAut.conj σ).subgroupMap H`.  This is
the direction used by the covariant homology functorial map (opposite to the
cohomology `conjHom`). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — homology (forward) direction.
noncomputable def conjHomForward (H : Subgroup G) (σ : G) :
    H →* conjSubgroup H σ :=
  ((MulAut.conj σ).subgroupMap H).toMonoidHom

@[simp]
theorem coe_conjHomForward_apply (H : Subgroup G) (σ : G) (τ : H) :
    ((conjHomForward H σ τ : conjSubgroup H σ) : G) = σ * (τ : G) * σ⁻¹ := by
  simp [conjHomForward, MulEquiv.coe_subgroupMap_apply, MulAut.conj_apply]

/-- The coefficient morphism `a ↦ σ·a`, packaged as a morphism of
`H`-representations `Rep.res H.subtype A ⟶ Rep.res (conjHomForward H σ) (A|_{σHσ⁻¹})`.

Equivariance is `ρ(σ)·ρ(τ) = ρ(στ) = ρ(στσ⁻¹)·ρ(σ)` for `τ ∈ H`.  Homology dual of
`TateCohomology.conjCoeff`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — homology direction.
noncomputable def conjCoeffHomology (A : Rep k G) (H : Subgroup G) (σ : G) :
    Rep.res H.subtype A ⟶
      Rep.res (conjHomForward H σ) (Rep.res (conjSubgroup H σ).subtype A) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (A.ρ σ) <| by
    intro τ v
    simp only [MonoidHom.comp_apply]
    rw [show (conjSubgroup H σ).subtype (conjHomForward H σ τ) = σ * (H.subtype τ) * σ⁻¹ from by
          simp,
      ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2
    simp only [Subgroup.coe_subtype]
    group

/-- The coefficient morphism `conjCoeffHomology A H σ` acts on underlying vectors as `A.ρ σ`.
The intended unfolding point of `conjCoeffHomology`. -/
@[simp]
theorem conjCoeffHomology_hom_apply (A : Rep k G) (H : Subgroup G) (σ : G) (v : A.V) :
    (conjCoeffHomology A H σ).hom v = A.ρ σ v :=
  rfl

/-- Homology conjugation `σ_* : Hₙ(H, A|_H) → Hₙ(σHσ⁻¹, A|_{σHσ⁻¹})`, the covariant
change-of-group map induced by the forward pair
`(conjHomForward H σ, conjCoeffHomology A H σ)`.  Thin wrapper over
`groupHomology.map`.  Homology dual of `TateCohomology.conj`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — homology direction.
noncomputable abbrev conjHomology (A : Rep k G) (H : Subgroup G) (σ : G) (n : ℕ) :
    groupHomology (Rep.res H.subtype A) n ⟶
      groupHomology (Rep.res (conjSubgroup H σ).subtype A) n :=
  groupHomology.map (conjHomForward H σ) (conjCoeffHomology A H σ) n

section Finite

-- Route P (p15-finite-refactor-6-4): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied locally via Fintype.ofFinite (Route-P idiom); the
-- proof-internal haveI Fintype.ofFinite instances remain compatible.
-- Named replacement for `attribute [local instance] Fintype.ofFinite` (port standard rule 1).
noncomputable local instance instFintypeOfFiniteLocal_RepresentationTheory_Homological_ContCohomology_HomologyDoubleCoset (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α
variable [Finite G]

/-! ## Homology change-of-group maps -/

/-- **Homology transfer / functorial map** `corHomology A H n : Hₙ(H, A|_H) ⟶ Hₙ(G, A)`
along the inclusion `H.subtype`.  Homology dual of cohomology `cor`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — homology dual of `cor`.
noncomputable abbrev corHomology (A : Rep.{u} k G) (H : Subgroup G) (n : ℕ) :
    groupHomology (Rep.res H.subtype A) n ⟶ groupHomology A n :=
  groupHomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n

/-- **Homology restriction** `resHomology A U n : Hₙ(G, A) ⟶ Hₙ(U, A|_U)` — a thin
abbrev for `ContinuousCohomology.homologyRes`.  Homology dual of cohomology
`res`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — homology dual of `res`.
noncomputable abbrev resHomology (A : Rep.{u} k G) (U : Subgroup G) (n : ℕ) :
    groupHomology A n ⟶ groupHomology (Rep.res U.subtype A) n :=
  homologyRes A U n

/-! ## The homology double-coset term -/

/-- **Homology double-coset term**
`dcTermHomology U H A σ n : Hₙ(H, A|_H) ⟶ Hₙ(U, A|_U)`, the homology dual of
`TateCohomology.dcTerm`.  It is the composite

`(res-transfer Hₙ(H)→Hₙ(Kσ)) ≫ (σ_* : Hₙ(Kσ)→Hₙ(Lσ)) ≫ (functorial Hₙ(Lσ)→Hₙ(U))`,

with every coefficient identification an explicit `eqToHom`/relabel and the module
`A` unchanged. -/
-- blueprint.tex foundations:double-coset (Prop.) — homology dual of `dcTerm`.
noncomputable def dcTermHomology (U H : Subgroup G) (A : Rep.{u} k G) (σ : G) (n : ℕ) :
    groupHomology (Rep.res H.subtype A) n ⟶ groupHomology (Rep.res U.subtype A) n := by
  haveI : Fintype ↥H := Fintype.ofFinite _
  exact
    -- (1) homology res-transfer `Hₙ(H) → Hₙ(Kσ)` (finite-index; `subgroupOf` relabel)
    (homologyRes (Rep.res H.subtype A) ((Ksub U H σ).subgroupOf H) n ≫
        groupHomology.map (Subgroup.subgroupOfEquivOfLe (Ksub_le_V U H σ)).toMonoidHom
          (eqToHom (by
            rw [show Rep.res ((Ksub U H σ).subgroupOf H).subtype (Rep.res H.subtype A)
                  = Rep.res (H.subtype.comp ((Ksub U H σ).subgroupOf H).subtype) A from rfl,
              show Rep.res (Subgroup.subgroupOfEquivOfLe (Ksub_le_V U H σ)).toMonoidHom
                    (Rep.res (Ksub U H σ).subtype A)
                  = Rep.res ((Ksub U H σ).subtype.comp
                      (Subgroup.subgroupOfEquivOfLe (Ksub_le_V U H σ)).toMonoidHom) A from rfl,
              subtype_comp_subgroupOf_subtype (Ksub_le_V U H σ)]))
          n) ≫
    -- (2) homology conjugation `σ_* : Hₙ(Kσ) → Hₙ(Lσ)` (via `conjSubgroup_Ksub`)
    (conjHomology A (Ksub U H σ) σ n ≫ eqToHom (by rw [conjSubgroup_Ksub])) ≫
    -- (3) homology functorial map `Hₙ(Lσ) → Hₙ(U)` along `Lσ ↪ U`
    groupHomology.map (A := Rep.res (Lsub U H σ).subtype A)
        (Subgroup.inclusion (Lsub_le_U U H σ))
      (eqToHom (by
        rw [show Rep.res (Subgroup.inclusion (Lsub_le_U U H σ)) (Rep.res U.subtype A)
              = Rep.res (U.subtype.comp (Subgroup.inclusion (Lsub_le_U U H σ))) A from rfl,
          Subgroup.subtype_comp_inclusion]))
      n

/-! ## Base-degree (`n = 0`) `H0π` transport helpers -/

/-- Element (`H0π`) form of `homologyRes_zero_H0Iso_coinv`: transporting the
base-degree restriction map through `H0π` on both ends turns `homologyRes B L 0`
into the right-coset transfer sum `∑_{c ∈ L\Q} B.ρ (c.out) w`. -/
theorem homologyRes_zero_H0π (B : Rep.{u} k G) (L : Subgroup G) (w : B.V) :
    (homologyRes B L 0).hom (groupHomology.H0π B w)
      = groupHomology.H0π (Rep.res L.subtype B)
          (∑ c : rightCosets L, B.ρ (Quotient.out c) w) := by
  classical
  have h := homologyRes_zero_H0Iso_coinv B L w
  have e1 : (groupHomology.H0Iso B).inv.hom (Representation.Coinvariants.mk B.ρ w)
      = groupHomology.H0π B w := by
    rw [show Representation.Coinvariants.mk B.ρ w
          = ((coinvariantsMk k G).app B).hom w from rfl]
    exact groupHomology.coinvariantsMk_comp_H0Iso_inv_apply B w
  have e2 : (groupHomology.H0Iso (Rep.res L.subtype B)).inv.hom
        (Representation.Coinvariants.mk (Rep.res L.subtype B).ρ
          (∑ c : rightCosets L, B.ρ (Quotient.out c) w))
      = groupHomology.H0π (Rep.res L.subtype B)
          (∑ c : rightCosets L, B.ρ (Quotient.out c) w) := by
    have : Fintype ↥L := Fintype.ofFinite _
    rw [show Representation.Coinvariants.mk (Rep.res L.subtype B).ρ
            (∑ c : rightCosets L, B.ρ (Quotient.out c) w)
          = ((coinvariantsMk k ↥L).app (Rep.res L.subtype B)).hom
              (∑ c : rightCosets L, B.ρ (Quotient.out c) w) from rfl]
    exact groupHomology.coinvariantsMk_comp_H0Iso_inv_apply (Rep.res L.subtype B) _
  rw [e1] at h
  rw [← e2, ← h]
  simp

/-- **Base-degree (`n = 0`) `H0Iso` characterization of the LHS `corHomology ≫
resHomology`.**  Transported through `H0Iso` on both ends it is the ambient
right-coset transfer sum `∑_{c ∈ U\G} A.ρ (c.out) x` on coinvariants — the
coinvariants (homology) dual of the cohomology `hLHS` step in
`res_cor_eq_sum_dcTerm_zero`. -/
theorem corHomology_res_zero_H0Iso (A : Rep.{u} k G) (U H : Subgroup G) (x : A.V) :
    (groupHomology.H0Iso (Rep.res U.subtype A)).hom.hom
        ((corHomology A H 0 ≫ resHomology A U 0).hom
          ((groupHomology.H0Iso (Rep.res H.subtype A)).inv.hom
            (Representation.Coinvariants.mk (Rep.res H.subtype A).ρ x)))
      = Representation.Coinvariants.mk (Rep.res U.subtype A).ρ
          (∑ c : rightCosets U, A.ρ (Quotient.out c) x) := by
  classical
  have : Fintype ↥H := Fintype.ofFinite _
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- BUMP (B.5): `coinvariantsMk_comp_H0Iso_inv_apply` now states `Coinvariants.mk A.ρ x` directly.
  rw [groupHomology.coinvariantsMk_comp_H0Iso_inv_apply,
      show corHomology A H 0
            = groupHomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 0 from rfl,
      groupHomology.H0π_comp_map_apply,
      show resHomology A U 0 = homologyRes A U 0 from rfl,
      homologyRes_zero_H0π,
      groupHomology.H0π_comp_H0Iso_hom_apply]
  rfl

omit [Finite G] in
/-- Nested-restriction variant of `TateCohomology.hom_eqToHom_res_apply`: an `eqToHom`
between two doubly-restricted representations `A|_{p}|_{f} = A|_{q}|_{g}` (possibly through
different middle groups) acts as the identity on carriers. -/
private theorem hom_eqToHom_res_res_apply {G' H₁' H₂' K' : Type u} [Group G'] [Group H₁']
    [Group H₂'] [Group K'] {A' : Rep k K'} {f : G' →* H₁'} {p : H₁' →* K'} {g : G' →* H₂'}
    {q : H₂' →* K'} (h : Rep.res f (Rep.res p A') = Rep.res g (Rep.res q A'))
    (x : Rep.res f (Rep.res p A')) :
    (Hom.hom (eqToHom h)) x = x :=
  eq_of_heq (hom_eqToHom_apply h x)

omit [Finite G] in
/-- Single-to-nested variant of `TateCohomology.hom_eqToHom_res_apply`: an `eqToHom`
`A|_{g} = A|_{p}|_{f}` acts as the identity on carriers. -/
private theorem hom_eqToHom_res_res_single_apply {G' H' K' : Type u} [Group G'] [Group H']
    [Group K'] {A' : Rep k K'} {g : G' →* K'} {f : G' →* H'} {p : H' →* K'}
    (h : Rep.res g A' = Rep.res f (Rep.res p A')) (x : Rep.res g A') :
    (Hom.hom (eqToHom h)) x = x :=
  eq_of_heq (hom_eqToHom_apply h x)

/-- **Base-degree (`n = 0`) `H0Iso` characterization of one homology double-coset
summand.**  Transported through `H0Iso` on both ends and read off on coinvariants,
`dcTermHomology U H A σ 0` sends `[x]` to `[∑_{d ∈ K_σ\H} A.ρ (σ · d.out) x]` — the
coinvariants (homology) dual of the cohomology `dcTerm_zero_transport`. -/
theorem dcTermHomology_zero_H0Iso (U H : Subgroup G) (A : Rep.{u} k G) (σ : G) (x : A.V) :
    (groupHomology.H0Iso (Rep.res U.subtype A)).hom.hom
        ((dcTermHomology U H A σ 0).hom
          ((groupHomology.H0Iso (Rep.res H.subtype A)).inv.hom
            (Representation.Coinvariants.mk (Rep.res H.subtype A).ρ x)))
      = Representation.Coinvariants.mk (Rep.res U.subtype A).ρ
          (∑ d : rightCosets ((Ksub U H σ).subgroupOf H),
            A.ρ (σ * ((Quotient.out d : H) : G)) x) := by
  classical
  let : Fintype ↥H := Fintype.ofFinite _
  -- `eqToHom` between the equal restricted-homology objects acts trivially on `H0π`.
  have key_eq : ∀ (S₁ S₂ : Subgroup G) (_ : S₁ = S₂)
      (p : groupHomology (Rep.res S₁.subtype A) 0
          = groupHomology (Rep.res S₂.subtype A) 0) (y : A.V),
      (eqToHom p).hom (groupHomology.H0π (Rep.res S₁.subtype A) y)
        = groupHomology.H0π (Rep.res S₂.subtype A) y := by
    rintro S₁ S₂ rfl p y
    rw [show p = rfl from rfl]; simp
  rw [dcTermHomology]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- BUMP (B.5): `coinvariantsMk_comp_H0Iso_inv_apply` now states `Coinvariants.mk A.ρ x` directly.
  rw [groupHomology.coinvariantsMk_comp_H0Iso_inv_apply]
  rw [homologyRes_zero_H0π]
  rw [groupHomology.H0π_comp_map_apply,
      conjHomology, groupHomology.H0π_comp_map_apply,
      key_eq (conjSubgroup (Ksub U H σ) σ) (Lsub U H σ) (conjSubgroup_Ksub U H σ)
        (by rw [conjSubgroup_Ksub]),
      groupHomology.H0π_comp_map_apply,
      groupHomology.H0π_comp_H0Iso_hom_apply]
  -- Read off the coefficient chain: the `eqToHom`s are identities on carriers and
  -- `conjCoeffHomology` acts as `A.ρ σ`; then flatten the coset sum.
  congr 1
  rw [hom_eqToHom_res_res_apply, conjCoeffHomology_hom_apply, hom_eqToHom_res_res_single_apply,
    map_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Rep.res_obj_ρ, MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul,
    Subgroup.coe_subtype]

/-! ## Double-coset reindexing of right cosets

Group-theoretic helpers for `mackeyNorm_coinv_eq_sum_dcTermHomology_zero`, extracted from its
proof: membership in `σ⁻¹Uσ` and in `K_σ`, and the bijection `⊔_q (K_{σ_q}\H) ≅ U\G`. They read
`Ksub` and `dcRep` through their equation lemmas, so no consumer has to unfold them. -/

omit [Finite G] in
/-- Membership in the conjugate subgroup `σ⁻¹Uσ`: `g ∈ s⁻¹Us ↔ sgs⁻¹ ∈ U`. -/
theorem mem_conjSubgroup_inv_iff (U : Subgroup G) (g s : G) :
    g ∈ conjSubgroup U s⁻¹ ↔ s * g * s⁻¹ ∈ U := by
  constructor
  · intro hg
    rw [conjSubgroup, Subgroup.mem_map] at hg
    obtain ⟨w, hw, rfl⟩ := hg
    rw [MonoidHom.coe_ofClass, MulAut.conj_apply,
      show s * (s⁻¹ * w * s⁻¹⁻¹) * s⁻¹ = w from by group]
    exact hw
  · intro h
    rw [conjSubgroup, Subgroup.mem_map]
    refine ⟨s * g * s⁻¹, h, ?_⟩
    rw [MonoidHom.coe_ofClass, MulAut.conj_apply]
    group

omit [Finite G] in
/-- Membership in `K_σ = H ∩ σ⁻¹Uσ`. -/
theorem mem_Ksub_iff (U H : Subgroup G) (σ g : G) :
    g ∈ Ksub U H σ ↔ g ∈ H ∧ σ * g * σ⁻¹ ∈ U := by
  rw [Ksub, Subgroup.mem_inf, mem_conjSubgroup_inv_iff]

omit [Finite G] in
/-- The chosen representative `dcRep U H q` lies in the double coset `q`. -/
theorem dcMk_dcRep (U H : Subgroup G) (q : DoubleCoset.Quotient (U : Set G) H) :
    DoubleCoset.mk U H (dcRep U H q) = q := by
  rw [dcRep]
  exact DoubleCoset.out_eq' q

omit [Finite G] in
/-- The double-coset reindexing `⊔_{q ∈ U\G/H} (K_{σ_q}\H) → U\G`,
`(q, d) ↦ U·(σ_q · d.out)` with `σ_q = dcRep U H q`, is injective. -/
theorem injective_dcSigma_rightCosets (U H : Subgroup G) :
    Function.Injective (fun z : (Σ q : DoubleCoset.Quotient (U : Set G) H,
        rightCosets ((Ksub U H (dcRep U H q)).subgroupOf H)) =>
      (Quotient.mk _ (dcRep U H z.1 * ((Quotient.out z.2 : H) : G)) : rightCosets U)) := by
  rintro ⟨q1, d1⟩ ⟨q2, d2⟩ hxy
  -- `hrel : (σ2 * o2) * (σ1 * o1)⁻¹ ∈ U`, with `σᵢ := dcRep U H qᵢ`, `oᵢ := (out dᵢ : G)`.
  have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)
  -- Double-coset equality forces `q1 = q2`.
  have hHmem : ((Quotient.out d1 : H) : G) * ((Quotient.out d2 : H) : G)⁻¹ ∈ H :=
    H.mul_mem (SetLike.coe_mem _) (H.inv_mem (SetLike.coe_mem _))
  have hdc : DoubleCoset.mk U H (dcRep U H q1) = DoubleCoset.mk U H (dcRep U H q2) := by
    rw [DoubleCoset.eq]
    exact ⟨_, hrel, _, hHmem, by group⟩
  have hq : q1 = q2 := by
    rw [← dcMk_dcRep U H q1, ← dcMk_dcRep U H q2, hdc]
  subst hq
  -- With `q1 = q2`, the correction lies in `K_σ`, forcing `d1 = d2`.
  have hKmem : ((Quotient.out d2 : H) : G) * ((Quotient.out d1 : H) : G)⁻¹
      ∈ Ksub U H (dcRep U H q1) := by
    rw [mem_Ksub_iff]
    refine ⟨H.mul_mem (SetLike.coe_mem _) (H.inv_mem (SetLike.coe_mem _)), ?_⟩
    rw [show dcRep U H q1 * (((Quotient.out d2 : H) : G) * ((Quotient.out d1 : H) : G)⁻¹)
          * (dcRep U H q1)⁻¹
        = (dcRep U H q1 * ((Quotient.out d2 : H) : G))
          * (dcRep U H q1 * ((Quotient.out d1 : H) : G))⁻¹ from by group]
    exact hrel
  have hp : d1 = d2 := by
    rw [← Quotient.out_eq d1, ← Quotient.out_eq d2]
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      exact hKmem))
  rw [hp]

omit [Finite G] in
/-- The double-coset reindexing `⊔_{q ∈ U\G/H} (K_{σ_q}\H) → U\G` is surjective: a right
coset `U·g` is hit by `(q, d)` with `q = UgH` and `d` the `K_{σ_q}`-coset of the `H`-part of
`g = u · σ_q · y`. -/
theorem surjective_dcSigma_rightCosets (U H : Subgroup G) :
    Function.Surjective (fun z : (Σ q : DoubleCoset.Quotient (U : Set G) H,
        rightCosets ((Ksub U H (dcRep U H q)).subgroupOf H)) =>
      (Quotient.mk _ (dcRep U H z.1 * ((Quotient.out z.2 : H) : G)) : rightCosets U)) := by
  intro c
  set g : G := Quotient.out c with hgdef
  set q : DoubleCoset.Quotient (U : Set G) H := DoubleCoset.mk U H g with hqdef
  have hdc : DoubleCoset.mk U H (dcRep U H q) = DoubleCoset.mk U H g := by
    rw [dcMk_dcRep, hqdef]
  rw [DoubleCoset.eq] at hdc
  obtain ⟨u, hu, y, hy, heq⟩ := hdc
  -- `heq : g = u * (dcRep U H q) * y`, `u ∈ U`, `y ∈ H`.
  set p : rightCosets ((Ksub U H (dcRep U H q)).subgroupOf H) :=
    Quotient.mk _ (⟨y, hy⟩ : H) with hpdef
  refine ⟨⟨q, p⟩, ?_⟩
  -- `y * (out p)⁻¹ ∈ K_σ` since `out p` and `y` are the same `K_σ\H`-coset.
  have hrel_p : (⟨y, hy⟩ : H) * (Quotient.out p)⁻¹
      ∈ (Ksub U H (dcRep U H q)).subgroupOf H := by
    have hd : Quotient.mk (QuotientGroup.rightRel ((Ksub U H (dcRep U H q)).subgroupOf H))
          (Quotient.out p) = Quotient.mk _ (⟨y, hy⟩ : H) := by
      rw [Quotient.out_eq]
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact hd)
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, mem_Ksub_iff] at hrel_p
  -- Hence `σ · (y · (out p)⁻¹) · σ⁻¹ ∈ U`.
  have hconj : dcRep U H q * (y * ((Quotient.out p : H) : G)⁻¹) * (dcRep U H q)⁻¹ ∈ U :=
    hrel_p.2
  rw [← Quotient.out_eq c, ← hgdef]
  refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
  -- `g * (σ · out p)⁻¹ = u * (σ · (y · out p⁻¹) · σ⁻¹) ∈ U`.
  rw [heq]
  rw [show (u * dcRep U H q * y) * (dcRep U H q * ((Quotient.out p : H) : G))⁻¹
        = u * (dcRep U H q * (y * ((Quotient.out p : H) : G)⁻¹) * (dcRep U H q)⁻¹)
      from by group]
  exact U.mul_mem hu hconj

omit [Finite G] in
/-- **Double-coset decomposition of right cosets.**  The reindexing map
`⊔_{q ∈ U\G/H} (K_{σ_q}\H) → U\G`, `(q, d) ↦ U·(σ_q · d.out)` with `σ_q = dcRep U H q`,
is a bijection. -/
theorem bijective_dcSigma_rightCosets (U H : Subgroup G) :
    Function.Bijective (fun z : (Σ q : DoubleCoset.Quotient (U : Set G) H,
        rightCosets ((Ksub U H (dcRep U H q)).subgroupOf H)) =>
      (Quotient.mk _ (dcRep U H z.1 * ((Quotient.out z.2 : H) : G)) : rightCosets U)) :=
  ⟨injective_dcSigma_rightCosets U H, surjective_dcSigma_rightCosets U H⟩

-- blueprint.tex foundations:double-coset (Prop.) / foundations:cor-res (Cor. 1.21).
-- Coinvariants (homology) dual of the module identity
-- `TateCohomology.corNormRaw_eq_sum_dcTerm_zero`: the right-coset transversal
-- transfer `∑_{c ∈ U\G} A.ρ c.out` matches, on the `U`-coinvariants of `A`, the
-- double-coset sum `∑_q ∑_{d ∈ K_{σq}\H} A.ρ (σq · d.out)`, via the double-coset
-- decomposition `U\G ≅ ⊔_q (K_{σq}\H)` (`bijective_dcSigma_rightCosets`).
-- Length (~47 lines): necessary as written — it factors `g ↦ [A.ρ g x]` through `U\G`
-- (`F`, `Fbar`) and repackages both sides as sums of `Fbar` over the two index sets. The general
-- content (the bijection `⊔_q (K_{σq}\H) ≅ U\G`, ~60 lines) is already extracted as
-- `bijective_dcSigma_rightCosets`; no construction is at fault. The strategy is the direct one,
-- mirroring the cohomology dual `corNormRaw_eq_sum_dcTerm_zero`, and is not circular.
/-- **Combinatorial coinvariants double-coset identity (base degree).** -/
theorem mackeyNorm_coinv_eq_sum_dcTermHomology_zero
    (U H : Subgroup G) (A : Rep.{u} k G) [Finite (G ⧸ H)] (x : A.V) :
    (∑ c : rightCosets U, Representation.Coinvariants.mk (Rep.res U.subtype A).ρ
        (A.ρ (Quotient.out c) x))
      = ∑ q : DoubleCoset.Quotient (U : Set G) H,
          Representation.Coinvariants.mk (Rep.res U.subtype A).ρ
            (∑ d : rightCosets ((Ksub U H (dcRep U H q)).subgroupOf H),
              A.ρ (dcRep U H q * ((Quotient.out d : H) : G)) x) := by
  classical
  -- The function `g ↦ [A.ρ g x]` on `U`-coinvariants; it factors through `U\G`
  -- because `[A.ρ (u*g) x] = [A.ρ g x]` for `u ∈ U`.
  set F : G → Representation.Coinvariants (Rep.res U.subtype A).ρ :=
    fun g => Representation.Coinvariants.mk (Rep.res U.subtype A).ρ (A.ρ g x) with hFdef
  have hFrel : ∀ a b : G, (QuotientGroup.rightRel U) a b → F a = F b := by
    intro a b hab
    rw [QuotientGroup.rightRel_apply] at hab
    change Representation.Coinvariants.mk (Rep.res U.subtype A).ρ (A.ρ a x)
      = Representation.Coinvariants.mk (Rep.res U.subtype A).ρ (A.ρ b x)
    have hcompute : (Rep.res U.subtype A).ρ ⟨b * a⁻¹, hab⟩ (A.ρ a x) = A.ρ b x := by
      change A.ρ (b * a⁻¹) (A.ρ a x) = A.ρ b x
      rw [← Module.End.mul_apply, ← map_mul, show (b * a⁻¹) * a = b from by group]
    rw [← hcompute, Representation.Coinvariants.mk_self_apply]
  set Fbar : rightCosets U → Representation.Coinvariants (Rep.res U.subtype A).ρ :=
    Quotient.lift F hFrel with hFbardef
  -- The reindexing map `⊔_q (K_{σq}\H) → U\G`, `d ↦ U·(σq · d.out)`.
  set φ : (Σ q : DoubleCoset.Quotient (U : Set G) H,
      rightCosets ((Ksub U H (dcRep U H q)).subgroupOf H)) → rightCosets U :=
    fun z => Quotient.mk _ (dcRep U H z.1 * ((Quotient.out z.2 : H) : G)) with hφdef
  -- LHS as a sum of `Fbar`.
  have hLHS : (∑ c : rightCosets U, Representation.Coinvariants.mk (Rep.res U.subtype A).ρ
        (A.ρ (Quotient.out c) x))
      = ∑ c, Fbar c := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    change F (Quotient.out c) = Fbar c
    rw [hFbardef]
    exact congrArg (Quotient.lift F hFrel) (Quotient.out_eq c)
  -- RHS as a double sum of `Fbar ∘ φ`.
  have hRHS : (∑ q : DoubleCoset.Quotient (U : Set G) H,
        Representation.Coinvariants.mk (Rep.res U.subtype A).ρ
          (∑ d : rightCosets ((Ksub U H (dcRep U H q)).subgroupOf H),
            A.ρ (dcRep U H q * ((Quotient.out d : H) : G)) x))
      = ∑ q, ∑ d, Fbar (φ ⟨q, d⟩) := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rfl
  -- Repackage the double sum over the sigma type.
  have hsig : (∑ z : (Σ q : DoubleCoset.Quotient (U : Set G) H,
        rightCosets ((Ksub U H (dcRep U H q)).subgroupOf H)), Fbar (φ z))
      = ∑ q, ∑ d, Fbar (φ ⟨q, d⟩) := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  -- Assemble along the double-coset bijection.
  rw [hLHS, hRHS, ← hsig]
  exact (Fintype.sum_bijective φ (bijective_dcSigma_rightCosets U H)
    (fun z => Fbar (φ z)) Fbar (fun _ => rfl)).symm

-- blueprint.tex foundations:double-coset (Prop.) / foundations:cor-res (Cor. 1.21).
-- Base-degree (`n = 0`) instance of the coefficient-preserving homology
-- Mackey/double-coset formula, i.e. the homology dual of
-- `TateCohomology.res_cor_eq_sum_dcTerm_zero`.
/-- **Base-degree (`n = 0`) coefficient-preserving homology double-coset formula.**
The homology dual of `TateCohomology.res_cor_eq_sum_dcTerm_zero`, obtained by
transporting both sides through `H₀ ≅ coinvariants` (`groupHomology.H0Iso`): the
left-hand `corHomology ≤ resHomology` equals the explicit double-coset sum
`∑_q dcTermHomology`.  The homology transport of each side is machine-checked via
`corHomology_res_zero_H0Iso` and `dcTermHomology_zero_H0Iso`, reducing to the
combinatorial coinvariants identity `mackeyNorm_coinv_eq_sum_dcTermHomology_zero`. -/
theorem corHomology_res_eq_sum_dcTermHomology_zero
    (U H : Subgroup G) (A : Rep.{u} k G) [Finite (G ⧸ H)] :
    corHomology A H 0 ≫ resHomology A U 0
      = ∑ q : DoubleCoset.Quotient (U : Set G) H,
          dcTermHomology U H A (dcRep U H q) 0 := by
  classical
  have inj : Function.Injective (groupHomology.H0Iso (Rep.res U.subtype A)).hom.hom := by
    intro a b hab
    have := congrArg (groupHomology.H0Iso (Rep.res U.subtype A)).inv.hom hab
    simpa using this
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, hx⟩ := Representation.Coinvariants.mk_surjective (Rep.res H.subtype A).ρ
    ((groupHomology.H0Iso (Rep.res H.subtype A)).hom.hom y)
  have hy : y = (groupHomology.H0Iso (Rep.res H.subtype A)).inv.hom
      (Representation.Coinvariants.mk (Rep.res H.subtype A).ρ x) := by
    rw [hx]
    simp
  subst hy
  apply inj
  show (groupHomology.H0Iso (Rep.res U.subtype A)).hom.hom
      ((corHomology A H 0 ≫ resHomology A U 0).hom _) = _
  rw [corHomology_res_zero_H0Iso]
  simp only [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  rw [Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) =>
    dcTermHomology_zero_H0Iso U H A (dcRep U H q) x)]
  exact mackeyNorm_coinv_eq_sum_dcTermHomology_zero U H A x

/-! ## The homology double-coset formula (statement)

The all-degree coefficient-preserving formula
`corHomology_res_eq_sum_dcTermHomology` is assembled in
`ContinuousCohomology.HomologyDoubleCosetDelta` (it consumes the iterated
δ-naturality squares proved there); the base-degree case
`corHomology_res_eq_sum_dcTermHomology_zero` lives above. -/

end Finite

end ContinuousCohomology
