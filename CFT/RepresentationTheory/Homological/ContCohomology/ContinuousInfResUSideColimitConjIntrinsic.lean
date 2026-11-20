/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResUSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResUSideColimitConj

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyTransportFinite

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyTransportInf

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerResSquare


/-!
# Intrinsic `G ⧸ U`-conjugation on `Hⁿ_cont(↥U, res A)` and the apex bridge

For an open normal `U ⊴ G` of a profinite group `G` and a discrete `G`-module
`A`, this module introduces the **intrinsic** `σ`-conjugation endomorphism of the
forgotten continuous cohomology of the subgroup `↥U`,

    (forgetTopModuleCat k).obj
      ((continuousCohomology k ↥U n).obj (discreteModel (Rep.res U.subtype A))),

the continuous analogue of `TateCohomology.conjEndo`.  It is defined
*intrinsically*, induced by the σ-conjugation automorphism of the pair
`(↥U, res A)` — the inner automorphism `u ↦ σ u σ⁻¹` of `↥U` (a group
automorphism since `U ⊴ G`, and a homeomorphism), paired with the compatible
coefficient map `a ↦ σ · a` — transported to continuous cohomology through the
reusable group-transport iso `continuousCohomologyTransport`
(`ContinuousCohomologyTransport.lean`).  In particular it is **not** defined by
transport through `uSideLayerInfResColimIso`.

## Main declarations

* `uSideConjContinuousMulEquiv A U σ` — the σ-conjugation homeomorphism
  `↥U ≃ₜ* ↥U`, `u ↦ σ u σ⁻¹`.
* `uSideConjCoeffIso A U σ` — the compatible coefficient iso `a ↦ σ · a`.
* `uSideIntrinsicConj A U n σ` — the intrinsic continuous σ-conjugation
  endomorphism of the forgotten `Hⁿ_cont(↥U, res A)`.
* `uSideLayerInfResColimIso_intrinsicConj` — **the bridge**: the reindexed apex
  iso `uSideLayerInfResColimIso` intertwines the apex conjugation
  `colimMap (uSideColimConjNatTrans …)` with the intrinsic conjugation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section IntrinsicConj

open Representation groupCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (U : OpenNormalSubgroup G) (n : ℕ)

/-- The σ-conjugation `k`-linear automorphism `a ↦ σ · a` of the underlying
module of a representation `A`, with inverse `a ↦ σ⁻¹ · a` (`= A.ρ σ⁻¹`).

`@[implicit_reducible]`: a transparent wrapper — `LinearEquiv.ofLinearMap` of the known maps
`A.ρ σ`, `A.ρ σ⁻¹`, the inverse laws being `Prop` arguments. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — coefficient automorphism a ↦ σ·a
@[implicit_reducible]
noncomputable def repRhoLinearEquiv (σ : G) : A.V ≃ₗ[k] A.V :=
  LinearEquiv.ofLinearMap (A.ρ σ) (A.ρ σ⁻¹)
    (by ext v
        change A.ρ σ (A.ρ σ⁻¹ v) = v
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self])
    (by ext v
        change A.ρ σ⁻¹ (A.ρ σ v) = v
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])

/-- The **σ-conjugation homeomorphism** `↥U ≃ₜ* ↥U`, `u ↦ σ u σ⁻¹`.  This is a
group automorphism of `↥U` because `U ⊴ G` (`Normal.conj_mem`), and it is a
homeomorphism because conjugation `x ↦ σ x σ⁻¹` is continuous on `G`
(composition of `mulLeft`/`mulRight`) and `↥U` carries the subspace topology.

`@[implicit_reducible]`: a transparent wrapper — the bundle of the explicit maps
`u ↦ σuσ⁻¹`, `u ↦ σ⁻¹uσ`, every other field a `Prop`; consumers then read `c_σ u` as `σuσ⁻¹`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — inner automorphism of ↥U by σ
@[implicit_reducible]
noncomputable def uSideConjContinuousMulEquiv (σ : G) :
    ↥(U : Subgroup G) ≃ₜ* ↥(U : Subgroup G) :=
  haveI : (U : Subgroup G).Normal := U.isNormal'
  { toFun := fun u => ⟨σ * (u : G) * σ⁻¹, ‹(U : Subgroup G).Normal›.conj_mem u u.property σ⟩
    invFun := fun u => ⟨σ⁻¹ * (u : G) * σ, by
      have := ‹(U : Subgroup G).Normal›.conj_mem u u.property σ⁻¹
      simpa using this⟩
    left_inv := fun u => by
      apply Subtype.ext
      change σ⁻¹ * (σ * (u : G) * σ⁻¹) * σ = (u : G); group
    right_inv := fun u => by
      apply Subtype.ext
      change σ * (σ⁻¹ * (u : G) * σ) * σ⁻¹ = (u : G); group
    map_mul' := fun a b => by
      apply Subtype.ext
      change σ * ((a : G) * (b : G)) * σ⁻¹
        = (σ * (a : G) * σ⁻¹) * (σ * (b : G) * σ⁻¹); group
    continuous_toFun := by
      apply continuous_induced_rng.2
      exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
    continuous_invFun := by
      apply continuous_induced_rng.2
      exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const) }

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem uSideConjContinuousMulEquiv_apply (σ : G) (u : ↥(U : Subgroup G)) :
    ((uSideConjContinuousMulEquiv U σ u : ↥(U : Subgroup G)) : G) = σ * (u : G) * σ⁻¹ :=
  rfl

/-- The **compatible coefficient iso** `discreteModel (res A) ≅ res c_σ (discreteModel (res A))`
for the conjugation homeomorphism `c_σ` above, with underlying `k`-linear map `a ↦ σ · a`
(`repRhoLinearEquiv`) and inverse `a ↦ σ⁻¹ · a`.  Equivariance is the identity
`σ · (u · a) = (σ u σ⁻¹) · (σ · a)` for `u : ↥U`.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `Action (TopModuleCat k) _` → `TopRep k _`,
`Action.res c_σ` → `TopRep.res` along the bundled `contHom c_σ` that
`continuousCohomologyTransport` takes; the iso is assembled from two `ConcreteCategory.ofHom`s
instead of `Action.mkIso`.)

`@[implicit_reducible]`: an iso relabel — both components are `ConcreteCategory.ofHom` of the
known maps `a ↦ σ · a`, `a ↦ σ⁻¹ · a`, the other fields `Prop`s. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — coefficient leg of the conjugation pair
@[implicit_reducible]
noncomputable def uSideConjCoeffIso (σ : G) :
    discreteModel (Rep.res (U : Subgroup G).subtype A) ≅
      TopRep.res ((contHom (uSideConjContinuousMulEquiv U σ) :
          ↥(U : Subgroup G) →ₜ* ↥(U : Subgroup G)) : ↥(U : Subgroup G) →* ↥(U : Subgroup G))
        (discreteModel (Rep.res (U : Subgroup G).subtype A)) where
  hom := ConcreteCategory.ofHom
    ⟨{ toLinearMap := (repRhoLinearEquiv A σ).toLinearMap
       cont := continuous_of_discreteTopology }, fun u => by
      ext a
      change A.ρ σ (A.ρ (u : G) a) = A.ρ (σ * (u : G) * σ⁻¹) (A.ρ σ a)
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      group⟩
  inv := ConcreteCategory.ofHom
    ⟨{ toLinearMap := (repRhoLinearEquiv A σ).symm.toLinearMap
       cont := continuous_of_discreteTopology }, fun u => by
      ext a
      change A.ρ σ⁻¹ (A.ρ (σ * (u : G) * σ⁻¹) a) = A.ρ (u : G) (A.ρ σ⁻¹ a)
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      group⟩
  hom_inv_id := by
    ext a
    exact (repRhoLinearEquiv A σ).symm_apply_apply a
  inv_hom_id := by
    ext a
    exact (repRhoLinearEquiv A σ).apply_symm_apply a

/-- **The intrinsic continuous σ-conjugation endomorphism** on the forgotten
`Hⁿ_cont(↥U, res A)` (deliverable (1)): the group-transport iso
`continuousCohomologyTransport` for the σ-conjugation homeomorphism `c_σ` of `↥U`
and the compatible coefficient iso `a ↦ σ · a`, viewed through
`forgetTopModuleCat k`.  This is genuinely intrinsic — built from the
conjugation automorphism of the pair `(↥U, res A)` — and does **not** go through
`uSideLayerInfResColimIso`.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `(continuousCohomology k ↥U n).obj X` →
`continuousCohomology n X`.) -/
-- blueprint.tex foundations:conj (Prop. 1.18) — continuous analogue of conjEndo
noncomputable def uSideIntrinsicConj (σ : G) :
    (forgetTopModuleCat k).obj
        (continuousCohomology n (discreteModel (Rep.res (U : Subgroup G).subtype A))) ⟶
      (forgetTopModuleCat k).obj
        (continuousCohomology n (discreteModel (Rep.res (U : Subgroup G).subtype A))) :=
  (forgetTopModuleCat k).map
    (continuousCohomologyTransport (uSideConjContinuousMulEquiv U σ) n
      (uSideConjCoeffIso A U σ)).hom

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem uSideConjContinuousMulEquiv_symm_apply (σ : G) (u : ↥(U : Subgroup G)) :
    (((uSideConjContinuousMulEquiv U σ).toMulEquiv.symm u : ↥(U : Subgroup G)) : G)
      = σ⁻¹ * (u : G) * σ :=
  rfl

section Descended

variable (σ : G) (V : LayerInfResIndexCat U)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- σ-conjugation `u ↦ σuσ⁻¹` on `↥U` preserves the open normal subgroup
`W := V ∩ U` (as a subgroup of `↥U`): both `V ⊴ G` and `U ⊴ G`, so `σ V σ⁻¹ = V`
and `σ U σ⁻¹ = U`. -/
-- blueprint.tex triviality:sylow (2) — conjugation preserves the layer `V ∩ U`
theorem uSideConj_map_restrictionONS :
    Subgroup.map (uSideConjContinuousMulEquiv U σ).toMulEquiv.toMonoidHom
        (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))
      = (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G)) := by
  have hV : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have hU : (U : Subgroup G).Normal := U.isNormal'
  apply le_antisymm
  · rintro z ⟨y, hy, rfl⟩
    simp only [restrictionONS_toSubgroup, Subgroup.mem_subgroupOf] at hy ⊢
    change σ * ((y : ↥(U : Subgroup G)) : G) * σ⁻¹ ∈ (V.obj.unop : Subgroup G)
    exact hV.conj_mem _ hy σ
  · intro x hx
    simp only [restrictionONS_toSubgroup, Subgroup.mem_subgroupOf] at hx
    have hmemU : σ⁻¹ * ((x : ↥(U : Subgroup G)) : G) * σ ∈ (U : Subgroup G) := by
      have := hU.conj_mem _ (x : ↥(U : Subgroup G)).property σ⁻¹
      simpa [mul_assoc] using this
    rw [Subgroup.mem_map]
    refine ⟨⟨σ⁻¹ * ((x : ↥(U : Subgroup G)) : G) * σ, hmemU⟩, ?_, ?_⟩
    · simp only [restrictionONS_toSubgroup, Subgroup.mem_subgroupOf]
      have := hV.conj_mem _ hx σ⁻¹
      simpa [mul_assoc] using this
    · apply Subtype.ext
      change σ * (σ⁻¹ * ((x : ↥(U : Subgroup G)) : G) * σ) * σ⁻¹
        = ((x : ↥(U : Subgroup G)) : G)
      group

/-- The **descended σ-conjugation homeomorphism** `φ̄ : (↥U ⧸ W) ≃ₜ* (↥U ⧸ W)`,
the descent of `φ = uSideConjContinuousMulEquiv U σ` to the finite quotient
`↥U/(V∩U)` (conjugation by `⟦σ⟧`).  It descends because `φ` preserves
`W = V ∩ U` (`uSideConj_map_restrictionONS`); it is continuous because the
quotient is finite discrete (`W` open in `↥U`).

`@[implicit_reducible]`: a transparent wrapper — `QuotientGroup.congr` of the known `c_σ` with
the two continuity `Prop` fields. -/
-- blueprint.tex triviality:sylow (2) — descended conjugation on the layer `↥U/(V∩U)`
@[implicit_reducible]
noncomputable def uSideQuotConjContinuousMulEquiv :
    (↥(U : Subgroup G) ⧸
        (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))) ≃ₜ*
      (↥(U : Subgroup G) ⧸
        (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))) :=
  haveI : DiscreteTopology
      (↥(U : Subgroup G) ⧸
        (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))) :=
    QuotientGroup.discreteTopology_iff.mpr
      (restrictionONS (↑U : Subgroup G) V.obj.unop).toOpenSubgroup.isOpen'
  { QuotientGroup.congr
      (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))
      (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))
      (uSideConjContinuousMulEquiv U σ).toMulEquiv
      (uSideConj_map_restrictionONS U σ V) with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The descent identity `⟦σuσ⁻¹⟧ = ⟦σ⟧⟦u⟧⟦σ⟧⁻¹`:
`φ̄ ∘ mk'_W = mk'_W ∘ φ`. -/
-- blueprint.tex triviality:sylow (2) — the descent square for the layer conjugation
theorem uSideQuotConj_desc :
    (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.toMonoidHom.comp
        (QuotientGroup.mk'
          (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G)))
      = (QuotientGroup.mk'
          (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))).comp
          (uSideConjContinuousMulEquiv U σ).toMulEquiv.toMonoidHom := by
  refine MonoidHom.ext fun u => ?_
  rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The inverse descended conjugation on classes: `φ̄⁻¹ ⟦u⟧ = ⟦φ⁻¹ u⟧` (API lemma: consumers
rewrite with it instead of unfolding `uSideQuotConjContinuousMulEquiv`). -/
-- blueprint.tex triviality:sylow (2) — the descended conjugation on classes
@[simp]
theorem uSideQuotConjContinuousMulEquiv_symm_mk (u : ↥(U : Subgroup G)) :
    (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.symm (QuotientGroup.mk u)
      = (QuotientGroup.mk ((uSideConjContinuousMulEquiv U σ).toMulEquiv.symm u) :
          ↥(U : Subgroup G) ⧸
            (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))) :=
  rfl

/-- The `W = V ∩ U`-fixed submodule of `res A` (`A^W ⊆ A`, `W ⊴ ↥U`). -/
noncomputable abbrev descInvSub : Submodule k A.V :=
  Representation.invariants ((Rep.res (U : Subgroup G).subtype A).ρ.comp
    (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G)).subtype)

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **σ-conjugation preserves the `W`-fixed points.**  For `a ∈ A^W` and any
`τ : G`, `τ · a` is again `W`-fixed, because `W = V ∩ U` is normalised by `τ`
(both `V ⊴ G` and `U ⊴ G`). -/
-- blueprint.tex triviality:sylow (2) — a ↦ σ·a maps A^W into A^W
theorem uSideConj_rho_mem_invariants (τ : G) {a : A.V} (ha : a ∈ descInvSub A U V) :
    A.ρ τ a ∈ descInvSub A U V := by
  have hV : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have hU : (U : Subgroup G).Normal := U.isNormal'
  rw [descInvSub, Representation.mem_invariants] at ha ⊢
  intro g
  set w : G := ((g : ↥(U : Subgroup G)) : G) with hw
  have hwV : w ∈ (V.obj.unop : Subgroup G) := Subgroup.mem_subgroupOf.mp g.property
  have hwU : w ∈ (U : Subgroup G) := (g : ↥(U : Subgroup G)).property
  have hτwV : τ⁻¹ * w * τ ∈ (V.obj.unop : Subgroup G) := by
    have := hV.conj_mem w hwV τ⁻¹; simpa [mul_assoc] using this
  have hτwU : τ⁻¹ * w * τ ∈ (U : Subgroup G) := by
    have := hU.conj_mem w hwU τ⁻¹; simpa [mul_assoc] using this
  have hg' : (⟨τ⁻¹ * w * τ, hτwU⟩ : ↥(U : Subgroup G))
      ∈ (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G)) :=
    Subgroup.mem_subgroupOf.mpr (by simpa using hτwV)
  have key : A.ρ (τ⁻¹ * w * τ) a = a := ha ⟨⟨τ⁻¹ * w * τ, hτwU⟩, hg'⟩
  change A.ρ w (A.ρ τ a) = A.ρ τ a
  have hstep : A.ρ w (A.ρ τ a) = A.ρ τ (A.ρ (τ⁻¹ * w * τ) a) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    group
  rw [hstep, key]

/-- The `k`-linear automorphism `a ↦ σ · a` of the `W`-fixed submodule `A^W`
(the restriction of `repRhoLinearEquiv A σ` to `A^W`).

`@[implicit_reducible]`: a transparent wrapper — `LinearEquiv.ofLinearMap` of the restrictions of
`A.ρ σ`, `A.ρ σ⁻¹`, the inverse laws being `Prop` arguments. -/
-- blueprint.tex triviality:sylow (2) — coefficient leg of the descended conjugation
@[implicit_reducible]
noncomputable def uSideQuotConjCoeffLinearEquiv :
    ↥(descInvSub A U V) ≃ₗ[k] ↥(descInvSub A U V) :=
  LinearEquiv.ofLinearMap
    ((A.ρ σ).restrict (fun _ ha => uSideConj_rho_mem_invariants A U V σ ha))
    ((A.ρ σ⁻¹).restrict (fun _ ha => uSideConj_rho_mem_invariants A U V σ⁻¹ ha))
    (by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.coe_restrict_apply, LinearMap.id_coe, id_eq]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self])
    (by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.coe_restrict_apply, LinearMap.id_coe, id_eq]
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- σ-conjugation `a ↦ τ · a` preserves the relative invariants `A^W` of the discrete model
(the carrier of `(TopRep.relInvariantsFunctor k W).obj (discreteModel (res A))`); the
`relInvariants` form of `uSideConj_rho_mem_invariants`. -/
-- blueprint.tex triviality:sylow (2) — a ↦ σ·a maps A^W into A^W
theorem uSideConj_rho_mem_relInvariants (τ : G) {a : A.V}
    (ha : a ∈ (discreteModel (Rep.res (U : Subgroup G).subtype A)).ρ.relInvariants
      (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))) :
    A.ρ τ a ∈ (discreteModel (Rep.res (U : Subgroup G).subtype A)).ρ.relInvariants
      (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G)) :=
  (ContRepresentation.mem_relInvariants (discreteModel (Rep.res (U : Subgroup G).subtype A)).ρ
      (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))).2 fun w hw => by
    have h := (Representation.mem_invariants _ _).1
      (uSideConj_rho_mem_invariants A U V τ (a := a)
        ((Representation.mem_invariants _ _).2 fun w' => by
          rw [MonoidHom.comp_apply, Subgroup.subtype_apply]
          exact (ContRepresentation.mem_relInvariants
            (discreteModel (Rep.res (U : Subgroup G).subtype A)).ρ
            (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))).1
            ha w' w'.property))
      ⟨w, hw⟩
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply] at h
    exact h

/-- **The descended coefficient iso** `ē : A^W ≅ (res φ̄).obj A^W` on the `W`-fixed
points, induced by `a ↦ σ · a` (`uSideQuotConjCoeffLinearEquiv`).  Equivariance is
`σ · (⟦u⟧ · a) = ⟦σuσ⁻¹⟧ · (σ · a)` for `⟦u⟧ : ↥U ⧸ W`.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `fixedRepTop (res A) W` →
`(TopRep.relInvariantsFunctor k W).obj (discreteModel (res A))`,
`Action.res φ̄` → `TopRep.res` along
`contHom φ̄`; the carrier is the relative-invariants submodule, so the two components are
`a ↦ σ · a` and `a ↦ σ⁻¹ · a` restricted to it, built with `ConcreteCategory.ofHom`.)

`@[implicit_reducible]`: an iso relabel — both components are `ConcreteCategory.ofHom` of the
known restricted maps `a ↦ σ · a`, `a ↦ σ⁻¹ · a`, the other fields `Prop`s. -/
-- blueprint.tex triviality:sylow (2) — descended coefficient leg on A^W
@[implicit_reducible]
noncomputable def uSideQuotConjCoeffIso :
    (TopRep.relInvariantsFunctor k
        (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))).obj
        (discreteModel (Rep.res (U : Subgroup G).subtype A)) ≅
      TopRep.res ((contHom (uSideQuotConjContinuousMulEquiv U σ V) : _ →ₜ* _) : _ →* _)
        ((TopRep.relInvariantsFunctor k
            (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))).obj
          (discreteModel (Rep.res (U : Subgroup G).subtype A))) where
  hom := ConcreteCategory.ofHom
    ⟨{ toFun := fun x => ⟨A.ρ σ x.val, uSideConj_rho_mem_relInvariants A U V σ x.property⟩
       map_add' := fun x y => Subtype.ext (map_add (A.ρ σ) x.val y.val)
       map_smul' := fun c x => Subtype.ext (map_smul (A.ρ σ) c x.val)
       cont := continuous_of_discreteTopology }, fun g => by
      induction g using QuotientGroup.induction_on with
      | _ u =>
      refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
      change A.ρ σ (A.ρ ((u : ↥(U : Subgroup G)) : G) x.val)
        = A.ρ (σ * ((u : ↥(U : Subgroup G)) : G) * σ⁻¹) (A.ρ σ x.val)
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      group⟩
  inv := ConcreteCategory.ofHom
    ⟨{ toFun := fun x => ⟨A.ρ σ⁻¹ x.val, uSideConj_rho_mem_relInvariants A U V σ⁻¹ x.property⟩
       map_add' := fun x y => Subtype.ext (map_add (A.ρ σ⁻¹) x.val y.val)
       map_smul' := fun c x => Subtype.ext (map_smul (A.ρ σ⁻¹) c x.val)
       cont := continuous_of_discreteTopology }, fun g => by
      induction g using QuotientGroup.induction_on with
      | _ u =>
      refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
      change A.ρ σ⁻¹ (A.ρ (σ * ((u : ↥(U : Subgroup G)) : G) * σ⁻¹) x.val)
        = A.ρ ((u : ↥(U : Subgroup G)) : G) (A.ρ σ⁻¹ x.val)
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      group⟩
  hom_inv_id := by
    refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun x =>
      Subtype.ext ?_))
    exact (repRhoLinearEquiv A σ).symm_apply_apply x.val
  inv_hom_id := by
    refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun x =>
      Subtype.ext ?_))
    exact (repRhoLinearEquiv A σ).apply_symm_apply x.val

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The descent identity `uSideQuotConj_desc` for the bundled continuous homomorphisms
`contHom φ̄`, `contHom φ` and the continuous quotient map `QuotientTopGroup.mk W` — the form
`continuousInf_comp_continuousCohomologyTransport` takes (its upstream `ContinuousCohomology.map`
wants continuous monoid homs). -/
-- blueprint.tex triviality:sylow (2) — the descent square for the layer conjugation
theorem uSideQuotConj_contDesc :
    (contHom (uSideQuotConjContinuousMulEquiv U σ V)).comp
        (QuotientTopGroup.mk
          (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G)))
      = (QuotientTopGroup.mk
          (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))).comp
          (contHom (uSideConjContinuousMulEquiv U σ)) :=
  ContinuousMonoidHom.ext fun _ => rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The coefficient-compatibility square** required by
`continuousInf_comp_continuousCohomologyTransport`: both legs reduce, at the
underlying `k`-linear level, to `a ↦ σ · a` on `A^W` composed with the inclusion
`coeffInf`.  The middle identification (coming from the descent identity) is
the identity on underlying modules, since `TopRep.res` does not change the carrier.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: coefficients in `TopRep`, `fixedRepTop` →
`relInvariantsFunctor`, and the `eqToHom (congrArg …)` identification is the identity morphism
`resSquareCoeff` — the shape of `continuousInf_comp_continuousCohomologyTransport`'s `hcoeff`.) -/
-- blueprint.tex triviality:sylow (2) — coefficient compatibility for the inflation push
theorem uSideQuotConj_coeff :
    coeffInf (discreteModel (Rep.res (U : Subgroup G).subtype A))
          (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))
        ≫ (uSideConjCoeffIso A U σ).hom
      = (TopRep.resFunctor ((QuotientTopGroup.mk
              (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G)) :
            ↥(U : Subgroup G) →ₜ* _) : ↥(U : Subgroup G) →* _)).map
          (uSideQuotConjCoeffIso A U σ V).hom
        ≫ resSquareCoeff (uSideQuotConjContinuousMulEquiv U σ V)
            (uSideConjContinuousMulEquiv U σ)
            (QuotientTopGroup.mk
              (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G)))
            (QuotientTopGroup.mk
              (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G)))
            (uSideQuotConj_contDesc U σ V) _
        ≫ (TopRep.resFunctor ((contHom (uSideConjContinuousMulEquiv U σ) :
              ↥(U : Subgroup G) →ₜ* ↥(U : Subgroup G)) :
            ↥(U : Subgroup G) →* ↥(U : Subgroup G))).map
          (coeffInf (discreteModel (Rep.res (U : Subgroup G).subtype A))
            (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))) := by
  ext x
  rfl

/-- **The descended (finite-quotient) transport** `Hⁿ_cont(↥U/(V∩U), A^W) → …`
transported by `φ̄`/`ē`, viewed through `forgetTopModuleCat k`.  This is the object
connecting the intrinsic (infinite-group) transport `uSideIntrinsicConj` to the
finite layer.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `(continuousCohomology k _ n).obj X` →
`continuousCohomology n X`, `fixedRepTop` → `relInvariantsFunctor`.) -/
-- blueprint.tex triviality:sylow (2) — the transport over the finite quotient ↥U/(V∩U)
noncomputable def uSideLayerQuotConj :
    (forgetTopModuleCat k).obj
        (continuousCohomology n
          ((TopRep.relInvariantsFunctor k
              (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))).obj
            (discreteModel (Rep.res (U : Subgroup G).subtype A)))) ⟶
      (forgetTopModuleCat k).obj
        (continuousCohomology n
          ((TopRep.relInvariantsFunctor k
              (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(U : Subgroup G))).obj
            (discreteModel (Rep.res (U : Subgroup G).subtype A)))) :=
  (forgetTopModuleCat k).map
    (continuousCohomologyTransport (uSideQuotConjContinuousMulEquiv U σ V) n
      (uSideQuotConjCoeffIso A U σ V)).hom

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The inflation-push lemma** (PART 2): the forgotten continuous inflation from
the layer `↥U/(V∩U)` pushes the descended transport `uSideLayerQuotConj` to the
intrinsic transport `uSideIntrinsicConj` over `↥U`.  This is the first of the two
mathematical halves of `uSideLayerCocone_leg_intrinsicConj`; it follows from
`continuousInf_comp_continuousCohomologyTransport` by `(forgetTopModuleCat k).map`.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `continuousInf` takes the `TopRep`
coefficient `discreteModel (res A)`.) -/
-- blueprint.tex triviality:sylow (2) — inflation push of the descended conjugation
theorem uSideLayerQuotConj_inflation_push :
    (forgetTopModuleCat k).map
        (continuousInf (discreteModel (Rep.res (U : Subgroup G).subtype A)) n
          (restrictionONS (↑U : Subgroup G) V.obj.unop))
      ≫ uSideIntrinsicConj A U n σ
      = uSideLayerQuotConj A U n σ V
        ≫ (forgetTopModuleCat k).map
            (continuousInf (discreteModel (Rep.res (U : Subgroup G).subtype A)) n
              (restrictionONS (↑U : Subgroup G) V.obj.unop)) := by
  have h := continuousInf_comp_continuousCohomologyTransport
    (Rep.res (U : Subgroup G).subtype A) n (restrictionONS (↑U : Subgroup G) V.obj.unop)
    (uSideConjContinuousMulEquiv U σ) (uSideQuotConjContinuousMulEquiv U σ V)
    (uSideQuotConj_contDesc U σ V) (uSideConjCoeffIso A U σ) (uSideQuotConjCoeffIso A U σ V)
    (uSideQuotConj_coeff A U σ V)
  rw [uSideIntrinsicConj, uSideLayerQuotConj, ← Functor.map_comp, ← Functor.map_comp, h]

end Descended

/-! ### Composition helpers for `uSideLayerQuotConj_ordinary`

Generic statements, kept out of the consumer proofs: at concrete coefficients, elaborating the
`MonoidHom.id`/`ContinuousMonoidHom.id` instances of `map_comp` costs a heartbeat-budget `whnf`
(measured: `(deterministic) timeout at whnf` inline), while over free variables it is immediate. -/

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- A coefficient map followed by a group-pullback, on ordinary group cohomology, is one
group-pullback: `functor.map a ≫ map g b = map g (res g a ≫ b)`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — composing coefficient and group legs
private theorem groupCohomology_functor_map_comp_map {Q : Type u} [Group Q]
    {M N C : Rep.{u, u, u} k Q} (g : Q →* Q) (a : M ⟶ N) (b : Rep.res g N ⟶ C) (n : ℕ) :
    (groupCohomology.functor k Q n).map a ≫ groupCohomology.map g b n
      = groupCohomology.map g ((Rep.resFunctor g).map a ≫ b) n :=
  (groupCohomology.map_comp (A := M) (MonoidHom.id Q) g a b n).symm.trans
    (groupCohomology.map_congr (MonoidHom.id_comp g) rfl n)

omit [DiscreteTopology k] in
/-- Two coefficient maps around a group-pullback, on continuous cohomology, are one
group-pullback. -/
-- blueprint.tex sec:profinite-cohom — composing coefficient and group legs (continuous)
private theorem continuousCohomology_map_id_comp_map_comp_map_id {Q : Type u} [Group Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] {X Y Z W : TopRep.{u} k Q} (ψ : Q →ₜ* Q)
    (a : X ⟶ Y) (b : TopRep.res ψ Y ⟶ Z) (c : Z ⟶ W) (n : ℕ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id Q) a n
        ≫ ContinuousCohomology.map ψ b n
        ≫ ContinuousCohomology.map (ContinuousMonoidHom.id Q) c n
      = ContinuousCohomology.map ψ ((TopRep.resFunctor (ψ : Q →* Q)).map a ≫ b ≫ c) n := by
  rw [← ContinuousCohomology.map_comp (X := Y) ψ (ContinuousMonoidHom.id Q) b c n,
    ← ContinuousCohomology.map_comp (X := X) (ContinuousMonoidHom.id Q) _ a _ n]
  exact ContinuousCohomology.map_congr (ContinuousMonoidHom.ext fun _ => rfl) rfl n

omit [DiscreteTopology k] in
/-- The transport along `ψ` is the single group-pullback along `ψ.symm` with coefficient
`res ψ.symm e ≫ roundTrip` (the defining unfolding of `continuousCohomologyTransport`). -/
-- blueprint.tex sec:profinite-cohom (transport of Hⁿ_cont along a group + coefficient iso)
private theorem continuousCohomologyTransport_hom_eq_map {R : Type u} [Group R]
    [TopologicalSpace R] [IsTopologicalGroup R] (ψ : R ≃ₜ* R) (n : ℕ)
    {A' B' : TopRep.{u} k R} (e' : A' ≅ TopRep.res ((contHom ψ : R →ₜ* R) : R →* R) B') :
    (continuousCohomologyTransport ψ n e').hom =
      ContinuousCohomology.map (contHom ψ.symm)
        ((TopRep.resFunctor ((contHom ψ.symm : R →ₜ* R) : R →* R)).map e'.hom ≫
          (continuousCohomologyResRoundTrip ψ B').hom) n := by
  rw [continuousCohomologyTransport, Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
    continuousCohomologyCochainsTransport]

section FiniteQuotientMatch

variable (σ : G) (V : LayerInfResIndexCat U)

/-- The compact space instance on `↥U`: `↑U` is a closed subgroup of the compact
`G` (`OpenNormalSubgroup.isClosed_coe`), hence compact. -/
instance instCompactCoeU : CompactSpace ↥(↑U : Subgroup G) :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact (OpenNormalSubgroup.isClosed_coe U))

/-- The finite layer quotient `↥U/(V∩U)` is finite (`V∩U` open in the compact
`↥U`). -/
instance instFiniteQuotLayer : Finite (↥(↑U : Subgroup G) ⧸
    (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(↑U : Subgroup G))) :=
  Subgroup.quotient_finite_of_isOpen _
    (restrictionONS (↑U : Subgroup G) V.obj.unop).isOpen'

/-- The ordinary `Rep`-level fixed-point coefficient `A^{V∩U}` over the finite
quotient `↥U/(V∩U)`, the ordinary avatar of `fixedRepTop … = discreteModel (…)`
appearing in `uSideLayerQuotConj`. -/
-- blueprint.tex triviality:sylow (2) — ordinary coefficient A^{V∩U} over ↥U/(V∩U)
noncomputable abbrev descFixedRep : Rep k (↥(↑U : Subgroup G) ⧸
    (restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(↑U : Subgroup G))) :=
  Rep.quotientToInvariants (Rep.res (↑U : Subgroup G).subtype A)
    ((restrictionONS (↑U : Subgroup G) V.obj.unop : Subgroup ↥(↑U : Subgroup G)))

/-- The **ordinary coefficient morphism** `a ↦ σ · a` on `A^{V∩U}` viewed as a
`Rep`-morphism `A^{V∩U} ⟶ (res φ̄) A^{V∩U}` — the ordinary avatar of the
descended coefficient iso `uSideQuotConjCoeffIso`.  Its `discreteModel` is that
iso's forward map (`rfl`), which is what lets the group-cohomology group-hom
naturality `finiteGroupCohomologyNatIso` reduce the transport's coefficient leg
to an ordinary `groupCohomology`-functor map.

`@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of the known linear map
`uSideQuotConjCoeffLinearEquiv`, the intertwining being a `Prop`. -/
-- blueprint.tex triviality:sylow (2) — ordinary descended coefficient leg on A^{V∩U}
@[implicit_reducible]
noncomputable def ordEbar :
    descFixedRep A U V ⟶
      Rep.res (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.toMonoidHom
        (descFixedRep A U V) :=
  Rep.ofHom ⟨(uSideQuotConjCoeffLinearEquiv A U σ V).toLinearMap, fun g => by
    induction g using QuotientGroup.induction_on with
    | _ u =>
    ext x
    simp only [LinearMap.comp_apply]
    change A.ρ σ (A.ρ ((u : ↥(U : Subgroup G)) : G) x.val)
      = A.ρ (σ * ((u : ↥(U : Subgroup G)) : G) * σ⁻¹) (A.ρ σ x.val)
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    group⟩

/-- **The ordinary avatar of `uSideLayerQuotConj`** on ordinary group cohomology
`Hⁿ(↥U/(V∩U), A^{V∩U})`: the descended σ-conjugation transport, expressed with
ordinary `groupCohomology.map`/`groupCohomology.functor` (conjugation by `⟦σ⟧`
via `φ̄.symm` and the coefficient leg `ordEbar`), obtained from the continuous
transport by canceling the finite continuous↔ordinary comparison isos
`finiteGroupCohomologyIso`.  See `uSideLayerQuotConj_ordinary`. -/
-- blueprint.tex triviality:sylow (2) — ordinary form of the descended transport
noncomputable def uSideLayerQuotConjOrd :
    groupCohomology (descFixedRep A U V) n ⟶ groupCohomology (descFixedRep A U V) n :=
  (groupCohomology.functor k _ n).map (ordEbar A U σ V) ≫
    groupCohomology.map (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.symm.toMonoidHom
      (continuousCohomologyResRoundTripRep (uSideQuotConjContinuousMulEquiv U σ V)
        (descFixedRep A U V)) n

omit [TotallyDisconnectedSpace G] in
/-- **The descended transport is the `finiteGroupCohomologyIso`-conjugate of its
ordinary avatar** `uSideLayerQuotConjOrd`, read through the coefficient identification
`relInvariantsDiscreteModelIso` of the finite layer `A^{V∩U}` with the discrete model of
`descFixedRep A U V`.  The transport is a single group-pullback along `φ̄.symm`
(`continuousCohomologyTransport`), the ordinary avatar is one `groupCohomology.map` along the
same hom, and `finiteGroupCohomologyIso_groupHom_naturality` intertwines the two.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: at `port-source` the finite layer
`fixedRepTop (res A) (V∩U)` *was* `discreteModel (descFixedRep A U V)` definitionally; on the
`TopRep` API it is `(relInvariantsFunctor k (V∩U)).obj (discreteModel (res A))`, a different
subtype of `A`, so the identification `relInvariantsDiscreteModelIso` — identity on underlying
vectors — appears on both ends, as for `hSideCoeffIso` and `contLayerIso`.) -/
-- blueprint.tex triviality:sylow (2) — forgotten descended transport = fgc-conjugated ordinary
theorem uSideLayerQuotConj_ordinary :
    uSideLayerQuotConj A U n σ V
      = ((forgetTopModuleCat k).mapIso ((ContinuousCohomology.functor k _ n).mapIso
            (relInvariantsDiscreteModelIso (Rep.res (↑U : Subgroup G).subtype A)
              (restrictionONS (↑U : Subgroup G) V.obj.unop :
                Subgroup ↥(↑U : Subgroup G))))).hom
        ≫ (finiteGroupCohomologyIso (descFixedRep A U V) n).hom
        ≫ uSideLayerQuotConjOrd A U n σ V
        ≫ (finiteGroupCohomologyIso (descFixedRep A U V) n).inv
        ≫ ((forgetTopModuleCat k).mapIso ((ContinuousCohomology.functor k _ n).mapIso
            (relInvariantsDiscreteModelIso (Rep.res (↑U : Subgroup G).subtype A)
              (restrictionONS (↑U : Subgroup G) V.obj.unop :
                Subgroup ↥(↑U : Subgroup G))))).inv := by
  -- The ordinary avatar as a single `groupCohomology.map` along `φ̄.symm`.
  have hOrd : uSideLayerQuotConjOrd A U n σ V
      = groupCohomology.map (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.symm.toMonoidHom
          ((Rep.resFunctor
              (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.symm.toMonoidHom).map
              (ordEbar A U σ V)
            ≫ continuousCohomologyResRoundTripRep (uSideQuotConjContinuousMulEquiv U σ V)
                (descFixedRep A U V)) n := by
    rw [uSideLayerQuotConjOrd]
    exact groupCohomology_functor_map_comp_map _ _ _ _
  -- The finite comparison iso intertwines it with the continuous group-pullback.
  have hnat := finiteGroupCohomologyIso_groupHom_naturality (descFixedRep A U V)
    (descFixedRep A U V) (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.symm.toMonoidHom
    (map_continuous (uSideQuotConjContinuousMulEquiv U σ V).symm)
    (discreteModelResMap _
      ((Rep.resFunctor
          (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.symm.toMonoidHom).map
          (ordEbar A U σ V)
        ≫ continuousCohomologyResRoundTripRep (uSideQuotConjContinuousMulEquiv U σ V)
            (descFixedRep A U V)))
    ((Rep.resFunctor
        (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.symm.toMonoidHom).map
        (ordEbar A U σ V)
      ≫ continuousCohomologyResRoundTripRep (uSideQuotConjContinuousMulEquiv U σ V)
          (descFixedRep A U V)) (fun _ => rfl) n
  rw [hOrd, ← reassoc_of% hnat, Iso.hom_inv_id_assoc, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.mapIso_hom, Functor.mapIso_inv, ContinuousCohomology.functor_map,
    ContinuousCohomology.functor_map, ← Functor.map_comp, ← Functor.map_comp,
    continuousCohomology_map_id_comp_map_comp_map_id, uSideLayerQuotConj,
    continuousCohomologyTransport_hom_eq_map]
  exact congrArg _ (ContinuousCohomology.map_congr (ContinuousMonoidHom.ext fun _ => rfl)
    (by ext x; rfl) n)

omit [TopologicalSpace k] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The ordinary-cohomology finite-quotient square** (`triviality-…-1-1-1-1-3-1`):
the ordinary layer transport `layerTransportMap` intertwines the ordinary
descended σ-conjugation `uSideLayerQuotConjOrd` on `↥U/(V∩U)` with the per-layer
ordinary conjugation `TateCohomology.conjEndo` (conjugation by `⟦σ⟧` on the layer
subgroup `UV/V = (layerHom ↑U V).range ⊆ G⧸V`).  This is the purely
ordinary-group-cohomology heart of the finite-quotient match, obtained after the
continuous↔ordinary reduction `uSideLayerQuotConj_ordinary`; it is a naturality
square of `groupCohomology.map` under the layer identification. -/
-- blueprint.tex triviality:sylow (2) — layerTransportMap intertwines the ordinary conjugations
-- Length (81 lines, half of them comments): necessary — three independent steps (fold the
-- ordinary avatar into one `groupCohomology.map`, the group-theoretic conjugation identity
-- `hHom`, the coefficient comparison).  Step 1 is the extracted
-- `groupCohomology_functor_map_comp_map`; `hHom` is a single-use identity about this layer's
-- quotient maps, not a general lemma.  Not circular: it uses only Foundations' `conj` API.
theorem uSideLayerQuotConj_ordinary_square :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI := layerHom_range_normal U V.obj.unop
    layerTransportMap A (↑U : Subgroup G) V.obj.unop n ≫ uSideLayerQuotConjOrd A U n σ V
      = TateCohomology.conjEndo (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))
          ((layerHom (↑U : Subgroup G) V.obj.unop).range)
          (σ : G ⧸ (V.obj.unop : Subgroup G)) n
        ≫ layerTransportMap A (↑U : Subgroup G) V.obj.unop n := by
  have hVnorm : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have hKnorm := layerHom_range_normal U V.obj.unop
  -- Abbreviations reused below.
  set K := (layerHom (↑U : Subgroup G) V.obj.unop).range with hKdef
  set sbar : G ⧸ (V.obj.unop : Subgroup G) := (σ : G ⧸ (V.obj.unop : Subgroup G)) with hsbardef
  set f_L := (layerGroupEquiv (↑U : Subgroup G) V.obj.unop).toMonoidHom with hfLdef
  set f_b := (uSideQuotConjContinuousMulEquiv U σ V).toMulEquiv.symm.toMonoidHom with hfbdef
  -- Step 1: fold `uSideLayerQuotConjOrd` to a single `groupCohomology.map`.
  have hOrd : uSideLayerQuotConjOrd A U n σ V
      = groupCohomology.map f_b
          ((Rep.resFunctor f_b).map (ordEbar A U σ V)
            ≫ continuousCohomologyResRoundTripRep (uSideQuotConjContinuousMulEquiv U σ V)
                (descFixedRep A U V)) n := by
    rw [uSideLayerQuotConjOrd]
    exact groupCohomology_functor_map_comp_map _ _ _ _
  -- Step 2: the layer iso intertwines the descended conjugation `f_b` with
  -- conjugation by `⟦σ⟧` on the layer subgroup `K`.
  have hHom : f_L.comp f_b
      = ((TateCohomology.conjHom K sbar).comp
            (Subgroup.inclusion (TateCohomology.conjSubgroup_eq_self K sbar).symm.le)).comp
          f_L := by
    -- Pure group theory: on `⟦u⟧` both sides equal `⟦σ⁻¹uσ⟧` inside the layer
    -- subgroup `K = (layerHom ↑U V).range ⊆ G⧸V`.  We test equality inside `K`
    -- via `Subtype.ext`, so everything lives in `G ⧸ V` where the coercion path
    -- is uniform (resolving the `restrictionONS`/`subgroupOf` transparency
    -- mismatch); both coerced sides reduce to `⟦σ⁻¹ (u:G) σ⟧`.
    have : (V.obj.unop : Subgroup G).Normal := hVnorm
    refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with
    | _ u =>
    -- Realign the two (definitionally equal) quotient domains by rewriting both
    -- composite applications to direct applications via `MonoidHom.comp_apply`
    -- (which is `rfl`); this fixes the `restrictionONS`/`subgroupOf` transparency
    -- mismatch that blocks `rw`/`simp` on the composites.
    change f_L (f_b (QuotientGroup.mk u))
      = (TateCohomology.conjHom K sbar)
          (Subgroup.inclusion (TateCohomology.conjSubgroup_eq_self K sbar).symm.le
            (f_L (QuotientGroup.mk u)))
    apply Subtype.ext
    -- LHS coerced into `G ⧸ V`: `f_L (f_b ⟦u⟧) = ⟨⟦σ⁻¹ u σ⟧, _⟩`, read through the API lemmas
    -- `uSideQuotConjContinuousMulEquiv_symm_mk` (`f_b`) and `layerGroupEquiv_mk` (`f_L`, via `hL`).
    have hL : ∀ u' : ↥(↑U : Subgroup G),
        ((layerGroupEquiv (↑U : Subgroup G) V.obj.unop (QuotientGroup.mk u') : K) :
          G ⧸ (V.obj.unop : Subgroup G)) = layerHom (↑U : Subgroup G) V.obj.unop u' :=
      fun u' => congrArg Subtype.val (layerGroupEquiv_mk _ _ u')
    rw [hfLdef, hfbdef, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
      uSideQuotConjContinuousMulEquiv_symm_mk, hL]
    -- RHS coerced into `G ⧸ V`: `sbar⁻¹ · (f_L ⟦u⟧ : G⧸V) · sbar`, and `f_L ⟦u⟧` coe is `⟦u⟧`.
    rw [TateCohomology.coe_conjHom_apply, Subgroup.coe_inclusion, hL, layerHom_apply,
      layerHom_apply, uSideConjContinuousMulEquiv_symm_apply, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, hsbardef]
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  -- Step 3: assemble both sides into a single `groupCohomology.map` and compare.
  rw [hOrd]
  simp only [layerTransportMap, TateCohomology.conjEndo]
  rw [← TateCohomology.map_inclusion_eqToHom
        (TateCohomology.conjSubgroup_eq_self K sbar).symm
        (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) n]
  simp only [TateCohomology.conj, ← groupCohomology.map_comp]
  rw [groupCohomology.congr hHom (fun f φ => groupCohomology.map f φ n)]
  congr 1
  -- Coefficient-morphism equality: both underlying maps are `a ↦ σ·a` on `A^{V∩U}`
  -- (fixed-submodule inclusion `transportCoeff` ∘ `ordEbar`/round-trip vs
  -- `conjCoeff` ∘ `transportCoeff`), transported along `hHom` (`res_transport`).
  rw [TateCohomology.res_transport hHom]
  ext a
  simp only [TateCohomology.conjCoeff, ordEbar, transportCoeff,
    continuousCohomologyResRoundTripRep, uSideQuotConjCoeffLinearEquiv,
    LinearMap.intertwiningMap_of_isIntertwiningMap, Rep.hom_comp, Rep.hom_ofHom,
    Representation.IntertwiningMap.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
    Representation.IntertwiningMap.coe_toLinearMap]
  -- Both `eqToHom`s act as the identity on carriers; the remaining underlying maps
  -- (`transportCoeff` = fixed-submodule inclusion, `ordEbar`/`conjCoeff` = `a ↦ σ·a`,
  -- round-trip = `id`) then agree definitionally on the fixed vector `a`.
  -- The `erw` stays: the outer `Rep.Hom.hom` of the round-trip composite has source
  -- `Rep.of (… subgroupOf …)` while the `≫` inside has source `res f_b (descFixedRep A U V)`
  -- (the `restrictionONS`/`subgroupOf` mismatch), so `rw [Rep.hom_comp]` and
  -- `simp only [Rep.hom_comp]` find no instance of the pattern; a terminal `rfl` would only
  -- hide that unfolding at default transparency.
  rw [TateCohomology.hom_eqToHom_res_apply]
  erw [Representation.IntertwiningMap.comp_apply]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The H-side coefficient identification `hSideCoeffIso` at the layer `V` of the `↥U`-side
system is the inverse of the coefficient identification of `uSideLayerQuotConj_ordinary`
(both are `relInvariantsDiscreteModelIso` at the layer `V ∩ U`, through continuous cohomology
and the forgetful functor). -/
-- blueprint.tex triviality:sylow (2) — the H-side coefficient identification at the layer V ∩ U
theorem hSideCoeffIso_uSideLayer :
    hSideCoeffIso A (↑U : Subgroup G) (OpenNormalSubgroup.isClosed_coe U) n V.obj
      = ((forgetTopModuleCat k).mapIso ((ContinuousCohomology.functor k _ n).mapIso
            (relInvariantsDiscreteModelIso (Rep.res (↑U : Subgroup G).subtype A)
              (restrictionONS (↑U : Subgroup G) V.obj.unop :
                Subgroup ↥(↑U : Subgroup G))))).symm :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The finite-quotient match** (deliverable of
`triviality-…-1-1-1-1-3`): at the finite quotient `↥U/(V∩U)` the continuous layer
transport `L = continuousLayerTransportMap A ↑U V n ≫ hSideCoeffIso …`
(`= (layerTransportNatTrans A ↑U hHc n).app V.obj`) intertwines the descended
quotient transport `uSideLayerQuotConj` with the per-layer continuous conjugation
`uSideLayerConjEndo`.  Both `L` and `uSideLayerConjEndo` are already
`finiteGroupCohomologyIso`-conjugated ordinary maps; `uSideLayerQuotConj_ordinary`
puts the third factor in the same form, so all the comparison isos cancel and the
identity reduces to the ordinary-cohomology square
`uSideLayerQuotConj_ordinary_square`.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: the codomain of
`continuousLayerTransportMap` is the discrete model of `A^{V∩U}`, the domain of
`uSideLayerQuotConj` the finite layer `(relInvariantsFunctor k (V∩U)).obj (discreteModel (res A))`;
at `port-source` they coincided, here the identification `hSideCoeffIso` sits between them, as in
`continuousLayerTransportMap_naturality`.) -/
-- blueprint.tex triviality:sylow (2) — finite-quotient match L ∘ quotConj = conjEndo ∘ L
theorem uSideLayerQuotConj_layerTransport_match :
    continuousLayerTransportMap A (↑U : Subgroup G) V.obj.unop n
        ≫ (hSideCoeffIso A (↑U : Subgroup G) (OpenNormalSubgroup.isClosed_coe U) n V.obj).hom
        ≫ uSideLayerQuotConj A U n σ V
      = uSideLayerConjEndo A U n σ V.obj.unop
        ≫ continuousLayerTransportMap A (↑U : Subgroup G) V.obj.unop n
        ≫ (hSideCoeffIso A (↑U : Subgroup G) (OpenNormalSubgroup.isClosed_coe U) n V.obj).hom := by
  rw [uSideLayerQuotConj_ordinary, hSideCoeffIso_uSideLayer, Iso.symm_hom, Iso.inv_hom_id_assoc,
    continuousLayerTransportMap, uSideLayerConjEndo]
  have hsq := uSideLayerQuotConj_ordinary_square A U n σ V
  have hNeq : (finiteGroupCohomologyIso (descFixedRep A U V) n)
      = finiteGroupCohomologyIso (Rep.quotientToInvariants (Rep.res (↑U : Subgroup G).subtype A)
          ((V.obj.unop : Subgroup G).subgroupOf (↑U : Subgroup G))) n := rfl
  rw [hNeq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hsq]

end FiniteQuotientMatch

/-- **Per-layer form of the bridge** (the mathematical heart, single layer, no
colimit assembly): through the canonical inflation cocone leg
`colimit.ι (uSideLayerSystem …) V.obj ≫ (uSideLayerColimitIso …).hom` from the
layer value `Hⁿ_cont(UV/V, A^V)` into `Hⁿ_cont(↥U, res A)`, the intrinsic
continuous σ-conjugation `uSideIntrinsicConj A U n σ` over `↥U` corresponds to the
per-layer conjugation `uSideLayerConjEndo A U n σ V.obj.unop`.  This is the
remaining obligation after the colimit bookkeeping of the full bridge is
discharged; the full bridge follows from it by `colimit.hom_ext`,
`Functor.Final.ι_colimitIso_hom` and `ι_colimMap`. -/
-- blueprint.tex triviality:sylow (2) — per-layer apex-leg ↔ intrinsic conjugation
theorem uSideLayerCocone_leg_intrinsicConj (hA : IsDiscrete A) (σ : G)
    (V : LayerInfResIndexCat U) :
    (colimit.ι (uSideLayerSystem A (↑U : Subgroup G) n) V.obj
        ≫ (uSideLayerColimitIso A (↑U : Subgroup G) hA
            (OpenNormalSubgroup.isClosed_coe U) n).hom)
      ≫ uSideIntrinsicConj A U n σ
      = uSideLayerConjEndo A U n σ V.obj.unop
        ≫ (colimit.ι (uSideLayerSystem A (↑U : Subgroup G) n) V.obj
            ≫ (uSideLayerColimitIso A (↑U : Subgroup G) hA
                (OpenNormalSubgroup.isClosed_coe U) n).hom) := by
  -- Step 1: rewrite the cocone leg `L_V = colimit.ι ≫ apexIso.hom` on both sides
  -- as `L ≫ forget(continuousInf …)`, where `L = layerTransportNatTrans.app V.obj`
  -- is the continuous layer transport followed by the H-side coefficient identification.
  rw [colimit_ι_comp_uSideLayerColimitIso_hom,
    uSideLayerCocone_ι_app_eq_forget_continuousInf, layerTransportNatTrans_app]
  simp only [Category.assoc]
  -- Step 2: combine the inflation-push lemma (child …-1-2) with the
  -- finite-quotient match (child …-1-3).
  rw [uSideLayerQuotConj_inflation_push A U n σ V,
    reassoc_of% (uSideLayerQuotConj_layerTransport_match A U n σ V)]

/-- **Bridge lemma** (deliverable (2)): the `↥U`-side reindexed apex iso
`uSideLayerInfResColimIso A n U hA` intertwines the apex conjugation
`colimMap (uSideColimConjNatTrans A U n σ)` with the intrinsic conjugation
`uSideIntrinsicConj A U n σ`, for every `σ : G`. -/
-- blueprint.tex triviality:sylow (2) — apex conjugation ↔ intrinsic conjugation
theorem uSideLayerInfResColimIso_intrinsicConj (hA : IsDiscrete A) (σ : G) :
    (uSideLayerInfResColimIso A n U hA).hom ≫ uSideIntrinsicConj A U n σ
      = colimMap (uSideColimConjNatTrans A U n σ)
        ≫ (uSideLayerInfResColimIso A n U hA).hom := by
  refine colimit.hom_ext (fun V => ?_)
  -- Per-layer cocone leg through the apex iso.
  have hleg : colimit.ι ((layerInfResIndex U).ι ⋙ uSideLayerSystem A (↑U : Subgroup G) n) V
        ≫ (uSideLayerInfResColimIso A n U hA).hom
      = colimit.ι (uSideLayerSystem A (↑U : Subgroup G) n) V.obj
        ≫ (uSideLayerColimitIso A (↑U : Subgroup G) hA
            (OpenNormalSubgroup.isClosed_coe U) n).hom := by
    simp only [uSideLayerInfResColimIso, Iso.trans_hom]
    rw [← Category.assoc, Functor.Final.ι_colimitIso_hom]
    rfl
  conv_lhs => rw [← Category.assoc, hleg]
  conv_rhs => rw [← Category.assoc, ι_colimMap, Category.assoc, hleg]
  -- Both sides are now the per-layer cocone-leg statement
  -- (`uSideColimConjNatTrans_app` = `uSideLayerConjEndo`, definitionally).
  exact uSideLayerCocone_leg_intrinsicConj A U n hA σ V

end IntrinsicConj

end ContinuousCohomology
