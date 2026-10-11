/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShift

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Part 7: the layer middle term `(contInd A)^V` is finite-coinduced, hence `U/V`-acyclic

For an open normal subgroup `V ≤ G` (each layer of the profinite dimension-shift
route) and a discrete `G`-module `A`, this module identifies the `V`-invariants of
the *continuous* coinduced module `contInd A = C(G, A)` with the **finite
coinduced module** of `A` over the quotient group `G ⧸ V`, and derives its
cohomological acyclicity for every subgroup of `G ⧸ V`.

## Main results

* `ContinuousCohomology.contIndFixedIso` — the `G ⧸ V`-representation iso
  `Rep.quotientToInvariants (contInd A) V ≅ Ind_{G⧸V}(A_triv)`, where `Ind_{G⧸V}(-)` is the
  project's finite (co)induced module `TateCohomology.ind` and `A_triv` is `A`
  with the trivial `G ⧸ V`-action on values.
  -- blueprint.tex foundations:ind / foundations:ind-acyclic (Prop. 1.10, quotient clause)

* `ContinuousCohomology.isInduced_fixedRep_contInd` — consequently
  `Rep.quotientToInvariants (contInd A) V` is *induced* over `G ⧸ V`.

* `ContinuousCohomology.isZero_groupCohomology_res_fixedRep_contInd` — the
  vanishing `Hᵖ(H, (contInd A)^V) = 0` for every subgroup `H ≤ G ⧸ V` and `p ≥ 1`,
  in particular `Hᵖ(U ⧸ V, (contInd A)^V) = 0` (the acyclic middle term of the
  layer invariants SES).
  -- blueprint.tex foundations:ind-acyclic (acyclicity of the coinduced module)

## Mechanism

An element `x ∈ (C(G, A))^V` is a continuous map that is left-`V`-equivariant
(`x(v τ) = A.ρ v (x τ)` for `v ∈ V`); it is therefore determined by its values on
coset representatives of `G ⧸ V`, and the comparison
`y ↦ (σ ↦ A.ρ σ (y σ̄))` gives a `G ⧸ V`-isomorphism `Map(G⧸V, A) ≅ (C(G, A))^V`.
The only extra ingredient over the full-function analogue
`TateCohomology.isInduced_quotientToInvariants_ind` is that the constructed map
`σ ↦ A.ρ σ (y σ̄)` is genuinely continuous: it is locally constant because
`G ⧸ V` is discrete (`V` open) and every value-stabiliser is open (`IsDiscrete A`).
Acyclicity is then Shapiro/coinduced acyclicity
(`TateCohomology.isZero_groupCohomology_res_of_isInduced`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousMap
open TateCohomology (ind IsInduced isZero_groupCohomology_res_of_isInduced)

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section LocallyConstant

/-- The comparison map `σ ↦ A.ρ σ (y σ̄)` underlying the layer identification is
**locally constant** (needs only topology on `G`, not on the discrete codomain
`A`): near `σ₀` the coset `σ̄` is constant (`G ⧸ V` discrete, `V` open) and the
value `A.ρ σ (y σ₀̄)` is constant on `σ₀ · stab (y σ₀̄)` (stabiliser open,
`IsDiscrete A`). -/
-- blueprint.tex foundations:ind (continuity/local constancy of the coinduced element)
lemma isLocallyConstant_rho_quot {A : Rep k G} (hA : IsDiscrete A) {V : Subgroup G}
    [DiscreteTopology (G ⧸ V)] (y : (G ⧸ V) → A) :
    IsLocallyConstant (fun σ : G => A.ρ σ (y (σ : G ⧸ V))) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ₀
  set a : A := y (σ₀ : G ⧸ V) with ha
  refine ⟨{σ : G | (σ : G ⧸ V) = (σ₀ : G ⧸ V)} ∩
      {σ : G | σ₀⁻¹ * σ ∈ {g : G | A.ρ g a = a}}, ?_, ?_, ?_⟩
  · refine IsOpen.inter ?_ ?_
    · have hpre : {σ : G | (σ : G ⧸ V) = (σ₀ : G ⧸ V)}
          = (QuotientGroup.mk (s := V)) ⁻¹' {(σ₀ : G ⧸ V)} := rfl
      rw [hpre]
      exact QuotientGroup.continuous_mk.isOpen_preimage _ (isOpen_discrete _)
    · exact (continuous_const.mul continuous_id).isOpen_preimage _ (hA a)
  · refine ⟨rfl, ?_⟩
    simp only [Set.mem_ofPred_eq, inv_mul_cancel, map_one, Module.End.one_apply]
  · rintro σ ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq] at h1 h2
    change A.ρ σ (y (σ : G ⧸ V)) = A.ρ σ₀ (y (σ₀ : G ⧸ V))
    rw [h1, ← ha]
    calc A.ρ σ a = A.ρ σ₀ (A.ρ (σ₀⁻¹ * σ) a) := by
            rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      _ = A.ρ σ₀ a := by rw [h2]

end LocallyConstant

section LayerIdentification

variable {A : Rep k G} (hA : IsDiscrete A) (V : Subgroup G) [V.Normal]
  (hVopen : IsOpen (V : Set G))

include hA hVopen

/-- **The layer middle term is finite-coinduced** (blueprint `foundations:ind`,
quotient clause of `foundations:ind-acyclic`): for an open normal `V ≤ G` and a
discrete `G`-module `A`, the `V`-invariants of the continuous coinduced module,
viewed as a `G ⧸ V`-representation, agree with the finite coinduced module
`Ind_{G⧸V}(A_triv)`.  Concretely `(C(G, A))^V ≅ Map(G⧸V, A)` as `G ⧸ V`-modules,
via `y ↦ (σ ↦ A.ρ σ (y σ̄))` with inverse `x ↦ (σ̄ ↦ σ⁻¹ · x σ)`.

This mirrors `TateCohomology.isInduced_quotientToInvariants_ind` for the full
function space, the extra ingredient being continuity of the comparison map
(`isLocallyConstant_rho_quot`). -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10, quotient clause; continuous model)
-- Length (≈ 95 lines): necessary — it builds an explicit linear equivalence and discharges five
-- independent obligations (continuity + `V`-invariance of the image, additivity/linearity,
-- injectivity, surjectivity with the `liftOn'` well-definedness, `G ⧸ V`-equivariance), each a
-- short coset computation. Extraction: the natural lemma, `toMap` as a standalone def, would have
-- to carry the discrete topology on `A` (installed by `letI`, `A` has no ambient topology) in its
-- statement, so it is kept local; the coset identities use Mathlib (`QuotientGroup.mk_mul`,
-- `QuotientGroup.eq_one_iff`). Strategy: the direct `Map(G⧸V, A) ≅ C(G, A)^V` comparison of the
-- blueprint, not circular (mirrors `isInduced_quotientToInvariants_ind`).
noncomputable def contIndFixedIso :
    Rep.quotientToInvariants (contInd A) V ≅ ind (Rep.trivial k (G ⧸ V) A) := by
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : IsTopologicalAddGroup A :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  haveI : ContinuousConstSMul k A := ⟨fun _ => continuous_of_discreteTopology⟩
  haveI : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology hVopen
  -- The comparison map `Map(G⧸V, A) → (C(G, A))^V`, `y ↦ (σ ↦ A.ρ σ (y σ̄))`.
  let toMap : ((G ⧸ V) → A) →ₗ[k]
      Representation.invariants ((contInd A).ρ.comp V.subtype) :=
    { toFun := fun y =>
        ⟨(⟨fun σ => A.ρ σ (y (σ : G ⧸ V)),
            (isLocallyConstant_rho_quot hA y).continuous⟩ : C(G, A)), by
          -- Post-bump (`respectTransparency`): `rw` no longer unifies the carrier
          -- `↑(contInd A)` with `C(G, A)` in the metavariable's type; let
          -- elaboration (against the goal) do it instead.
          refine (Representation.mem_invariants _ _).mpr ?_
          rintro ⟨g, hg⟩
          refine ContinuousMap.ext fun τ => ?_
          change A.ρ g (A.ρ (g⁻¹ * τ) (y ((g⁻¹ * τ : G) : G ⧸ V))) = A.ρ τ (y (τ : G ⧸ V))
          have hcoset : ((g⁻¹ * τ : G) : G ⧸ V) = (τ : G ⧸ V) := by
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (inv_mem hg), one_mul]
          rw [hcoset, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
      map_add' := fun y y' => by
        refine Subtype.ext (ContinuousMap.ext fun σ => ?_)
        change A.ρ σ ((y + y') (σ : G ⧸ V)) = A.ρ σ (y (σ : G ⧸ V)) + A.ρ σ (y' (σ : G ⧸ V))
        rw [Pi.add_apply, map_add]
      map_smul' := fun c y => by
        refine Subtype.ext (ContinuousMap.ext fun σ => ?_)
        change A.ρ σ ((c • y) (σ : G ⧸ V)) = c • A.ρ σ (y (σ : G ⧸ V))
        rw [Pi.smul_apply, map_smul] }
  -- Bijectivity of `toMap`.
  have hbij : Function.Bijective toMap := by
    constructor
    · intro y y' hyy
      funext q
      induction q using QuotientGroup.induction_on with
      | _ σ =>
        have hval := ContinuousMap.congr_fun
          (show ((toMap y).val : C(G, A)) = (toMap y').val from congrArg Subtype.val hyy) σ
        change A.ρ σ (y (σ : G ⧸ V)) = A.ρ σ (y' (σ : G ⧸ V)) at hval
        have h3 := congrArg (A.ρ σ⁻¹) hval
        simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply] using h3
    · intro x
      -- Bind the invariant element as an honest continuous map to unlock `DFunLike`.
      let xc : C(G, A) := x.val
      -- Left-`V`-equivariance of the invariant element: `xc(v τ) = A.ρ v (xc τ)`.
      have hxcinv : ∀ {v : G}, v ∈ V → ∀ τ : G, xc (v * τ) = A.ρ v (xc τ) := by
        intro v hv τ
        have hx : (contInd A).ρ v x.val = x.val := x.2 ⟨v, hv⟩
        have hev := ContinuousMap.congr_fun
          (show ((contInd A).ρ v x.val : C(G, A)) = xc from hx) (v * τ)
        change A.ρ v (xc (v⁻¹ * (v * τ))) = xc (v * τ) at hev
        rw [inv_mul_cancel_left] at hev
        exact hev.symm
      refine ⟨fun q => q.liftOn' (fun σ => A.ρ σ⁻¹ (xc σ)) ?_, ?_⟩
      · intro σ σ' hσσ'
        -- Well-definedness on cosets: `σ⁻¹σ' ∈ V`, use left-`V`-equivariance.
        have hrel : σ⁻¹ * σ' ∈ V := QuotientGroup.leftRel_apply.mp hσσ'
        have hconj : σ' * σ⁻¹ ∈ V := by
          have h1 := ‹V.Normal›.conj_mem _ hrel σ
          have heq : σ * (σ⁻¹ * σ') * σ⁻¹ = σ' * σ⁻¹ := by group
          rwa [heq] at h1
        have hval : xc σ' = A.ρ (σ' * σ⁻¹) (xc σ) := by
          have key := hxcinv hconj σ
          have h2 : σ' * σ⁻¹ * σ = σ' := by group
          rwa [h2] at key
        change A.ρ σ⁻¹ (xc σ) = A.ρ σ'⁻¹ (xc σ')
        rw [hval, ← Module.End.mul_apply, ← map_mul,
          show σ'⁻¹ * (σ' * σ⁻¹) = σ⁻¹ from by group]
      · apply Subtype.ext
        refine ContinuousMap.ext fun σ => ?_
        change A.ρ σ (A.ρ σ⁻¹ (xc σ)) = xc σ
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  -- Equivariance of the comparison equivalence (stated `Map(G⧸V,A) → (…)^V`).
  have he : ∀ q : G ⧸ V,
      (LinearEquiv.ofBijective toMap hbij) ∘ₗ
          (TateCohomology.indRep (Rep.trivial k (G ⧸ V) A) q) =
        (((contInd A).ρ.quotientToInvariants V) q) ∘ₗ
          (LinearEquiv.ofBijective toMap hbij) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ s =>
      refine LinearMap.ext fun y => ?_
      simp only [LinearMap.comp_apply]
      refine Subtype.ext (ContinuousMap.ext fun σ => ?_)
      have hcoset : ((s⁻¹ * σ : G) : G ⧸ V) = (s : G ⧸ V)⁻¹ * (σ : G ⧸ V) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change A.ρ σ ((TateCohomology.indRep (Rep.trivial k (G ⧸ V) A) (s : G ⧸ V) y)
            (σ : G ⧸ V))
          = A.ρ s (A.ρ (s⁻¹ * σ) (y ((s⁻¹ * σ : G) : G ⧸ V)))
      rw [TateCohomology.indRep_apply, Representation.trivial_apply, hcoset,
        ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  exact (Rep.mkIso
    (Representation.Equiv.mk (LinearEquiv.ofBijective toMap hbij) he)).symm

/-- The layer middle term `(contInd A)^V` is an **induced** `G ⧸ V`-module. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10, quotient clause)
theorem isInduced_fixedRep_contInd : IsInduced (Rep.quotientToInvariants (contInd A) V) :=
  ⟨Rep.trivial k (G ⧸ V) A, ⟨contIndFixedIso hA V hVopen⟩⟩

/-- **`U/V`-acyclicity of the layer middle term** (blueprint `foundations:ind-acyclic`):
`Hᵖ(H, (contInd A)^V) = 0` for every subgroup `H ≤ G ⧸ V` and every `p ≥ 1`.  In
particular, taking `H = U ⧸ V`, the middle term of the layer invariants SES is
`U/V`-acyclic.  Immediate from `isInduced_fixedRep_contInd` and coinduced
acyclicity (Shapiro). -/
-- blueprint.tex foundations:ind-acyclic (acyclicity of the coinduced module)
theorem isZero_groupCohomology_res_fixedRep_contInd
    (H : Subgroup (G ⧸ V)) (n : ℕ) :
    IsZero (groupCohomology (Rep.res H.subtype (Rep.quotientToInvariants (contInd A) V)) (n + 1)) :=
  isZero_groupCohomology_res_of_isInduced (isInduced_fixedRep_contInd hA V hVopen) H n

end LayerIdentification

end ContinuousCohomology
