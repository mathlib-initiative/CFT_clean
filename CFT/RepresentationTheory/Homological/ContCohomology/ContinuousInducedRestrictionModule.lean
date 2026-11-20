/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShift

public import CFT.RepresentationTheory.Homological.ContCohomology.ProfiniteQuotientSection


/-!
# The discrete `H`-module `B_H = C(G ⧸ H, A)` for the restriction-stability clause

This module supplies the discrete `H`-module `B_H` of the **stability clause** of
`blueprint.tex foundations:ind-acyclic` in the CONTINUOUS profinite model: for a
profinite group `G`, a discrete `G`-module `A` and a closed subgroup `H`, the
restricted continuous coinduced module `Rep.res H.subtype (contInd A)` is again a
continuous coinduced (over `H`) module, with coefficient module `B_H`.

## Main definitions / results

* `ContinuousCohomology.restIndCoeff A H : Rep k H` — the discrete `H`-module
  `B_H` on the `k`-module `C(G ⧸ H, A)` of continuous maps from the (profinite)
  coset space to the discrete module `A`, with the **pointwise** `H`-action
  `(h · f)(q) = A.ρ (h : G) (f q)`.
  -- blueprint.tex foundations:ind / foundations:ind-acyclic

* `ContinuousCohomology.isDiscrete_restIndCoeff` — `IsDiscrete (restIndCoeff A H)`.

* `ContinuousCohomology.quotientProdHomeomorph'` — the *right-handed* product
  splitting `H × (G ⧸ H) ≃ₜ G`, `(h, q) ↦ (h : G) * (contSection q)⁻¹`, for which
  **left** translation by `H` fixes the coset coordinate. This is the splitting
  that makes the currying iso of `-4-2-1-3` intertwine the restricted coinduction
  action with the pointwise action on `B_H` (see the orientation note below).

## Orientation note (why the action is the *pointwise* `A.ρ` action)

`contInd A = C(G, A)` carries the coinduction action `(σ · x)(τ) = A.ρ σ (x (σ⁻¹ τ))`,
which uses **left** translation `τ ↦ σ⁻¹ τ`. Restricting to `H`, the target
`Rep.res H.subtype (contInd A)` is `C(G, A)` with `(h · x)(τ) = A.ρ (h:G) (x ((h:G)⁻¹ τ))`.
For the currying `C(G, A) ≅ C(H, C(G ⧸ H, A))` to intertwine this with a
*coinduction over `H`* action `(h · y)(h') = B_H.ρ h (y (h⁻¹ h'))` — i.e. so that
the right-hand side is **literally** `contInd B_H` and `-4-2-2`'s acyclicity
applies verbatim — the product splitting of `G` must put the `H`-factor on the
LEFT, so that left translation by `H` moves only the `H`-coordinate and fixes the
coset coordinate. That is exactly `quotientProdHomeomorph'` below, `(h, q) ↦
(h:G) * (contSection q)⁻¹` (contrast `ProfiniteQuotientSection.quotientProdHomeomorph`,
`(h, q) ↦ (contSection q) * (h:G)`, whose `H`-factor is on the RIGHT and for which
left translation instead permutes the cosets).

With that right-handed splitting the induced action on `C(G ⧸ H, A)` is the pure
pointwise action `(h · f)(q) = A.ρ (h:G) (f q)`: writing the currying as
`Φ(x)(h')(q) = x((h':G) * (contSection q)⁻¹)`, one has
`Φ(h · x)(h')(q) = A.ρ (h:G) (x ((h:G)⁻¹ (h':G) (contSection q)⁻¹))
                = A.ρ (h:G) (Φ(x)(h⁻¹ h')(q))`,
so equivariance against the coinduction action forces
`B_H.ρ h (f) (q) = A.ρ (h:G) (f q)`. Thus `H` acts trivially on the coset space
and through `A.ρ` (the `H`-part of the `G`-action) on the values, as the blueprint
`foundations:ind` remark dictates. The section enters only in the currying iso
(`-4-2-1-3`), not in `B_H`'s action.

-- blueprint.tex foundations:ind (twist iso `Ind^1_G(A|_1) ≅ Ind_G(A)`)
-- blueprint.tex foundations:ind-acyclic (stability clause)
-/

@[expose] public section

open CategoryTheory ContinuousMap
open scoped Topology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

section BModule

variable [CompactSpace G]

/-- The pointwise `H`-action on `C(G ⧸ H, A)` (blueprint `foundations:ind`):
`(h · f)(q) = A.ρ (h : G) (f q)`. `A` carries the discrete topology, so every
`A.ρ (h:G)` is continuous and the composite `q ↦ A.ρ (h:G) (f q)` is again a
continuous map on the profinite coset space `G ⧸ H`. Packaged as a local
`Representation` so `restIndCoeff` and `isDiscrete_restIndCoeff` share it. -/
-- blueprint.tex foundations:ind (restriction-stability coefficient action)
noncomputable def restIndCoeffRepr (A : Rep k G) (H : Subgroup G)
    [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] : Representation k H C(G ⧸ H, A) where
  toFun h :=
    { toFun := fun f =>
        ⟨fun q => A.ρ (h : G) (f q),
          (continuous_of_discreteTopology (f := A.ρ (h : G))).comp f.continuous⟩
      map_add' := fun f g => by ext q; simp
      map_smul' := fun c f => by ext q; simp }
  map_one' := by
    refine LinearMap.ext fun f => ?_
    ext q
    simp
  map_mul' h h' := by
    refine LinearMap.ext fun f => ?_
    ext q
    change A.ρ ((h * h' : H) : G) (f q) = A.ρ (h : G) (A.ρ (h' : G) (f q))
    rw [Subgroup.coe_mul, map_mul]
    rfl

omit [CompactSpace G] in
/-- The value of the pointwise action `restIndCoeffRepr` (API lemma: consumers rewrite with it
instead of unfolding `restIndCoeffRepr`). -/
theorem restIndCoeffRepr_apply (A : Rep k G) (H : Subgroup G)
    [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] (h : H) (f : C(G ⧸ H, A)) (q : G ⧸ H) :
    restIndCoeffRepr A H h f q = A.ρ (h : G) (f q) :=
  rfl

/-- **The discrete `H`-module `B_H = C(G ⧸ H, A)`** (blueprint `foundations:ind`,
stability clause of `foundations:ind-acyclic`): for a profinite group `G`, a
discrete `G`-module `A` and a (closed) subgroup `H`, the `k`-module `C(G ⧸ H, A)`
of continuous maps from the coset space to the discrete `A`, equipped with the
pointwise action `(h · f)(q) = A.ρ (h : G) (f q)`.

This is the coefficient module for which `Rep.res H.subtype (contInd A) ≅
contInd (restIndCoeff A H)` (assembled in `-4-2-1-3`); see the orientation note in
the module header for why the action is exactly this pointwise one.

`@[implicit_reducible]`: a transparent wrapper — `Rep.of (restIndCoeffRepr A H)` with the
discrete topology on `A` installed by `letI`, so consumers see the carrier `C(G ⧸ H, A)` and the
action `restIndCoeffRepr A H` without a transparency seam. -/
-- blueprint.tex foundations:ind-acyclic (restriction-stability coefficient module `B_H`)
@[implicit_reducible]
noncomputable def restIndCoeff (A : Rep k G) (H : Subgroup G) : Rep k H :=
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : IsTopologicalAddGroup A :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  haveI : ContinuousConstSMul k A := ⟨fun _ => continuous_of_discreteTopology⟩
  Rep.of (restIndCoeffRepr A H)

/-- **Discreteness of `B_H`** (blueprint `foundations:ind-acyclic`, stability
clause): for `G` compact profinite and a discrete `G`-module `A`, the coefficient
module `restIndCoeff A H = C(G ⧸ H, A)` is again a discrete `H`-module.

`H` acts pointwise via `A.ρ`, so the stabiliser of `f ∈ C(G ⧸ H, A)` is
`{h : H | ∀ q, A.ρ (h:G) (f q) = f q}`. Since `G ⧸ H` is compact and `A` is
discrete, `f` has finite range, so this stabiliser is the finite intersection over
`a ∈ range f` of the preimages under `H.subtype` of the (open, by `IsDiscrete A`)
value-stabilisers `{g | A.ρ g a = a}`, hence open. (Simpler than
`isDiscrete_contInd`: no uniform local constancy is needed, because `H` does not
translate the coset argument.) -/
-- blueprint.tex foundations:ind-acyclic (discreteness of the restriction-stability coefficient)
theorem isDiscrete_restIndCoeff {A : Rep k G} (hA : IsDiscrete A) (H : Subgroup G) :
    IsDiscrete (restIndCoeff A H) := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : IsTopologicalAddGroup A :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  have : ContinuousConstSMul k A := ⟨fun _ => continuous_of_discreteTopology⟩
  intro f
  -- Reinterpret `f : ↥(restIndCoeff A H)` as the continuous map it is.
  let fc : C(G ⧸ H, A) := f
  -- The (finite) range of `f`, over which the value-stabilisers are intersected.
  have hfin : (Set.range (fc : G ⧸ H → A)).Finite :=
    (isCompact_range fc.continuous).finite_of_discrete
  -- The stabiliser of `f` = finite intersection of preimages of value-stabilisers.
  have hset : {h : H | (restIndCoeff A H).ρ h f = f}
      = ⋂ a ∈ Set.range (fc : G ⧸ H → A),
          (Subtype.val ⁻¹' {g : G | A.ρ g a = a} : Set H) := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hh a ha
      obtain ⟨q, rfl⟩ := ha
      rw [← restIndCoeffRepr_apply]
      exact ContinuousMap.congr_fun hh q
    · intro hh
      apply ContinuousMap.ext
      intro q
      have hq := hh (fc q) ⟨q, rfl⟩
      rw [← restIndCoeffRepr_apply] at hq
      exact hq
  change IsOpen {h : H | (restIndCoeff A H).ρ h f = f}
  rw [hset]
  refine hfin.isOpen_biInter (fun a _ => ?_)
  exact continuous_subtypeVal.isOpen_preimage _ (hA a)

end BModule

section RightHandedSplitting

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [T2Space G] (H : Subgroup G)

/-- The **right-handed** product decomposition of `G` induced by the continuous
section, as an `Equiv`: `(h, q) ↦ (h : G) * (contSection q)⁻¹`, with inverse
`g ↦ (⟨g * contSection (mk g⁻¹), _⟩, mk g⁻¹)`. Here the `H`-factor sits on the
LEFT, so left translation by `H` fixes the coset coordinate — the orientation
needed for the restriction-stability currying (see module header). The first
component of the inverse lands in `H` because `mk (g⁻¹) = mk (contSection (mk g⁻¹))`
gives `g * contSection (mk g⁻¹) ∈ H`. -/
-- blueprint.tex foundations:ind-acyclic (right-handed product splitting H × (G ⧸ H) ≃ G)
noncomputable def quotientProdEquiv' (hH : IsClosed (H : Set G)) :
    H × (G ⧸ H) ≃ G where
  toFun p := (p.1 : G) * (contSection H hH p.2)⁻¹
  invFun g :=
    (⟨g * contSection H hH (QuotientGroup.mk g⁻¹), by
        have hmem := QuotientGroup.eq.mp (contSection_mk H hH (QuotientGroup.mk g⁻¹)).symm
        rwa [inv_inv] at hmem⟩,
      QuotientGroup.mk g⁻¹)
  left_inv := by
    rintro ⟨h, q⟩
    have key : (QuotientGroup.mk ((h : G) * (contSection H hH q)⁻¹)⁻¹ : G ⧸ H) = q := by
      rw [mul_inv_rev, inv_inv]
      exact (QuotientGroup.mk_mul_of_mem (contSection H hH q) (H.inv_mem h.property)).trans
        (contSection_mk H hH q)
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      simp only [key]
      rw [inv_mul_cancel_right]
    · exact key
  right_inv := by
    intro g
    simp only [mul_inv_cancel_right]

@[simp]
theorem quotientProdEquiv'_apply (hH : IsClosed (H : Set G)) (p : H × (G ⧸ H)) :
    quotientProdEquiv' H hH p = (p.1 : G) * (contSection H hH p.2)⁻¹ := rfl

/-- **Right-handed topological product splitting** `H × (G ⧸ H) ≃ₜ G`,
`(h, q) ↦ (h : G) * (contSection q)⁻¹`. A continuous bijection between compact
Hausdorff spaces, hence a homeomorphism. This is the splitting consumed by the
restriction-stability currying iso `-4-2-1-3`, for which left `H`-translation acts
only on the `H`-factor. -/
-- blueprint.tex foundations:ind-acyclic (right-handed product splitting H × (G ⧸ H) ≃ₜ G)
noncomputable def quotientProdHomeomorph' (hH : IsClosed (H : Set G)) :
    H × (G ⧸ H) ≃ₜ G := by
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  refine Continuous.homeoOfEquivCompactToT2 (f := quotientProdEquiv' H hH) ?_
  change Continuous fun p : H × (G ⧸ H) => (p.1 : G) * (contSection H hH p.2)⁻¹
  exact (continuous_subtypeVal.comp continuous_fst).mul
    (((map_continuous (contSection H hH)).comp continuous_snd).inv)

@[simp]
theorem quotientProdHomeomorph'_apply (hH : IsClosed (H : Set G)) (p : H × (G ⧸ H)) :
    quotientProdHomeomorph' H hH p = (p.1 : G) * (contSection H hH p.2)⁻¹ := rfl

end RightHandedSplitting

end ContinuousCohomology
