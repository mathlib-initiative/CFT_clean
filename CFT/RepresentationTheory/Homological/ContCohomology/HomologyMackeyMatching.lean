/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.DoubleCosetMatching


/-!
# Homology-level Mackey norm/restriction matching: definitions + coinvariants base degree

This module opens the general-`n` homology-level Mackey norm/transfer-restriction
compatibility program (parent task `…-3-2-2-1`).  It provides:

* the two **homology-level Mackey sides** on `A.V` that the compatibility equates —
  the sum over `rightCosets (corLayerSubgroup K U)` of the `G⧸U`-norm terms
  (`normSumCorLayer`) and the sum over `rightCosets K` of the `U'`-norms of the
  restrictions (`restrictNormSumK`, with `U' = U.subgroupOf K`,
  `C = Rep.res K.subtype A`); and

* the **base-degree (coinvariants / `H₀`-level) matching** of those two sides,
  i.e. their equality modulo the augmentation submodule `augIC`
  (`normSumCorLayer_sub_restrictNormSumK_mem_augIC`), packaged as an honest equality
  in the coinvariants quotient `A.V ⧸ augIC` (`mackeyBase_match`).

The hard combinatorics — the per-double-coset matching `perCoset_match` of
`DoubleCosetMatching.lean` — is already proven.  This file merely *sums* it over the
outer index `c : rightCosets (corLayerSubgroup K U)` and reassembles the resulting
refined-block sum over `rightCosets K` via `corLayerRefine` (the fibered sum
`Fintype.sum_fiberwise`) and the double-coset relabelling `corLayerRightCosetEquiv`.

Faithfulness note (see grandparent task `…-3-2-2` notes, ROUTE CORRECTION 3 and the
refutation child `…-3-2-1-2-1-2`): the `∑_U`-vs-`∑_{U'}` matching is **false** at the
`Rep`/module level; it holds only modulo the augmentation submodule `augIC` (i.e. after
passing to the coinvariants `A.V ⧸ augIC`).  The statements here therefore encode the
matching exactly as `perCoset_match` states it — modulo `augIC` — and never as a raw
`Rep`-level equality.
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so the statements below stay
-- defeq-interchangeable with the `Fintype.ofFinite _` spelling.
noncomputable local instance instFintypeOfFiniteHomologyMackeyMatching (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (K U : Subgroup G) [U.Normal] [Finite ↥K] [Finite ↥U]

/-- **Corestriction-layer norm side** (the `G⧸U`-norm side of the Mackey compatibility).
The sum over the double cosets `rightCosets (corLayerSubgroup K U)` of the `G⧸U`-norm
`normEndo A U` transported by the transversal representative `gcLift = corLayerLiftToG`.
This is the outer (`∑_U`) side of the base-degree matching. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — G⧸U-norm Mackey side (∑ over KU/U cosets)
noncomputable def normSumCorLayer (x : A.V) : A.V :=
  ∑ c : rightCosets (corLayerSubgroup K U), A.ρ (gcLift K U c) (normEndo A U x)

/-- **Restriction-norm side** (the `U'`-norm-of-restriction side of the Mackey
compatibility, `U' = U.subgroupOf K`, `C = Rep.res K.subtype A`).  The sum over the
`K`-right-cosets `rightCosets K` of the `U'`-norm `normEndo C U'` of the restriction
`A.ρ (q.out) x`.  This is the inner (`∑_{U'}`) side of the base-degree matching. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — U'-norm-of-restriction Mackey side
noncomputable def restrictNormSumK (x : A.V) : A.V :=
  ∑ q : rightCosets K,
    normEndo (Rep.res K.subtype A) (U.subgroupOf K) (A.ρ (Quotient.out q) x)

omit [Finite ↥U] in
/-- **Reassembly of the refined blocks.**  Summing the `refinedBlock`s over the double
cosets `c : rightCosets (corLayerSubgroup K U)` recovers exactly the restriction-norm
side `restrictNormSumK`: the outer index `c` relabels to `rightCosets (K ⊔ U)` via the
double-coset bijection `corLayerRightCosetEquiv`, and the fibered blocks over each
`(K ⊔ U)`-coset reassemble to the full sum over `rightCosets K` via `corLayerRefine`. -/
-- blueprint.tex foundations:tate-cor-res — ∑_c refinedBlock = ∑_{K\G} U'-norm restriction
theorem sum_refinedBlock_eq_restrictNormSumK (x : A.V) :
    (∑ c : rightCosets (corLayerSubgroup K U), refinedBlock A K U c x)
      = restrictNormSumK A K U x := by
  classical
  -- Relabel the outer double-coset index `c` to `rightCosets (K ⊔ U)` via the bijection.
  set f : rightCosets K → A.V := fun q =>
    normEndo (Rep.res K.subtype A) (U.subgroupOf K) (A.ρ (Quotient.out q) x) with hf
  have hstep :
      (∑ c : rightCosets (corLayerSubgroup K U), refinedBlock A K U c x)
        = ∑ d : rightCosets (K ⊔ U),
            ∑ q : { q : rightCosets K // corLayerRefine K U q = d }, f (q : rightCosets K) := by
    rw [← Equiv.sum_comp (corLayerRightCosetEquiv K U)
      (fun d : rightCosets (K ⊔ U) =>
        ∑ q : { q : rightCosets K // corLayerRefine K U q = d }, f (q : rightCosets K))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [refinedBlock]
    convert rfl
  rw [hstep, restrictNormSumK]
  -- Reassemble the fibered blocks over `corLayerRefine` into the full `rightCosets K` sum.
  exact Fintype.sum_fiberwise (corLayerRefine K U) f

/-- **Base-degree (coinvariants / `H₀`-level) Mackey matching, membership form.**

The two homology-level Mackey sides agree modulo the augmentation submodule `augIC`:
`normSumCorLayer x - restrictNormSumK x ∈ augIC`.  This is precisely the summed form of
the per-double-coset matching `perCoset_match`, with the refined blocks reassembled by
`sum_refinedBlock_eq_restrictNormSumK`.  It is the `H₀`/coinvariants base statement of
the general-`n` Mackey compatibility, and encodes the `∑_U`-vs-`∑_{U'}` matching exactly
as `perCoset_match` states it (modulo `augIC`; a raw `Rep`-level equality is false). -/
-- blueprint.tex profinite-cohom:functor-limit (b) — base-degree Mackey matching mod augIC
theorem normSumCorLayer_sub_restrictNormSumK_mem_augIC (x : A.V) :
    normSumCorLayer A K U x - restrictNormSumK A K U x ∈ augIC A K U := by
  -- Sum the per-double-coset matching over `c`, then reassemble the RHS.
  have hsum :
      (∑ c : rightCosets (corLayerSubgroup K U),
          (A.ρ (gcLift K U c) (normEndo A U x) - refinedBlock A K U c x)) ∈ augIC A K U :=
    Submodule.sum_mem _ fun c _ => perCoset_match A K U c x
  rw [Finset.sum_sub_distrib] at hsum
  rw [normSumCorLayer, ← sum_refinedBlock_eq_restrictNormSumK A K U x]
  exact hsum

/-- **Base-degree Mackey matching, coinvariants-quotient form.**

In the coinvariants quotient `A.V ⧸ augIC`, the two homology-level Mackey sides are
equal.  This is the honest `H₀`-level equality packaging of
`normSumCorLayer_sub_restrictNormSumK_mem_augIC`: restriction of the `G⧸U`-norm agrees
with the `U'`-norm of the restriction after passing to coinvariants (mod `augIC`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) — base-degree Mackey matching (H₀ equality)
theorem mackeyBase_match (x : A.V) :
    (augIC A K U).mkQ (normSumCorLayer A K U x)
      = (augIC A K U).mkQ (restrictNormSumK A K U x) := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact normSumCorLayer_sub_restrictNormSumK_mem_augIC A K U x

omit [Finite G] [Finite ↥K] [Finite ↥U] in
/-- **Bridge lemma: coinvariants `(A^{U∩K})_{K⧸U'}` ↪ `A.V ⧸ augIC`.**

The coefficient inclusion `A^{U∩K} = (Rep.quotientToInvariants C U').V ↪ A.V`
(`Submodule.subtype`,
`C := Rep.res K.subtype A`, `U' := U.subgroupOf K`) descends to an *injection* of the
coinvariants `(Rep.quotientToInvariants C U')_{K⧸U'} = A^{U∩K} ⧸ Coinvariants.ker` into
`A.V ⧸ augIC`.
Equivalently, for two `(U∩K)`-invariant vectors `w₁ w₂`, their coinvariant classes agree
iff their images in `A.V ⧸ augIC` agree.  This holds *by construction* of `augIC` as the
image `(Coinvariants.ker (Rep.quotientToInvariants C U').ρ).map (Submodule.subtype _)` (`augIC`,
`DoubleCosetMatching.lean`) together with injectivity of the coefficient inclusion.

This is the exact identification the base-degree homology bridge transports the
module-level matching `mackeyBase_match` through: `mackeyBase_match` lives in `A.V ⧸ augIC`,
while the base group homology `H₀(K⧸U', C^{U'}) = (coinvariantsFunctor k (K⧸U')).obj
(Rep.quotientToInvariants C U')` (via `groupHomology.H0Iso`) is the coinvariants side; this iff
turns an
equality on one into an equality on the other. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — coinvariants ↪ A.V ⧸ augIC bridge
theorem coinvMk_eq_iff_mkQ_augIC
    (w₁ w₂ : (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V) :
    Representation.Coinvariants.mk
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ w₁
      = Representation.Coinvariants.mk
          (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ w₂
    ↔ (augIC A K U).mkQ (w₁ : A.V) = (augIC A K U).mkQ (w₂ : A.V) := by
  rw [Representation.Coinvariants.mk_eq_iff, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, augIC]
  constructor
  · intro h
    rw [Submodule.mem_map]
    refine ⟨w₁ - w₂, h, ?_⟩
    rw [map_sub, Submodule.subtype_apply, Submodule.subtype_apply]
  · intro h
    rw [Submodule.mem_map] at h
    obtain ⟨v, hv, hveq⟩ := h
    have hveq' : v = w₁ - w₂ := by
      apply Subtype.coe_injective
      rw [Submodule.subtype_apply] at hveq
      simp only [AddSubgroupClass.coe_sub]
      exact hveq
    rwa [hveq'] at hv

end ContinuousCohomology
