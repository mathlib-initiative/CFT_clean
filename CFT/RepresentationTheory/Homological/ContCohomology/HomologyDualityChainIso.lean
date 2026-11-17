/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDualityTermIso

public import CFT.Algebra.Homology.HomologyIsoSc


/-!
# Part 7: chain-level homology-duality iso for the truncated Hom-complex

This module upgrades the *degree-wise* duality isomorphism `truncHomTermIso`
(`HomologyDualityTermIso.lean`) to a **chain-complex isomorphism**, faithful to
`blueprint.tex \label{profinite-cohom:homology-duality}` (used in the proof of
`\label{profinite-cohom:deflation-chain}`).

For a finite group `G` and `A : Rep k G`:

* `truncHomComplex A : ChainComplex (ModuleCat k) ℕ` (`Deflation.lean`) is the
  truncation `τ_{≤-2} Hom_G(X•, A)`, with term
  `truncHomTerm A n = Hom_G(negTerm k G (n+2), A)` and differential
  `truncHomD A n` (precomposition with `negDiff (n+2)`).
* `shiftedInhomogeneousChains A : ChainComplex (ModuleCat k) ℕ` is the
  degree-`(·+1)`-shifted truncation of `groupHomology.inhomogeneousChains A`:
  term `(inhomogeneousChains A).X (n+1)` and differential
  `inhomogeneousChains.d A (n+1)`.

The degree-wise iso `truncHomTermIso A n : truncHomTerm A n ≅
(inhomogeneousChains A).X (n+1)` intertwines the two differentials (the
transpose identity: `negDiff`, an insertion summed over `G`, is dual to the
deletion faces of the standard/bar complex).  Assembling this square gives the
chain iso

  `truncHomComplexIso A : truncHomComplex A ≅ shiftedInhomogeneousChains A`.

## Contents

* `ContinuousCohomology.shiftedInhomogeneousChains` — the shifted truncation
  of the inhomogeneous chain complex.
* `ContinuousCohomology.truncHomTermIso_comm` — the differential-compatibility
  square (transpose identity), proved via the combinatorial kernel
  `negD_partialProd_transpose`.
* `ContinuousCohomology.truncHomComplexIso` — the chain-complex isomorphism.

## Reuse

`truncHomTermIso` (`HomologyDualityTermIso.lean`), `truncHomComplex` /
`truncHomComplex_d` (`Deflation.lean`),
`groupHomology.inhomogeneousChains` and `inhomogeneousChains.d_comp_d` /
`inhomogeneousChains.d_def` (Mathlib GroupHomology `Basic`),
`HomologicalComplex.Hom.isoOfComponents` (Mathlib homological algebra).
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules. `private`: `HomologyRestrictionShapiroDesc` declares the same
-- name in the same namespace, and the two meet in
-- `HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPush`.
noncomputable local instance
    instFintypeOfFiniteLocal_RepresentationTheory_Homological_ContCohomology_HomologyDualityChainIso
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- The **degree-`(·+1)`-shifted truncation** of the inhomogeneous chain complex
`groupHomology.inhomogeneousChains A`: an ℕ-indexed chain complex with term
`(inhomogeneousChains A).X (n+1)` in degree `n` and differential
`inhomogeneousChains.d A (n+1) : X (n+2) ⟶ X (n+1)`.

This is the target of the chain-level homology-duality iso: its degree-`n` term
matches the degree-`n` term of `truncHomComplex A` under `truncHomTermIso`. -/
-- blueprint.tex profinite-cohom:homology-duality (the (·+1)-shifted truncation of the
-- inhomogeneous chain complex computing group homology)
noncomputable def shiftedInhomogeneousChains : ChainComplex (ModuleCat.{u} k) ℕ :=
  ChainComplex.of (fun n => (groupHomology.inhomogeneousChains A).X (n + 1))
    (fun n => groupHomology.inhomogeneousChains.d A (n + 1))
    (fun n => groupHomology.inhomogeneousChains.d_comp_d A (n + 1))

-- Transparent wrapper (`ChainComplex.of` of known terms/differentials): tagged so that the
-- degreewise `rfl`-style facts below are Mathlib-grade (PORT_STANDARD.md §3 rule 3).
attribute [implicit_reducible] shiftedInhomogeneousChains

omit [Finite G] in
@[simp]
theorem shiftedInhomogeneousChains_X (n : ℕ) :
    (shiftedInhomogeneousChains A).X n = (groupHomology.inhomogeneousChains A).X (n + 1) := rfl

omit [Finite G] in
theorem shiftedInhomogeneousChains_d (n : ℕ) :
    (shiftedInhomogeneousChains A).d (n + 1) n = groupHomology.inhomogeneousChains.d A (n + 1) := by
  simp [shiftedInhomogeneousChains]

open Classical in
/-- **Combinatorial transpose kernel** for `truncHomTermIso_comm`.  This is the
purely combinatorial (representation-theory-free) identity in the free `k`-module
`(Fin (n+3) → G) →₀ k` underlying the differential-compatibility square: the
inhomogeneous differential's first-face term (with the `Fin.tail` deletion and
the `(g 0)⁻¹` normalisation) plus its `Fin.contractNth` deletion terms match,
after the `Fin.partialProd` change of coordinates, the negative differential
`negD (n+2)` (insertion at each position summed over `G`) applied to the
generator `single (partialProd x) 1`.

The `p = 0` insertion term of `negD` matches the first-face term (via
`Fin.cons`/`partialProd_succ'`), and the `p = j+1` insertion terms match the
`contractNth` terms (via `Fin.partialProd_contractNth`). -/
-- blueprint.tex profinite-cohom:homology-duality (transpose kernel)
-- Long proof (~120 lines; PORT_STANDARD.md §3 rule 7). Necessary? Yes: the statement *is* a
-- combinatorial identity between two sums over `Gⁿ⁺²` — the `negD` insertion sum and the
-- `inhomogeneousChains.d` first-face/`contractNth` deletion sum — and the proof is one
-- `Finset.sum` bijection per face, each with its own `ite` bookkeeping; there is no shorter
-- route that does not simply hide the same case analysis. Lemma to extract? The reusable
-- combinatorial pieces are already separate (`monoidHom_partialProd`, `partialProd_injective`
-- below, and Mathlib's `Fin.partialProd_*`/`Fin.sum_univ_succ`); what remains is the
-- face-by-face matching, which is specific to this pair of differentials. Construction wrong?
-- No: `negD` (the complete/negative complex differential) and `inhomogeneousChains.d` are both
-- fixed upstream, and this lemma is exactly the transpose bridge between them, used once by
-- `truncHomTermIso_comm`. Strategy is not circular: nothing below is used to prove it.
private lemma negD_partialProd_transpose (n : ℕ) (x : Fin (n + 1) → G) :
    (∑ i : Fin (n + 2) → G,
        ((if (fun t => i t.succ) = x then
            MonoidAlgebra.single (fun t => (i 0)⁻¹ * Fin.partialProd i t) (1 : k) else 0)
          + ∑ j : Fin (n + 2),
              (-1 : k) ^ ((j : ℕ) + 1) •
                (if Fin.contractNth j (· * ·) i = x then
                  MonoidAlgebra.single (Fin.partialProd i) (1 : k) else 0)))
      = negD (n + 2) (MonoidAlgebra.single (Fin.partialProd x) (1 : k)) := by
  classical
  rw [negD_single, Finset.sum_add_distrib]
  simp only [one_mul]
  rw [Fin.sum_univ_succ]
  congr 1
  · -- First-face term matches the `p = 0` insertion term of `negD`.
    simp only [Fin.val_zero, pow_zero]
    have hfun : ∀ g : G,
        (fun t => g⁻¹ * Fin.partialProd (Fin.cons g x : Fin (n + 2) → G) t)
          = Fin.insertNth 0 g⁻¹ (Fin.partialProd x) := by
      intro g
      funext t
      rw [Fin.insertNth_zero']
      refine Fin.cases ?_ ?_ t
      · simp [Fin.partialProd_zero]
      · intro j
        rw [Fin.partialProd_succ', Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, ← mul_assoc,
          inv_mul_cancel, one_mul]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 2) => G)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_succ, Fin.cons_zero]
    have hcollapse : ∀ g : G,
        (∑ x' : Fin (n + 1) → G, if (fun t => x' t) = x then
            MonoidAlgebra.single
              (fun t => g⁻¹ * Fin.partialProd (Fin.cons g x' : Fin (n + 2) → G) t)
              (1 : k) else 0)
          = MonoidAlgebra.single (Fin.insertNth 0 g⁻¹ (Fin.partialProd x)) (1 : k) := by
      intro g
      rw [Finset.sum_ite_eq' Finset.univ x
        (fun x' => MonoidAlgebra.single
          (fun t => g⁻¹ * Fin.partialProd (Fin.cons g x' : Fin (n + 2) → G) t) (1 : k))]
      simp only [Finset.mem_univ, ite_true, hfun]
    simp only [hcollapse]
    exact Fintype.sum_bijective (Inv.inv) inv_bijective _ _ (fun g => rfl)
  · -- `contractNth` deletion terms match the `p = j.succ` insertion terms.
    have hinj : ∀ {m : ℕ}, Function.Injective
        (Fin.partialProd : (Fin m → G) → Fin (m + 1) → G) := by
      intro m a b hab
      funext i
      have h := congrArg (fun w : Fin (m + 1) → G => (w i.castSucc)⁻¹ * w i.succ) hab
      simpa [Fin.partialProd_right_inv] using h
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    have hRHS : (∑ τ : G, MonoidAlgebra.single
            (@Fin.insertNth _ (fun _ => G) j.succ τ (Fin.partialProd x))
            ((-1 : k) ^ (↑j.succ : ℕ)))
        = (-1 : k) ^ ((j : ℕ) + 1) •
            ∑ τ : G, MonoidAlgebra.single
              (@Fin.insertNth _ (fun _ => G) j.succ τ (Fin.partialProd x)) (1 : k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, Fin.val_succ]
    rw [hRHS]
    congr 1
    -- Per-`j` core identity, proved coordinatewise.
    ext w
    rw [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply]
    have hR2 : (∑ τ : G,
          (MonoidAlgebra.single (Fin.insertNth j.succ τ (Fin.partialProd x)) (1 : k)).coeff w)
        = (if (Fin.removeNth j.succ w : Fin (n + 2) → G) = Fin.partialProd x then (1 : k)
            else 0) := by
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hw : (Fin.removeNth j.succ w : Fin (n + 2) → G) = Fin.partialProd x
      · rw [ite_eq_left hw, Finset.sum_eq_single_of_mem (w j.succ) (Finset.mem_univ _)]
        · rw [ite_eq_left]
          rw [← hw, Fin.insertNth_self_removeNth]
        · intro τ _ hτ
          rw [ite_eq_right]
          intro hcon
          exact hτ (by rw [← hcon, Fin.insertNth_apply_same])
      · rw [ite_eq_right hw, Finset.sum_eq_zero]
        intro τ _
        rw [ite_eq_right]
        intro hcon
        exact hw (by rw [← hcon, Fin.removeNth_insertNth])
    have hL2 : (∑ i2 : Fin (n + 2) → G,
          ((if Fin.contractNth j (· * ·) i2 = x then
              MonoidAlgebra.single (Fin.partialProd i2) (1 : k) else 0).coeff w))
        = (if (Fin.removeNth j.succ w : Fin (n + 2) → G) = Fin.partialProd x then (1 : k)
            else 0) := by
      have hcontr : ∀ i2 : Fin (n + 2) → G,
          Fin.removeNth j.succ (Fin.partialProd i2)
            = Fin.partialProd (Fin.contractNth j (· * ·) i2) := by
        intro i2; funext t; rw [Fin.partialProd_contractNth]; rfl
      simp only [apply_ite (fun s : MonoidAlgebra k (Fin (n + 3) → G) => s.coeff w),
        MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases hw : (Fin.removeNth j.succ w : Fin (n + 2) → G) = Fin.partialProd x
      · rw [ite_eq_left hw]
        have hw0 : w 0 = 1 := by
          have h0 := congrFun hw 0
          rw [Fin.removeNth_apply, Fin.partialProd_zero,
            Fin.succAbove_of_castSucc_lt j.succ 0 (by simp [Fin.lt_def]),
            Fin.castSucc_zero] at h0
          exact h0
        set i2₀ : Fin (n + 2) → G := fun t => (w t.castSucc)⁻¹ * w t.succ with hi2
        have hpp : Fin.partialProd i2₀ = w := by
          have h := Fin.partialProd_left_inv w
          rw [hw0, one_smul] at h
          exact h
        have hcx : Fin.contractNth j (· * ·) i2₀ = x := by
          apply hinj
          rw [← hcontr, hpp]
          exact hw
        rw [Finset.sum_eq_single_of_mem i2₀ (Finset.mem_univ _)]
        · rw [ite_eq_left hcx, ite_eq_left hpp]
        · intro i2 _ hne
          by_cases hc : Fin.contractNth j (· * ·) i2 = x
          · rw [ite_eq_left hc, ite_eq_right]
            intro hp
            exact hne (hinj (hp.trans hpp.symm))
          · rw [ite_eq_right hc]
      · rw [ite_eq_right hw, Finset.sum_eq_zero]
        intro i2 _
        by_cases hc : Fin.contractNth j (· * ·) i2 = x
        · rw [ite_eq_left hc, ite_eq_right]
          intro hp
          exact hw (by rw [← hp, hcontr, hc])
        · rw [ite_eq_right hc]
    rw [hL2, hR2]

/-- **Differential compatibility (transpose identity).** Under the degree-wise
duality iso `truncHomTermIso`, the truncHom differential `truncHomD A n`
(precomposition with `negDiff (n+2)`) corresponds to the group-homology
differential `inhomogeneousChains.d A (n+1)`.

Mathematically this is the statement that `negDiff` — insertion of a coordinate
summed over all of `G`, with alternating signs — is the `k`-linear transpose of
the deletion face maps of the standard/bar complex underlying
`inhomogeneousChains.d`.

The proof is a combinatorial transpose computation: via `Rep.diagonalHomEquiv`
(and `Rep.hom_comm_apply`) both sides reduce to `f.hom` applied to the free
`k`-module identity `negD_partialProd_transpose`, which matches
`inhomogeneousChains.d_single` (first-face + `Fin.contractNth` deletions) with
`negD_single` (insertion at each position summed over `G`). -/
-- blueprint.tex profinite-cohom:homology-duality (differential-compatibility square:
-- negDiff is transpose to the deletion faces of inhomogeneousChains.d)
-- Long proof (~50 lines; rule 7). Necessary? Yes, but only just: after `ext f x` both sides
-- are transported through `Rep.diagonalHomEquiv`, and the two `have`s (`hR`, `hL`) are the
-- normal forms of the two composites. The combinatorial content was already extracted as
-- `negD_partialProd_transpose`, which this proof only applies. No construction problem, no
-- circularity (the helper is proved above, independently).
theorem truncHomTermIso_comm (n : ℕ) :
    (truncHomTermIso A (n + 1)).hom ≫ groupHomology.inhomogeneousChains.d A (n + 1)
      = truncHomD A n ≫ (truncHomTermIso A n).hom := by
  classical
  ext f x
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  -- RHS reduces to `f.hom` applied to `negD` of a single generator.
  have hR : ((ModuleCat.Hom.hom (truncHomTermIso A n).hom)
      ((ModuleCat.Hom.hom (truncHomD A n)) f)) x
      = f.hom (negD (n + 2) (MonoidAlgebra.single (Fin.partialProd x) (1 : k))) := by
    change truncHomTermLEquiv A n ((truncHomD A n).hom f) x = _
    rw [truncHomTermLEquiv_apply]
    change Rep.diagonalHomEquiv k G (n + 1) A ((truncHomD A n).hom f) x = _
    rw [diagonalHomEquiv_apply, truncHomD_hom_apply, Rep.hom_comp]
    rfl
  rw [hR]
  -- Value of the degree-wise iso on generators.
  set F := (ModuleCat.Hom.hom (truncHomTermIso A (n + 1)).hom) f with hFdef
  have hFval : ∀ y : Fin (n + 2) → G,
      F y = f.hom (MonoidAlgebra.single (Fin.partialProd y) (1 : k)) := by
    intro y
    rw [hFdef]
    change truncHomTermLEquiv A (n + 1) f y = _
    rw [truncHomTermLEquiv_apply, Finsupp.linearEquivFunOnFinite_symm_apply, diagonalHomEquiv_apply]
  rw [← Finsupp.univ_sum_single F, map_sum, Finsupp.finsetSum_apply]
  -- Per-generator reduction: each `d`-image, evaluated at `x`, is `f.hom` of a
  -- combinatorial `Finsupp`.
  have hL : ∀ i : Fin (n + 2) → G,
      ((ModuleCat.Hom.hom (groupHomology.inhomogeneousChains.d A (n + 1)))
          (Finsupp.single i (F i))) x
        = f.hom ((if (fun t => i t.succ) = x then
              MonoidAlgebra.single (fun t => (i 0)⁻¹ * Fin.partialProd i t) (1 : k) else 0)
            + ∑ j : Fin (n + 2),
                (-1 : k) ^ ((j : ℕ) + 1) •
                  (if Fin.contractNth j (· * ·) i = x then
                    MonoidAlgebra.single (Fin.partialProd i) (1 : k) else 0)) := by
    intro i
    rw [groupHomology.inhomogeneousChains.d_single, Finsupp.add_apply,
      Finsupp.finsetSum_apply, Finsupp.single_apply, map_add, map_sum]
    congr 1
    · rw [apply_ite f.hom, map_zero]
      by_cases h : (fun t => i t.succ) = x
      · rw [ite_eq_left h, ite_eq_left h, hFval i, ← Rep.hom_comm_apply]
        congr 1
        rw [Representation.ofMulAction_single]
        rfl
      · rw [ite_eq_right h, ite_eq_right h]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.smul_apply, Finsupp.single_apply, map_smul, apply_ite f.hom, map_zero]
      by_cases h : Fin.contractNth j (· * ·) i = x
      · rw [ite_eq_left h, ite_eq_left h, hFval i]
      · rw [ite_eq_right h, ite_eq_right h]
  rw [Finset.sum_congr rfl fun i _ => hL i, ← map_sum]
  exact congrArg _ (negD_partialProd_transpose n x)

/-- **Chain-level homology-duality isomorphism** (`profinite-cohom:homology-duality`):
the truncated Hom-complex `truncHomComplex A` is isomorphic, as a chain complex,
to the degree-`(·+1)`-shifted truncation of the inhomogeneous chain complex
computing group homology.

It is `truncHomTermIso` in each degree; commutativity with the differentials is
`truncHomTermIso_comm`. -/
-- blueprint.tex profinite-cohom:homology-duality (chain iso truncHomComplex A ≅
-- (·+1)-shifted truncation of inhomogeneousChains A)
noncomputable def truncHomComplexIso :
    truncHomComplex A ≅ shiftedInhomogeneousChains A :=
  HomologicalComplex.Hom.isoOfComponents (fun n => truncHomTermIso A n)
    (fun i j hij => by
      obtain rfl : j + 1 = i := hij
      rw [shiftedInhomogeneousChains_d, truncHomComplex_d]
      exact truncHomTermIso_comm A j)

-- Transparent wrapper (`isoOfComponents` of the known degreewise isos `truncHomTermIso`).
attribute [implicit_reducible] truncHomComplexIso

@[simp]
theorem truncHomComplexIso_hom_f (n : ℕ) :
    (truncHomComplexIso A).hom.f n = (truncHomTermIso A n).hom := rfl

@[simp]
theorem truncHomComplexIso_inv_f (n : ℕ) :
    (truncHomComplexIso A).inv.f n = (truncHomTermIso A n).inv := rfl

/-!
## Homology iso (`profinite-cohom:homology-duality`, part 3)

We now pass to homology.  The chain iso `truncHomComplexIso` gives, for free,
`(truncHomComplex A).homology n ≅ (shiftedInhomogeneousChains A).homology n`.  It
remains to identify the homology of the shifted complex with `groupHomology`.

**The `n = 0` boundary is genuinely different (not a mere shift).**
`shiftedInhomogeneousChains A` is a `ChainComplex ℕ` whose degree `0` is the
bottom: it has *no* outgoing differential there.  Hence
`(shiftedInhomogeneousChains A).homology 0 = X(1) / im (d A 1)`, whereas
`groupHomology A 1 = ker (d A 0 : X(1) → X(0)) / im (d A 1)`.  Since `d A 0 ≠ 0`
in general these differ, so *there is no iso `homology 0 ≅ groupHomology A 1`* —
the truncation `τ_{≤-2}` deliberately discards the boundary differential
`X(1) → X(0)`.

This matches the blueprint: `profinite-cohom:homology-duality` is invoked (in
`profinite-cohom:deflation` and `:deflation-chain`) only in degrees `i ≤ -2`,
i.e. for homology degree `-i-1 ≥ 1`.  We therefore state the iso in the honest
range, phrased over degree `n + 1 ≥ 1` of the shifted complex (equivalently
degree `n + 2 ≥ 2` of `inhomogeneousChains A`), where the two complexes share
the *same* three-term short complex
`X(n+3) → X(n+2) → X(n+1)` and the shift is exact.  The degree-`0`
(Tate/modified homology in degree `0`, `Ĥ_0 ≅ Ĥ^{-1}` of
`foundations:tate-def`) case is handled separately; see
`profinite-cohom-3-3-3-3-1-2-2-1`.
-/

/-- The degree-`n+1` short complex of `shiftedInhomogeneousChains A` coincides
with the degree-`n+2` short complex of `inhomogeneousChains A`.

Concretely both are `X(n+3) → X(n+2) → X(n+1)` with the same differentials
`d A (n+2)` and `d A (n+1)`: the shifted complex's terms and differentials at
these degrees are, by construction, those of `inhomogeneousChains A` shifted by
one, and the degrees `n + 1 ≥ 1` are away from the truncation boundary. -/
-- blueprint.tex profinite-cohom:homology-duality (shift is exact away from the
-- degree-0 boundary: the two truncations share a common three-term complex)
noncomputable def shiftedSc'Iso (n : ℕ) :
    (shiftedInhomogeneousChains A).sc' (n + 2) (n + 1) n ≅
      (groupHomology.inhomogeneousChains A).sc' (n + 3) (n + 2) (n + 1) := by
  -- The two short complexes are the same three-term complex
  -- `X(n+3) → X(n+2) → X(n+1)`: the objects agree definitionally, and the
  -- differentials agree after unfolding `ChainComplex.of` (`hf`, `hg`).
  have hf : ((shiftedInhomogeneousChains A).sc' (n + 2) (n + 1) n).f
      = ((groupHomology.inhomogeneousChains A).sc' (n + 3) (n + 2) (n + 1)).f := by
    simp only [HomologicalComplex.shortComplexFunctor'_obj_f]
    exact (shiftedInhomogeneousChains_d A (n + 1)).trans
      (groupHomology.inhomogeneousChains.d_def A (n + 2)).symm
  have hg : ((shiftedInhomogeneousChains A).sc' (n + 2) (n + 1) n).g
      = ((groupHomology.inhomogeneousChains A).sc' (n + 3) (n + 2) (n + 1)).g := by
    simp only [HomologicalComplex.shortComplexFunctor'_obj_g]
    exact (shiftedInhomogeneousChains_d A n).trans
      (groupHomology.inhomogeneousChains.d_def A (n + 1)).symm
  exact ShortComplex.isoMk
    (eqToIso (by simp only [HomologicalComplex.shortComplexFunctor'_obj_X₁,
      shiftedInhomogeneousChains_X]))
    (eqToIso (by simp only [HomologicalComplex.shortComplexFunctor'_obj_X₂,
      shiftedInhomogeneousChains_X]))
    (eqToIso (by simp only [HomologicalComplex.shortComplexFunctor'_obj_X₃,
      shiftedInhomogeneousChains_X]))
    (by
      simp only [eqToIso.hom]
      rw [eq_comm, comp_eqToHom_iff, Category.assoc, conj_eqToHom_iff_heq']
      exact heq_of_eq hf)
    (by
      simp only [eqToIso.hom]
      rw [eq_comm, comp_eqToHom_iff, Category.assoc, conj_eqToHom_iff_heq']
      exact heq_of_eq hg)

-- Transparent wrapper (`ShortComplex.isoMk` of three `eqToIso rfl` components: the two
-- short complexes are the same three-term complex): tagged so consumers need no defeq
-- marker to see through it (port standard rule 2).
attribute [implicit_reducible] shiftedSc'Iso

/-- Homology of the shifted complex is `groupHomology` shifted by one, in the
honest degree range `n + 1 ≥ 1` (equivalently `n + 2 ≥ 2` for `groupHomology`).

This is the exact degree shift away from the truncation boundary; see the module
note for why the `n = 0` instance would be false. -/
-- blueprint.tex profinite-cohom:homology-duality (homology of the shifted
-- truncation equals group homology shifted by one, for degrees ≥ 1)
noncomputable def shiftedHomologyIso (n : ℕ) :
    (shiftedInhomogeneousChains A).homology (n + 1) ≅ groupHomology A (n + 2) :=
  (shiftedInhomogeneousChains A).homologyIsoSc' (n + 2) (n + 1) n
      (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n)
    ≪≫ ShortComplex.homologyMapIso (shiftedSc'Iso A n)
    ≪≫ ((groupHomology.inhomogeneousChains A).homologyIsoSc' (n + 3) (n + 2) (n + 1)
        (ChainComplex.prev ℕ (n + 2)) (ChainComplex.next_nat_succ (n + 1))).symm

-- Transparent wrapper (iso composite of the two `homologyIsoSc'` relabels with
-- `homologyMapIso (shiftedSc'Iso A n)`): tagged so consumers need no defeq marker
-- to see through it (port standard rule 2).
attribute [implicit_reducible] shiftedHomologyIso

/-- **Homology-duality iso** (`profinite-cohom:homology-duality`, part 3):
the homology of the truncated Hom-complex `truncHomComplex A` is `groupHomology`
shifted by one, in the honest range of degrees `≥ 1`:

  `(truncHomComplex A).homology (n + 1) ≅ groupHomology A (n + 2)`.

It is the chain iso `truncHomComplexIso` on homology, composed with the exact
degree shift `shiftedHomologyIso`.

The statement is deliberately phrased over `n + 1 ≥ 1` rather than all `n`: the
naive `homology 0 ≅ groupHomology A 1` is *false* because the truncation
discards the boundary differential `X(1) → X(0)` (see the module note and
`profinite-cohom-3-3-3-3-1-2-2-1`). -/
-- blueprint.tex profinite-cohom:homology-duality (used for i ≤ -2, i.e. homology
-- degree -i-1 ≥ 1, in profinite-cohom:deflation / :deflation-chain)
noncomputable def truncHomHomologyToHomology (n : ℕ) :
    (truncHomComplex A).homology (n + 1) ≅ groupHomology A (n + 2) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.down ℕ) (n + 1)).mapIso
      (truncHomComplexIso A)
    ≪≫ shiftedHomologyIso A n

-- Transparent wrapper (iso composite: `homologyFunctor.mapIso (truncHomComplexIso A)`
-- followed by `shiftedHomologyIso A n`): tagged so consumers need no defeq marker to
-- see through it (port standard rule 2).
attribute [implicit_reducible] truncHomHomologyToHomology

/-- **Homology-duality bridge** (`profinite-cohom:homology-duality`, assembly):
for `n : ℕ`, in the honest range of homology degrees `n + 1 ≥ 1`, the homology of
the truncated Hom-complex is negative-degree Tate cohomology:

  `(truncHomComplex A).homology (n + 1) ≅ (tateCohomologyFunctor (-(n + 3))).obj A`.

It is `truncHomHomologyToHomology` (`homology (n+1) ≅ groupHomology A (n+2)`)
composed with the negative-Tate/homology identification
`tateNegIsoHomology A (-(n+3)) (n+2)` (`Ĥₙ₊₂ ≅ Θ^{-(n+3)}`), reversed.

Degrees are `≥ 1` because the naive `homology 0 ≅ Θ^{-2}` fails: the truncation
discards the boundary differential `X(1) → X(0)` (see
`truncHomHomologyToHomology` and `profinite-cohom-3-3-3-3-1-2-2-1`).  With
`m := n + 1 ≥ 1` this reads `(truncHomComplex A).homology m ≅ Θ^{-(m+2)}(G, A)`,
the parent bridge deliverable in its honest range. -/
-- blueprint.tex profinite-cohom:homology-duality (assembly; used for i ≤ -2 in
-- profinite-cohom:deflation / :deflation-chain, homology degree -i-1 ≥ 1)
noncomputable def truncHomHomologyIso (n : ℕ) :
    (truncHomComplex A).homology (n + 1) ≅ (tateCohomologyFunctor (-(n + 3) : ℤ)).obj A :=
  (truncHomHomologyToHomology A n).trans
    (tateNegIsoHomology A (-(n + 3) : ℤ) (n + 2) (by push_cast; ring)).symm

@[simp]
lemma truncHomHomologyIso_hom (n : ℕ) :
    (truncHomHomologyIso A n).hom
      = (truncHomHomologyToHomology A n).hom
        ≫ (tateNegIsoHomology A (-(n + 3) : ℤ) (n + 2) (by push_cast; ring)).inv :=
  rfl

@[simp]
lemma truncHomHomologyIso_inv (n : ℕ) :
    (truncHomHomologyIso A n).inv
      = (tateNegIsoHomology A (-(n + 3) : ℤ) (n + 2) (by push_cast; ring)).hom
        ≫ (truncHomHomologyToHomology A n).inv :=
  rfl

/-!
## Generic homology-transport helpers

Two category-theoretic helper lemmas used to discharge the homology-core
identification `truncHomToHomology_deflCochain_eq_deflationHomology`.  They are
completely general (no group theory), phrased for a `CategoryWithHomology`.
-/

open HomologicalComplex (homologyMap_comp_homologyIsoSc'_hom
  homologyMap_comp_homologyIsoSc'_hom_assoc homologyIsoSc'_inv_comp_homologyMap)

/-- The homology map of a short-complex morphism depends only on its middle
component `τ₂`. -/
private lemma shortComplex_homologyMap_eq_of_τ₂
    {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {S T : ShortComplex C} [S.HasHomology] [T.HasHomology] {φ ψ : S ⟶ T}
    (h : φ.τ₂ = ψ.τ₂) :
    ShortComplex.homologyMap φ = ShortComplex.homologyMap ψ := by
  have hc : ShortComplex.cyclesMap φ = ShortComplex.cyclesMap ψ := by
    rw [← cancel_mono T.iCycles, ShortComplex.cyclesMap_i, ShortComplex.cyclesMap_i, h]
  rw [← cancel_epi S.homologyπ, ShortComplex.homologyπ_naturality,
    ShortComplex.homologyπ_naturality, hc]

section DeflationChainAgreement

variable (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)] [Finite U]

/-- **Chain-level deflation on the shifted inhomogeneous chain complex**
(`\label{profinite-cohom:deflation-chain}`, deliverable (a) of
`profinite-cohom-3-3-3-3-3-1`).

The chain-level deflation cochain map `deflCochain A U` on the truncated
Hom-complexes is transported across the chain iso `truncHomComplexIso` (on source
and target) to a chain map on the shifted inhomogeneous chain complexes:

  `deflShifted A U : shiftedInhomogeneousChains A ⟶`
  `  shiftedInhomogeneousChains (Rep.quotientToInvariants A U)`.

By construction it is conjugate to `deflCochain A U` (see
`truncHomComplexIso_hom_deflShifted`), and degreewise (in degree `n+1`) it is the
deflation on inhomogeneous chains `coinf ≫ (N_U)_*` (see `deflShifted_f_eq`). -/
-- blueprint.tex profinite-cohom:deflation-chain (chain-level deflation on
-- shiftedInhomogeneousChains, transported from deflCochain)
noncomputable def deflShifted :
    shiftedInhomogeneousChains A ⟶ shiftedInhomogeneousChains (Rep.quotientToInvariants A U) :=
  (truncHomComplexIso A).inv ≫ deflCochain A U
    ≫ (truncHomComplexIso (Rep.quotientToInvariants A U)).hom

-- Transparent wrapper (three-factor composite of known chain maps/isos).
attribute [implicit_reducible] deflShifted

omit [Finite ↥U] in
/-- **Chain-agreement lemma** for `deflShifted` (`profinite-cohom:deflation-chain`):
conjugating `deflShifted A U` back by `truncHomComplexIso` recovers `deflCochain A U`,
i.e. the transport square
`(truncHomComplexIso A).hom ≫ deflShifted A U = deflCochain A U ≫ (truncHomComplexIso _).hom`
commutes definitionally. -/
-- blueprint.tex profinite-cohom:deflation-chain (deflShifted is conjugate to deflCochain)
theorem truncHomComplexIso_hom_deflShifted :
    (truncHomComplexIso A).hom ≫ deflShifted A U
      = deflCochain A U ≫ (truncHomComplexIso (Rep.quotientToInvariants A U)).hom := by
  simp only [deflShifted, Iso.hom_inv_id_assoc]

-- `deflCoeff A U` and `deflCoeff_hom_apply` are the canonical single source of
-- truth in `Deflation.lean` (upstream, imported transitively via
-- `HomologyDualityTermIso`); reused here rather than redefined.

omit [Finite G] in
/-- A monoid hom commutes with `Fin.partialProd`:
`φ (partialProd f i) = partialProd (φ ∘ f) i`.  Combinatorial helper for
`deflShifted_f_eq` (`profinite-cohom:deflation-chain`): the coordinatewise quotient
`π = mk'ᵤ ∘ (·)` intertwines `partialProd` on `Gⁱ` and on `(G/U)ⁱ`. -/
private theorem monoidHom_partialProd {H : Type u} [Group H] (φ : G →* H) {m : ℕ}
    (f : Fin m → G) (i : Fin (m + 1)) :
    φ (Fin.partialProd f i) = Fin.partialProd (fun j => φ (f j)) i := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih => rw [Fin.partialProd_succ, map_mul, ih, Fin.partialProd_succ]

/-- `Fin.partialProd` is injective on tuples valued in a group.  Combinatorial
helper for `deflShifted_f_eq` (`profinite-cohom:deflation-chain`). -/
private theorem partialProd_injective {H : Type*} [Group H] {m : ℕ} :
    Function.Injective (Fin.partialProd : (Fin m → H) → Fin (m + 1) → H) := by
  intro a b hab
  funext i
  have h := congrArg (fun w : Fin (m + 1) → H => (w i.castSucc)⁻¹ * w i.succ) hab
  simpa [Fin.partialProd_right_inv] using h
/-- **Degreewise identification of `deflShifted` with `coinf ≫ (N_U)_*`**
(`profinite-cohom:deflation-chain`, deliverable (a) of
`profinite-cohom-3-3-3-3-3-1`).  In degree `n+1`,
`(shiftedInhomogeneousChains A).X (n+1) = (inhomogeneousChains A).X (n+2)`, and
the transported chain-level deflation `deflShifted A U` acts as the degreewise
chain map underlying coinflation along `G → G/U`, `A → A_U`
(`groupHomology.chainsMap (mk' U) (toCoinvariantsMkQ)`) followed by the
coefficient norm `N_U : A_U → A^U` (`coeffNorm`) — packaged as the single chain
map `groupHomology.chainsMap (mk' U) (deflCoeff A U)`, sending
`single x a ↦ single (mk ∘ x) (N_U a)`. -/
-- blueprint.tex profinite-cohom:deflation-chain (deflShifted = coinf ≫ (N_U)_* degreewise)
-- Long proof (~140 lines; rule 7). Necessary? Yes: the claim is a generator-level equality of
-- two chain maps whose sides are built from four different carriers (`truncHomTermLEquiv`,
-- `deflHomDeg`, `Finsupp.single`, the `A^U` coercion), so the proof must (i) transport a
-- generator through the term iso, (ii) evaluate the deflation coefficient-wise, (iii) match the
-- two `ite`s on `πx = z`. Lemma to extract? The two genuinely general facts were extracted and
-- are proved above — `monoidHom_partialProd` and `partialProd_injective`; the rest is the
-- single unavoidable computation (`hL`, `hR`, `hRcoe`) that identifies the transported map with
-- `chainsMap (mk' U) (deflCoeff A U)`. Construction wrong? No: `deflShifted` is the (tagged)
-- transparent conjugate of `deflCochain`, and this lemma is its intended API. Strategy is not
-- circular: it is proved from the helpers above and consumed by the short-complex lemma below.
theorem deflShifted_f_eq (m : ℕ) :
    (deflShifted A U).f m
      = (groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U)).f (m + 1) := by
  classical
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun a => ?_
  -- Abbreviation for the coordinatewise quotient tuple `π ∘ x`.
  set πx : Fin (m + 1) → G ⧸ U := fun j => (QuotientGroup.mk (x j) : G ⧸ U) with hπx
  have hxπ : (QuotientGroup.mk' U) ∘ x = πx := by funext j; simp [hπx]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  -- Move both sides to the categorical application form, then reduce.
  change (deflShifted A U).f m (Finsupp.single x a)
      = (groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U)).f (m + 1)
          (Finsupp.single x a)
  rw [groupHomology.chainsMap_f_single, hxπ]
  -- The LHS is definitionally the conjugated `deflHomDeg`.
  have hL : (deflShifted A U).f m (Finsupp.single x a)
      = truncHomTermLEquiv (Rep.quotientToInvariants A U) m
          (deflHomDeg A U (m + 2)
            ((truncHomTermLEquiv A m).symm (Finsupp.single x a))) := rfl
  rw [hL]
  apply Finsupp.ext
  intro z
  apply Subtype.ext
  rw [Finsupp.single_apply]
  have hRcoe : (↑(if πx = z then (deflCoeff A U).hom a
        else (0 : (Rep.quotientToInvariants A U).V)) : A.V)
      = if πx = z then normEndo A U a else 0 := by
    by_cases hz : πx = z
    · rw [ite_eq_left hz, ite_eq_left hz]; exact deflCoeff_hom_apply A U a
    · rw [ite_eq_right hz, ite_eq_right hz]; rfl
  rw [hRcoe]
  rw [truncHomTermLEquiv_apply, Finsupp.linearEquivFunOnFinite_symm_apply,
    diagonalHomEquiv_apply, deflHomDeg_apply]
  rw [show (alphaCompMor A U (m + 2)
        ((truncHomTermLEquiv A m).symm (Finsupp.single x a))).hom
          (MonoidAlgebra.single (Fin.partialProd z) (1 : k))
      = (alphaCompMor A U (m + 2)
          ((truncHomTermLEquiv A m).symm (Finsupp.single x a))).hom.toLinearMap
          (MonoidAlgebra.single (Fin.partialProd z) (1 : k)) from rfl]
  rw [alphaCompMor_coe, alphaNegD_single, map_sum]
  -- Reduce each summand to the fibre-sum term.
  have hterm : ∀ g : Fin (m + 2) → G,
      (((truncHomTermLEquiv A m).symm (Finsupp.single x a)).hom.toLinearMap
          (if (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = Fin.partialProd z then
            MonoidAlgebra.single g (1 : k) else 0))
        = if (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = Fin.partialProd z then
            (if x = (fun i => (g i.castSucc)⁻¹ * g i.succ) then A.ρ (g 0) a else 0)
          else 0 := by
    intro g
    rw [apply_ite (((truncHomTermLEquiv A m).symm (Finsupp.single x a)).hom.toLinearMap),
      map_zero]
    by_cases hg : (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = Fin.partialProd z
    · rw [ite_eq_left hg, ite_eq_left hg, Representation.IntertwiningMap.coe_toLinearMap,
        truncHomTermLEquiv_symm_apply, diagonalHomEquiv_symm_apply,
        Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply, apply_ite (A.ρ (g 0)),
        map_zero]
    · rw [ite_eq_right hg, ite_eq_right hg]
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  -- The map `c ↦ (fun t => c • partialProd x t)` bijects `G` onto the tuples with `Δg = x`.
  set φ : G → (Fin (m + 2) → G) := fun c t => c * Fin.partialProd x t with hφ
  set Fsum : (Fin (m + 2) → G) → A.V := fun g =>
    if (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = Fin.partialProd z then
      (if x = (fun i => (g i.castSucc)⁻¹ * g i.succ) then A.ρ (g 0) a else 0)
    else 0 with hFsum
  -- `Δ(g) = x` iff `g` lies in the image of `φ`, in which case `c = g 0`.
  have hφinj : Function.Injective φ := by
    intro c₁ c₂ hcc
    have := congrFun hcc 0
    simpa [hφ, Fin.partialProd_zero] using this
  have hzero : ∀ g ∈ (Finset.univ : Finset (Fin (m + 2) → G)) \ Finset.univ.image φ,
      Fsum g = 0 := by
    intro g hg
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hg
    have hxne : x ≠ (fun i => (g i.castSucc)⁻¹ * g i.succ) := by
      intro hx
      refine hg (g 0) ?_
      funext t
      have hli := Fin.partialProd_left_inv g
      rw [← hx] at hli
      have hlit := congrFun hli t
      simpa [hφ, Pi.smul_apply, smul_eq_mul] using hlit
    simp only [hFsum, ite_eq_right hxne, ite_self]
  rw [← Finset.sum_subset (Finset.subset_univ _)
      (fun g _ hg2 => hzero g (Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hg2⟩))]
  rw [Finset.sum_image (fun c₁ _ c₂ _ h => hφinj h)]
  -- Evaluate `Fsum (φ c)`.
  have hFval : ∀ c : G, Fsum (φ c)
      = if (fun t => (QuotientGroup.mk c : G ⧸ U) * Fin.partialProd πx t) = Fin.partialProd z then
          A.ρ c a else 0 := by
    intro c
    have hdelta : (fun i => ((φ c) i.castSucc)⁻¹ * (φ c) i.succ) = x := by
      funext i
      change (c * Fin.partialProd x i.castSucc)⁻¹ * (c * Fin.partialProd x i.succ) = x i
      have hg : (c * Fin.partialProd x i.castSucc)⁻¹ * (c * Fin.partialProd x i.succ)
          = (Fin.partialProd x i.castSucc)⁻¹ * Fin.partialProd x i.succ := by group
      rw [hg, Fin.partialProd_right_inv]
    have hpi : (fun j => (QuotientGroup.mk ((φ c) j) : G ⧸ U))
        = fun t => (QuotientGroup.mk c : G ⧸ U) * Fin.partialProd πx t := by
      funext t
      have hmp := monoidHom_partialProd (QuotientGroup.mk' U) x t
      simp only [hφ, QuotientGroup.mk'_apply] at hmp ⊢
      rw [QuotientGroup.mk_mul, hmp, ← hπx]
    have hφ0 : (φ c) 0 = c := by simp [hφ, Fin.partialProd_zero]
    simp only [hFsum, hpi, hdelta, hφ0, ite_true]
  simp only [hFval]
  -- Split on whether `z = πx` (the RHS condition).
  by_cases hz : πx = z
  · rw [ite_eq_left hz, ← hz]
    -- Condition holds iff `mk c = 1`, i.e. `c ∈ U`.
    have hcond : ∀ c : G,
        ((fun t => (QuotientGroup.mk c : G ⧸ U) * Fin.partialProd πx t) = Fin.partialProd πx)
          ↔ c ∈ U := by
      intro c
      constructor
      · intro hc
        have := congrFun hc 0
        rw [Fin.partialProd_zero, mul_one] at this
        exact (QuotientGroup.eq_one_iff c).1 this
      · intro hc
        funext t
        rw [(QuotientGroup.eq_one_iff c).2 hc, one_mul]
    have hstep : ∀ c : G,
        (if (fun t => (QuotientGroup.mk c : G ⧸ U) * Fin.partialProd πx t) = Fin.partialProd πx then
          A.ρ c a else 0) = if c ∈ U then A.ρ c a else 0 := by
      intro c; exact if_congr (hcond c) rfl rfl
    simp only [hstep]
    rw [← Finset.sum_filter, normEndo_apply]
    exact Finset.sum_subtype (Finset.univ.filter (· ∈ U)) (by simp) (fun c => A.ρ c a)
  · rw [ite_eq_right hz]
    apply Finset.sum_eq_zero
    intro c _
    rw [ite_eq_right]
    intro hc
    apply hz
    -- `mk c = 1` (from `t = 0`), then `partialProd πx = partialProd z`, so `πx = z`.
    have h0 := congrFun hc 0
    simp only [Fin.partialProd_zero, mul_one] at h0
    have hpp : Fin.partialProd πx = Fin.partialProd z := by
      funext t
      have hct := congrFun hc t
      rw [h0, one_mul] at hct
      exact hct
    exact partialProd_injective hpp

/-- **Middle-component agreement** for the shifted-vs-inhomogeneous short-complex
deflation maps (`profinite-cohom:deflation-chain`).  After conjugating by
`shiftedSc'Iso` (which is the identity on underlying objects), the middle
component of the shifted deflation short-complex map is the middle component of
the inhomogeneous coinflation-norm short-complex map; this is exactly the
degreewise identification `deflShifted_f_eq`. -/
private lemma deflShifted_chain_sc'_τ₂ (n : ℕ) :
    ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} k) (ComplexShape.down ℕ)
        (n + 2) (n + 1) n).map (deflShifted A U)
          ≫ (shiftedSc'Iso (Rep.quotientToInvariants A U) n).hom).τ₂
      = ((shiftedSc'Iso A n).hom
          ≫ (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} k) (ComplexShape.down ℕ)
              (n + 3) (n + 2) (n + 1)).map
              (groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U))).τ₂ := by
  simp only [ShortComplex.comp_τ₂, HomologicalComplex.shortComplexFunctor'_map_τ₂]
  unfold shiftedSc'Iso
  simp only [ShortComplex.isoMk_hom_τ₂]
  exact deflShifted_f_eq A U (n + 1)

omit [Finite G] in
/-- Expansion of `(shiftedHomologyIso A n).hom` into its three constituent
factors, proved by `rfl` (keeps native instances, unlike `dsimp`). -/
private lemma shiftedHomologyIso_hom' (n : ℕ) :
    (shiftedHomologyIso A n).hom
      = ((shiftedInhomogeneousChains A).homologyIsoSc' (n + 2) (n + 1) n
            (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n)).hom
        ≫ ShortComplex.homologyMap (shiftedSc'Iso A n).hom
        ≫ ((groupHomology.inhomogeneousChains A).homologyIsoSc' (n + 3) (n + 2) (n + 1)
            (ChainComplex.prev ℕ (n + 2)) (ChainComplex.next_nat_succ (n + 1))).inv :=
  rfl

/-- **Homology core, shifted form** (`profinite-cohom:deflation-chain`): the map
induced on the homology of the shifted inhomogeneous chain complex by
`deflShifted A U`, transported across the exact degree shift `shiftedHomologyIso`
(`homology (n+1) ≅ groupHomology (n+2)`), is the coinflation-norm map
`groupHomology.map (mk' U) (deflCoeff A U) (n+2)` (`= deflationHomology`). -/
-- blueprint.tex profinite-cohom:deflation-chain (transported deflShifted = coinf ≫ (N_U)_*)
private lemma deflShifted_shiftedHomology_eq (n : ℕ) :
    (shiftedHomologyIso A n).inv ≫
        HomologicalComplex.homologyMap (deflShifted A U) (n + 1) ≫
        (shiftedHomologyIso (Rep.quotientToInvariants A U) n).hom
      = groupHomology.map (QuotientGroup.mk' U) (deflCoeff A U) (n + 2) := by
  -- Reduce to the naturality square via `Iso.inv_comp_eq`, then expand both
  -- `shiftedHomologyIso`s through `shiftedHomologyIso_hom'` so every
  -- `homologyIsoSc'` in play is *literally* the def-derived one (this keeps the
  -- `HasHomology` instances uniform, sidestepping the earlier mismatch).
  -- We prove the naturality square as a standalone `key` living entirely in the
  -- `homology` world (raw `homologyIsoSc'` bridges, no `groupHomology`
  -- coercion).  Working in `key` keeps every `HasHomology` instance uniform, so
  -- the helper rewrites fire; the top-level `exact key` then discharges the
  -- `groupHomology = homology (inhomogeneousChains)` and `map = homologyMap`
  -- defeqs (and the `Iso.trans` unfolding of `shiftedHomologyIso`) all at once.
  have key :
      HomologicalComplex.homologyMap (deflShifted A U) (n + 1)
        ≫ (((shiftedInhomogeneousChains (Rep.quotientToInvariants A U)).homologyIsoSc'
              (n + 2) (n + 1) n
              (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n)).hom
            ≫ ShortComplex.homologyMap (shiftedSc'Iso (Rep.quotientToInvariants A U) n).hom
            ≫ ((groupHomology.inhomogeneousChains (Rep.quotientToInvariants A U)).homologyIsoSc'
                (n + 3) (n + 2) (n + 1)
                (ChainComplex.prev ℕ (n + 2)) (ChainComplex.next_nat_succ (n + 1))).inv)
      = (((shiftedInhomogeneousChains A).homologyIsoSc' (n + 2) (n + 1) n
              (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n)).hom
            ≫ ShortComplex.homologyMap (shiftedSc'Iso A n).hom
            ≫ ((groupHomology.inhomogeneousChains A).homologyIsoSc' (n + 3) (n + 2) (n + 1)
                (ChainComplex.prev ℕ (n + 2)) (ChainComplex.next_nat_succ (n + 1))).inv)
        ≫ HomologicalComplex.homologyMap
            (groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U)) (n + 2) := by
    simp only [Category.assoc]
    -- Transport `homologyMap` across the two `homologyIsoSc'` bridges: the source
    -- bridge on the left (deflShifted), the target bridge on the right (chainsMap).
    rw [homologyMap_comp_homologyIsoSc'_hom_assoc, homologyIsoSc'_inv_comp_homologyMap]
    -- Combine the adjacent `ShortComplex.homologyMap`s (factors 2–3 on each side)
    -- and compare middle components via `deflShifted_chain_sc'_τ₂`.
    slice_lhs 2 3 => rw [← ShortComplex.homologyMap_comp]
    slice_rhs 2 3 => rw [← ShortComplex.homologyMap_comp]
    rw [shortComplex_homologyMap_eq_of_τ₂ (deflShifted_chain_sc'_τ₂ A U n)]
  rw [Iso.inv_comp_eq]
  exact key

-- `deflationHomology_eq_map` (deflationHomology = map (mk' U) (deflCoeff A U)) is
-- the canonical single source of truth in `Deflation.lean` (upstream); reused
-- here rather than redefined.

/-- **Homology-level deflation agreement** (`profinite-cohom:deflation-chain`,
homology core): the map induced on `groupHomology` by the chain-level deflation
cochain map `deflCochain A U`, read through the homology-side bridge
`truncHomHomologyToHomology` (`homology (n+1) ≅ groupHomology (n+2)`) on source
and target, is exactly the deflation on homology `deflationHomology A U (n+2)`
(coinflation followed by the coefficient norm `(N_U)_*`).

This is the mathematical heart of `profinite-cohom:deflation-chain`: it compares
the *chain-level* deflation cochain `deflCochain` (precomposition with the
coset-insertion transpose `α_{-i}^*` followed by the coefficient norm `(N_U)_*`,
see `deflHomDeg_homNorm`) with the *abstract* `deflationHomology` (coinflation
`coinf` along `G → G/U`, `A → A_U`, then `(N_U)_* : A_U → A^U`), after transport
across the chain iso `truncHomComplexIso` and the exact degree shift
`shiftedHomologyIso`.  The remaining Tate-cohomology plumbing
(`tateNegIsoHomology` on both sides) cancels formally; see
`deflCochain_homologyMap_eq_deflationTateNeg`.

Proof deferred to `profinite-cohom-3-3-3-3-3-1-2`. -/
-- blueprint.tex profinite-cohom:deflation-chain (homology core: transported induced
-- map of deflCochain = deflationHomology = coinf ≫ (N_U)_*)
theorem truncHomToHomology_deflCochain_eq_deflationHomology (n : ℕ) :
    (truncHomHomologyToHomology A n).inv ≫
        HomologicalComplex.homologyMap (deflCochain A U) (n + 1) ≫
        (truncHomHomologyToHomology (Rep.quotientToInvariants A U) n).hom
      = deflationHomology A U (n + 2) := by
  rw [deflationHomology_eq_map, ← deflShifted_shiftedHomology_eq A U n]
  simp only [truncHomHomologyToHomology, deflShifted,
    HomologicalComplex.homologyMap_comp, Category.assoc]
  rfl

/-- **Chain-level deflation agrees with `def` in degrees `i ≥ 2`**
(`\label{profinite-cohom:deflation-chain}`, Lean-facing remark
`\label{profinite-cohom:deflation-mathlib}`).

The map induced on homology by the chain-level deflation cochain map
`deflCochain A U` (`profinite-cohom-3-3-3-1`), read through the homology–duality
bridge `truncHomHomologyIso` (`profinite-cohom-3-3-3-3-1`) on source and target,
is exactly the deflation `def` on Tate cohomology `deflationTateNeg`
(`profinite-cohom-3-2`) in degree `-(n+3)` (i.e. `i = n+3 ≥ 3`; the bridge only
lives in homology degrees `≥ 1`, so `deflCochain` in degree `n+1` corresponds to
Tate degree `-(n+3)`).

Note on placement: the natural home for this statement per the task is
`Deflation.lean`, but `deflCochain`/`deflationTateNeg` live there while
`truncHomHomologyIso` lives here, and this module imports `Deflation.lean`
(transitively, via `HomologyDualityTermIso`); the reverse import would be a
cycle. So the agreement — which mentions both — is stated here, the first module
that sees all three ingredients. -/
-- blueprint.tex profinite-cohom:deflation-chain (induced map of deflCochain = def,
-- degrees i ≥ 2; consumed by prop:profinite-cup-deflation-cup via
-- profinite-cohom:deflation-mathlib)
theorem deflCochain_homologyMap_eq_deflationTateNeg (n : ℕ) :
    (truncHomHomologyIso A n).inv ≫
        HomologicalComplex.homologyMap (deflCochain A U) (n + 1) ≫
        (truncHomHomologyIso (Rep.quotientToInvariants A U) n).hom
      = deflationTateNeg A U (-(n + 3) : ℤ) (n + 2) (by push_cast; ring) := by
  -- The Tate/homology plumbing `tateNegIsoHomology` on both sides cancels: the
  -- statement reduces to the homology-level core
  -- `truncHomToHomology_deflCochain_eq_deflationHomology`.
  rw [deflationTateNeg_eq, truncHomHomologyIso_inv, truncHomHomologyIso_hom]
  slice_lhs 2 4 => rw [truncHomToHomology_deflCochain_eq_deflationHomology A U n]

end DeflationChainAgreement

end ContinuousCohomology
