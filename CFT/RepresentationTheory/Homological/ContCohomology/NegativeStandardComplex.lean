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

public import Mathlib.RepresentationTheory.Homological.Resolution

/-!
# Part 7: the negative part of the complete standard resolution

For a finite group `G` the *complete standard resolution* `X_•(G, ℤ)` of the
blueprint (`\label{foundations:tate-def}`) is a `ℤ`-free complex, uniform in the
degree, with `X_n = X_{-1-n} = ℤ[G^{n+1}]`; its positive part is the ordinary
standard resolution and its negative part is glued to the positive part through
the norm `∂₀ : X₀ → X₋₁`, `σ₀ ↦ ∑_τ τ`.

This module supplies the **negative-degree terms and differentials** of that
complex, at the level of representations (over a base commutative ring `k`,
specialised to `k = ℤ` in the blueprint):

* the terms `X_{-i} = k[Gⁱ] = Rep.ofMulAction k G (Fin i → G)` for `i ≥ 1`
  (note `X_{-i} = X_{i-1}` *as a module*, so we reuse `Rep.ofMulAction` rather
  than rebuilding the free module);
* the differentials `∂_{-i} : X_{-i} → X_{-(i+1)}`, i.e. `k[Gⁱ] → k[G^{i+1}]`,
  the norm-dual coface maps carrying the *extra inner summation over `G`* that
  distinguishes `∂_{-i}` from `∂_i`.

## The formula for `∂_{-i}`

The negative part of the complete standard resolution is the `ℤ`-linear dual of
the positive part: `X_{-i} ≅ (X_{i-1})⁺ = Hom(k[Gⁱ], k)`, and `∂_{-i}` is the
transpose of the positive differential `∂_{i-1} : X_{i-1} → X_{i-2}` (deletion of
a coordinate).  Under the identification of `k[Gⁱ]` with its dual through the
standard basis, the transpose of the *deletion* face maps
`(σ₀,…,σ_{i-1}) ↦ (σ₀,…,σ̂ⱼ,…,σ_{i-1})` becomes *insertion, summed over the whole
group*:
```
  ∂_{-i}(σ₀,…,σ_{i-1}) = ∑_{p : Fin (i+1)} (-1)ᵖ ∑_{τ ∈ G} (σ₀,…, τ at p ,…,σ_{i-1}).
```
The inner `∑_{τ ∈ G}` is exactly the "extra summation over `G`" the blueprint
refers to (`\label{profinite-cohom:deflation-chain}` proof: *"the inner sums …
matching the extra summation that distinguishes `∂_{-i}` from `∂_i`"*).

`BLUEPRINT`: the explicit formula for `∂_{-i}` is not written out in the
blueprint — `\label{foundations:tate-def}` displays only the norm gluing
`∂₀`, and `\label{profinite-cohom:deflation-chain}` cites "the formula for
`∂_{-i}` from `\label{foundations:tate-def}`" which is not spelled out there.
The formula above is the standard construction of the negative part of the
complete standard resolution (the `k`-linear transpose of the positive standard
differential), which is the object the blueprint names; it is faithful to the
blueprint's stated behaviour (`X_{-i} = k[Gⁱ]`, extra inner sum over `G`).  This
divergence is flagged in the task `notes` so the blueprint can be made explicit
upstream.

## Main definitions

* `ContinuousCohomology.negTerm k G i` — the term `X_{-i} = k[Gⁱ]`.
* `ContinuousCohomology.negD k G i` — the underlying `k`-linear differential
  `k[Gⁱ] →ₗ k[G^{i+1}]`.
* `ContinuousCohomology.negDiff k G i` — the differential `∂_{-i}` as a
  morphism of representations `X_{-i} ⟶ X_{-(i+1)}`.

## Main statements

* `negDiff_comp_negDiff` — `∂_{-(i+1)} ∘ ∂_{-i} = 0` (deferred to
  `profinite-cohom-3-3-1-1`).
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

variable (k G : Type u) [CommRing k] [Group G] [Fintype G]

/-- The negative-degree term `X_{-i} = k[Gⁱ]` of the complete standard resolution
(`\label{foundations:tate-def}`), as a representation of `G` under the diagonal
left action.  As a module `X_{-i} = X_{i-1}`, so we reuse `Rep.ofMulAction`. -/
-- blueprint.tex foundations:tate-def (Xₙ = X₋₁₋ₙ = ℤ[G^{n+1}]; negative part X₋ᵢ = ℤ[Gⁱ])
noncomputable abbrev negTerm (i : ℕ) : Rep k G := Rep.ofMulAction k G (Fin i → G)

variable {k G}

/-- The `k`-linear map underlying the negative differential
`∂_{-i} : X_{-i} = k[Gⁱ] → X_{-(i+1)} = k[G^{i+1}]`.  On a basis element it is the
transpose of the positive standard differential: insert a new coordinate at each
position `p`, summed over the whole group, with sign `(-1)ᵖ`:
`(σ₀,…,σ_{i-1}) ↦ ∑_p (-1)ᵖ ∑_{τ ∈ G} (σ₀,…,τ,…,σ_{i-1})`. -/
-- blueprint.tex foundations:tate-def / profinite-cohom:deflation-chain (the norm-dual ∂₋ᵢ)
noncomputable def negD (i : ℕ) :
    MonoidAlgebra k (Fin i → G) →ₗ[k] MonoidAlgebra k (Fin (i + 1) → G) :=
  (Finsupp.lift (MonoidAlgebra k (Fin (i + 1) → G)) k (Fin i → G) fun σ =>
      ∑ p : Fin (i + 1), ∑ τ : G,
        MonoidAlgebra.single (Fin.insertNth p τ σ) ((-1 : k) ^ (p : ℕ))).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

-- Transparent wrapper (`Finsupp.lift` of the explicit insertion sum, precomposed with the
-- known `MonoidAlgebra.coeffLinearEquiv`; the same shape as the tagged `groupCohomology.freeHom`).
attribute [implicit_reducible] negD

omit [Group G] in
@[simp]
theorem negD_single (i : ℕ) (σ : Fin i → G) (r : k) :
    negD i (MonoidAlgebra.single σ r) =
      ∑ p : Fin (i + 1), ∑ τ : G,
        MonoidAlgebra.single (Fin.insertNth p τ σ) (r * (-1 : k) ^ (p : ℕ)) := by
  rw [negD]
  change (Finsupp.lift _ k _ _) (Finsupp.single σ r) = _
  rw [Finsupp.lift_apply, Finsupp.sum_single_index]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MonoidAlgebra.smul_single, smul_eq_mul]
  · simp

omit [CommRing k] [Group G] [Fintype G] in
/-- Pointwise post-composition commutes with `Fin.insertNth`. -/
theorem comp_insertNth {i : ℕ} (f : G → G) (p : Fin (i + 1)) (τ : G) (σ : Fin i → G) :
    (fun j => f ((Fin.insertNth p τ σ : Fin (i + 1) → G) j))
      = (Fin.insertNth p (f τ) (fun m => f (σ m)) : Fin (i + 1) → G) := by
  rw [eq_comm, Fin.insertNth_eq_iff]
  refine ⟨?_, ?_⟩
  · simp
  · funext m; simp [Fin.removeNth]

omit [CommRing k] [Fintype G] in
/-- The diagonal `G`-action commutes with insertion: `g • insertNth p τ σ =
insertNth p (g·τ) (g • σ)`. -/
theorem smul_insertNth {i : ℕ} (g : G) (p : Fin (i + 1)) (τ : G) (σ : Fin i → G) :
    g • Fin.insertNth p τ σ = Fin.insertNth p (g * τ) (g • σ) := by
  have hσ : (g • σ) = fun m => g * σ m := funext fun m => by simp [Pi.smul_apply, smul_eq_mul]
  have hlhs : (g • Fin.insertNth p τ σ)
      = fun j => g * (Fin.insertNth p τ σ : Fin (i + 1) → G) j :=
    funext fun j => by simp [Pi.smul_apply, smul_eq_mul]
  rw [hlhs, hσ]
  exact comp_insertNth (fun a : G => g * a) p τ σ

/-- Equivariance of the negative differential: `∂_{-i}` intertwines the diagonal
`G`-actions on `k[Gⁱ]` and `k[G^{i+1}]`.  The inner sum over the whole group `G`
is what makes the map `G`-equivariant. -/
theorem negD_comm (i : ℕ) (g : G) (x : MonoidAlgebra k (Fin i → G)) :
    negD i ((Representation.ofMulAction k G (Fin i → G)) g x)
      = (Representation.ofMulAction k G (Fin (i + 1) → G)) g (negD i x) := by
  refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂; simp only [map_add, h₁, h₂]
  · intro σ r
    rw [ofMulAction_single, negD_single, negD_single, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum]
    -- reindex the inner sum over `G` by `τ ↦ g⁻¹ * τ`
    refine Fintype.sum_bijective (fun τ : G => g⁻¹ * τ) (Equiv.mulLeft g⁻¹).bijective _ _
      fun τ => ?_
    rw [ofMulAction_single, smul_insertNth]
    simp [mul_inv_cancel_left]

/-- The negative differential `∂_{-i} : X_{-i} → X_{-(i+1)}` of the complete
standard resolution, as a morphism of representations of `G`
(`\label{foundations:tate-def}`; norm-dual coface map with the extra inner
summation over `G`, cf. `\label{profinite-cohom:deflation-chain}`). -/
-- blueprint.tex foundations:tate-def (negative differential ∂₋ᵢ of X_•(G,ℤ))
noncomputable def negDiff (i : ℕ) : negTerm k G i ⟶ negTerm k G (i + 1) :=
  Rep.ofHom
    { toLinearMap := negD i
      isIntertwining' := fun g => by
        refine LinearMap.ext fun x => ?_
        exact negD_comm i g x }

-- Transparent wrapper (`Rep.ofHom` of the known linear map `negD i`).
attribute [implicit_reducible] negDiff

@[simp]
theorem negDiff_hom_apply (i : ℕ) (x : MonoidAlgebra k (Fin i → G)) :
    (negDiff (k := k) (G := G) i).hom x = negD i x := rfl

omit [CommRing k] [Group G] [Fintype G] in
/-- The Koszul commutation of two nested insertions: inserting `υ` at position `q`
after inserting `τ` at position `p` equals inserting `τ` at position
`q.succAbove p` after inserting `υ` at position `p.predAbove q`.  This is the
`Fin.insertNth` transpose of `Fin.removeNth_removeNth_eq_swap` and drives the
sign cancellation in `negD_comp_negD`. -/
theorem insertNth_swap {i : ℕ} (p : Fin (i + 1)) (q : Fin (i + 2)) (τ υ : G)
    (σ : Fin i → G) :
    Fin.insertNth q υ (Fin.insertNth p τ σ)
      = (Fin.insertNth (q.succAbove p) τ (Fin.insertNth (p.predAbove q) υ σ) :
          Fin (i + 2) → G) := by
  funext j
  rcases eq_or_ne j q with rfl | hjq
  · rw [Fin.insertNth_apply_same]
    have h1 := @Fin.insertNth_apply_succAbove (i + 1) (fun _ => G) (j.succAbove p) τ
      (Fin.insertNth (p.predAbove j) υ σ) (p.predAbove j)
    rw [Fin.succAbove_succAbove_predAbove] at h1
    rw [h1, Fin.insertNth_apply_same]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjq
    rw [Fin.insertNth_apply_succAbove]
    rcases eq_or_ne m p with rfl | hmp
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmp
      rw [Fin.insertNth_apply_succAbove,
        show q.succAbove (p.succAbove l)
          = (q.succAbove p).succAbove ((p.predAbove q).succAbove l) from
          (Fin.succAbove_succAbove_succAbove_predAbove q p l).symm,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

omit [Group G] [Fintype G] in
/-- The sign carried by the transposed pair `(p.predAbove q, q.succAbove p)` is the
negative of the sign carried by `(p, q)`: this is the `(-1)^{p+q}` cancellation
underlying `dₙ ∘ dₙ₊₁ = 0`, seen through the coface commutation. -/
theorem neg_one_pow_swap {i : ℕ} (a : Fin (i + 1)) (b : Fin (i + 2)) :
    (-1 : k) ^ ((a.predAbove b : ℕ)) * (-1 : k) ^ ((b.succAbove a : ℕ))
      = -((-1 : k) ^ (a : ℕ) * (-1 : k) ^ (b : ℕ)) := by
  rcases lt_or_ge (Fin.castSucc a) b with h | h
  · have hlt : (a : ℕ) < (b : ℕ) := by simpa [Fin.lt_def] using h
    rw [Fin.succAbove_of_castSucc_lt b a h, Fin.predAbove_of_castSucc_lt a b h]
    obtain ⟨m, hm⟩ : ∃ m, (b : ℕ) = m + 1 := ⟨(b : ℕ) - 1, by omega⟩
    simp only [Fin.val_castSucc, Fin.val_pred]
    rw [hm]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc b a h, Fin.predAbove_of_le_castSucc a b h]
    simp only [Fin.val_succ, Fin.coe_castPred]
    rw [pow_succ]; ring

omit [Group G] in
/-- `∂_{-(i+1)} ∘ ∂_{-i} = 0`: the negative part of the complete standard
resolution is a complex (`\label{foundations:tate-def}`).  This is the dual of
`∂_{i-1} ∘ ∂_i = 0` for the positive standard differential; the double insertion
sum cancels in signs as in the simplicial identities.  Needed on the truncated
range `i ≥ 2` (`τ_{≤-2}`) downstream. -/
-- blueprint.tex foundations:tate-def (∂₋₍ᵢ₊₁₎ ∘ ∂₋ᵢ = 0 for the negative complex)
theorem negD_comp_negD (i : ℕ) : (negD (k := k) (G := G) (i + 1)).comp (negD i) = 0 := by
  refine MonoidAlgebra.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, MonoidAlgebra.lsingle_apply]
  rw [negD_single, map_sum]
  simp only [map_sum, negD_single]
  -- The composite is a four-fold sum over `p, τ, q, υ`.  Group it as a sum over
  -- the pair `(p, q) : Fin (i+1) × Fin (i+2)` with the inner group sums intact.
  have hcollect :
      (∑ p : Fin (i + 1), ∑ τ : G, ∑ q : Fin (i + 2), ∑ υ : G,
          MonoidAlgebra.single (Fin.insertNth q υ (Fin.insertNth p τ σ))
            ((1 : k) * (-1 : k) ^ (p : ℕ) * (-1 : k) ^ (q : ℕ)))
        = ∑ x : Fin (i + 1) × Fin (i + 2), ∑ τ : G, ∑ υ : G,
            MonoidAlgebra.single (Fin.insertNth x.2 υ (Fin.insertNth x.1 τ σ))
              ((1 : k) * (-1 : k) ^ (x.1 : ℕ) * (-1 : k) ^ (x.2 : ℕ)) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [hcollect]
  -- Sign-reversing involution `(p, q) ↦ (p.predAbove q, q.succAbove p)`.
  refine Finset.sum_ninvolution
    (fun x => (x.1.predAbove x.2, x.2.succAbove x.1)) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨a, b⟩
    -- Rewrite the `(a, b)` term into the same insertion pattern as its image.
    have hA :
        (∑ τ : G, ∑ υ : G,
            MonoidAlgebra.single (Fin.insertNth b υ (Fin.insertNth a τ σ))
              ((1 : k) * (-1 : k) ^ (a : ℕ) * (-1 : k) ^ (b : ℕ)))
          = ∑ τ : G, ∑ υ : G,
              MonoidAlgebra.single
                (Fin.insertNth (b.succAbove a) υ (Fin.insertNth (a.predAbove b) τ σ) :
                  Fin (i + 2) → G)
                ((1 : k) * (-1 : k) ^ (a : ℕ) * (-1 : k) ^ (b : ℕ)) :=
      (Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun υ _ => by
        rw [insertNth_swap a b τ υ σ]).trans Finset.sum_comm
    -- The image term has coefficient `-(r·(-1)^a·(-1)^b)` on the same basis element.
    have hcoef : (1 : k) * (-1 : k) ^ ((a.predAbove b : ℕ)) * (-1 : k) ^ ((b.succAbove a : ℕ))
        = -((1 : k) * (-1 : k) ^ (a : ℕ) * (-1 : k) ^ (b : ℕ)) := by
      rw [mul_assoc, neg_one_pow_swap]; ring
    rw [hA, hcoef]
    simp only [MonoidAlgebra.single_neg, Finset.sum_neg_distrib, add_neg_cancel]
  · rintro ⟨a, b⟩ _ h
    exact absurd (congrArg Prod.snd h) (Fin.succAbove_ne b a)
  · rintro ⟨a, b⟩
    exact Prod.ext (Fin.predAbove_predAbove_succAbove b a)
      (Fin.succAbove_succAbove_predAbove b a)

@[simp]
theorem negD_comp_negD_apply (i : ℕ) (x : MonoidAlgebra k (Fin i → G)) :
    negD (i + 1) (negD i x) = 0 :=
  LinearMap.congr_fun (negD_comp_negD i) x

/-- `∂_{-(i+1)} ∘ ∂_{-i} = 0` at the level of representation morphisms. -/
theorem negDiff_comp_negDiff (i : ℕ) :
    negDiff (k := k) (G := G) i ≫ negDiff (i + 1) = 0 := by
  apply Rep.hom_ext
  ext x j
  change ((negD (i + 1) (negD i (MonoidAlgebra.single x 1))).coeff) j = 0
  rw [negD_comp_negD_apply]
  simp

end ContinuousCohomology
