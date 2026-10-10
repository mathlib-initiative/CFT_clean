/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Cup product on cochains and the homogeneous/inhomogeneous comparison

This module opens Part 2 (`cup`) of the CFT blueprint. It builds the cochain-level
cup product on the inhomogeneous cochain complex `C^•(G, A)` of
`TateCohomology` (which wraps `groupCohomology.inhomogeneousCochains`), and sets
up the comparison with the homogeneous (bar) description.

## Main definitions

* `groupCohomology.cupCochain` — the cochain-level cup product
  `Cᵖ(G, A) × Cᵍ(G, B) → C^{p+q}(G, A ⊗ B)`, as a `k`-bilinear map.
  -- blueprint.tex cup:cochain (Def. 2.1)

* `groupCohomology.homogCochain`, `groupCohomology.homogD` — the homogeneous cochains
  `Map(Gⁿ⁺¹, A)` and the alternating-sum differential, together with the
  equivariance predicate `groupCohomology.IsHomogeneous`.

* `groupCohomology.Phi`, `groupCohomology.Psi` — the comparison maps between homogeneous and
  inhomogeneous cochains.
  -- blueprint.tex cup:homog-comparison (Lemma 2.2)

## Reuse

Per `skeleton.md`, `cup:cochain` and `cup:homog-comparison` are `build` nodes:
Mathlib's group-cohomology API has no cup product, so this is greenfield. We do
reuse the inhomogeneous complex of `TateCohomology` (degree-`n` object
`(Fin n → G) → A`) and Mathlib's monoidal structure on `Rep k G` (`A ⊗ B` has
carrier `TensorProduct k A B`, with action `A.ρ.tprod B.ρ`).

We implement the cup product via the inhomogeneous formula of `cup:cochain`
```
(a ∪ b)(σ₁,…,σ_{p+q}) = a(σ₁,…,σ_p) ⊗ (σ₁⋯σ_p) • b(σ_{p+1},…,σ_{p+q}),
```
which is the version matching the Mathlib inhomogeneous complex directly. The
equivalent homogeneous formula of the blueprint remark is recovered through the
comparison isomorphisms `Phi`/`Psi` (`cup:homog-comparison`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-! ## Cochain-level cup product (`cup:cochain`) -/

/-- The group element `σ₁⋯σ_p` (the product of the first `p` arguments) used as
the twisting prefactor in the inhomogeneous cup-product formula. For `g : Fin (p+q) → G`
this is `∏_{i < p} g i`, taken in increasing order of `i`. -/
@[implicit_reducible]
def cupPrefix (p q : ℕ) (g : Fin (p + q) → G) : G :=
  (List.ofFn fun i : Fin p => g (Fin.castAdd q i)).prod

/-- The underlying function of the cochain-level cup product: given a `p`-cochain
`a : (Fin p → G) → A` and a `q`-cochain `b : (Fin q → G) → B`, produce the
`(p+q)`-cochain valued in `A ⊗ B`
```
(a ∪ b)(σ) = a(σ₁,…,σ_p) ⊗ (σ₁⋯σ_p) • b(σ_{p+1},…,σ_{p+q}).
```
-- blueprint.tex cup:cochain (Def. 2.1) -/
@[implicit_reducible]
noncomputable def cupCochainFun (A B : Rep k G) (p q : ℕ)
    (a : (Fin p → G) → A) (b : (Fin q → G) → B) :
    (Fin (p + q) → G) → (A ⊗ B : Rep k G) :=
  fun g =>
    (a fun i : Fin p => g (Fin.castAdd q i)) ⊗ₜ[k]
      B.ρ (cupPrefix p q g) (b fun j : Fin q => g (Fin.natAdd p j))

/-- The cochain-level cup product `Cᵖ(G, A) × Cᵍ(G, B) → C^{p+q}(G, A ⊗ B)` as a
`k`-bilinear map, given by the inhomogeneous formula
```
(a ∪ b)(σ₁,…,σ_{p+q}) = a(σ₁,…,σ_p) ⊗ (σ₁⋯σ_p) • b(σ_{p+1},…,σ_{p+q}).
```
This is a genuine definition (no `sorry`); bilinearity is immediate from the
bilinearity of `⊗ₜ` and `k`-linearity of the action `B.ρ`. -/
-- blueprint.tex cup:cochain (Def. 2.1)
@[implicit_reducible]
noncomputable def cupCochain (A B : Rep k G) (p q : ℕ) :
    ((Fin p → G) → A) →ₗ[k] ((Fin q → G) → B) →ₗ[k]
      ((Fin (p + q) → G) → (A ⊗ B : Rep k G)) :=
  LinearMap.mk₂ k (cupCochainFun A B p q)
    (fun a₁ a₂ b => by
      funext g; simp [cupCochainFun, add_tmul])
    (fun r a b => by
      funext g; simp [cupCochainFun, smul_tmul'])
    (fun a b₁ b₂ => by
      funext g; simp [cupCochainFun, tmul_add])
    (fun r a b => by
      funext g; simp [cupCochainFun, tmul_smul])

@[simp]
theorem cupCochain_apply (A B : Rep k G) (p q : ℕ)
    (a : (Fin p → G) → A) (b : (Fin q → G) → B) (g : Fin (p + q) → G) :
    cupCochain A B p q a b g =
      (a fun i : Fin p => g (Fin.castAdd q i)) ⊗ₜ[k]
        B.ρ (cupPrefix p q g) (b fun j : Fin q => g (Fin.natAdd p j)) :=
  rfl

/-! ## Homogeneous cochains and the comparison maps (`cup:homog-comparison`)

The blueprint's homogeneous complex is `C^•_hom(G, A) = Map(G^{•+1}, A)^G`, the
`G`-equivariant functions on tuples, with the alternating-sum differential. We
model the underlying degree-`n` module as `(Fin (n+1) → G) → A` together with the
equivariance predicate `IsHomogeneous`; the comparison maps `Phi`, `Psi` and the
cup product are defined on these modules, and the equivariance/chain/inverse/cup
properties are stated here and proved in task `cup-2`.

Continuity (blueprint clause for profinite `G`) is not modelled at this discrete
level — `TateCohomology` uses Mathlib's discrete inhomogeneous cochains, and the
continuous-cochain layer lives in the `profinite-cup` part. Both `Phi` and `Psi`
are given by composing a cochain with a coordinate-affine reindexing of the
arguments, so they preserve continuity there. -/

/-- A homogeneous cochain: a `G`-equivariant function on `(n+1)`-tuples,
`f(τσ₀,…,τσₙ) = τ • f(σ₀,…,σₙ)`. This is the membership predicate cutting out
`Map(Gⁿ⁺¹, A)^G` inside `(Fin (n+1) → G) → A`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
@[implicit_reducible]
def IsHomogeneous (A : Rep k G) {n : ℕ} (f : (Fin (n + 1) → G) → A) : Prop :=
  ∀ (τ : G) (g : Fin (n + 1) → G), f (fun i => τ * g i) = A.ρ τ (f g)

/-- The alternating-sum differential on homogeneous cochains,
`(∂f)(σ₀,…,σₙ₊₁) = ∑ᵢ (-1)ⁱ f(σ₀,…,σ̂ᵢ,…,σₙ₊₁)`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
@[implicit_reducible]
noncomputable def homogD (A : Rep k G) (n : ℕ) :
    ((Fin (n + 1) → G) → A) →ₗ[k] ((Fin (n + 2) → G) → A) where
  toFun f := fun g =>
    ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • f (fun j => g (i.succAbove j))
  map_add' f₁ f₂ := by funext g; simp [Finset.sum_add_distrib, smul_add]
  map_smul' r f := by
    funext g; simp [Finset.smul_sum, smul_comm r]

/-- Comparison map `Φ : C^n_hom(G, A) → C^n(G, A)` from homogeneous to
inhomogeneous cochains, `(Φ f)(σ₁,…,σₙ) = f(1, σ₁, σ₁σ₂, …, σ₁⋯σₙ)`
(using `Fin.partialProd` for the increasing partial products).
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
@[implicit_reducible]
noncomputable def Phi (A : Rep k G) (n : ℕ) :
    ((Fin (n + 1) → G) → A) →ₗ[k] ((Fin n → G) → A) where
  toFun f := fun g => f (Fin.partialProd g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Comparison map `Ψ : C^n(G, A) → C^n_hom(G, A)` from inhomogeneous to
homogeneous cochains,
`(Ψ y)(σ₀,…,σₙ) = σ₀ • y(σ₀⁻¹σ₁, σ₁⁻¹σ₂, …, σₙ₋₁⁻¹σₙ)`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
@[implicit_reducible]
noncomputable def Psi (A : Rep k G) (n : ℕ) :
    ((Fin n → G) → A) →ₗ[k] ((Fin (n + 1) → G) → A) where
  toFun y := fun h =>
    A.ρ (h 0) (y fun i : Fin n => (h i.castSucc)⁻¹ * h i.succ)
  map_add' _ _ := by funext h; simp
  map_smul' _ _ := by funext h; simp

/-- The homogeneous cup product on homogeneous cochains,
`(a ∪ b)(σ₀,…,σ_{p+q}) = a(σ₀,…,σ_p) ⊗ b(σ_p,…,σ_{p+q})` (the manifestly
equivariant form of the blueprint remark following `cup:cochain`).
-- blueprint.tex cup:cochain remark (Def. 2.1) -/
@[implicit_reducible]
noncomputable def homogCup (A B : Rep k G) (p q : ℕ)
    (a : (Fin (p + 1) → G) → A) (b : (Fin (q + 1) → G) → B) :
    (Fin (p + q + 1) → G) → (A ⊗ B : Rep k G) :=
  fun g =>
    (a fun i : Fin (p + 1) => g (Fin.castLE (by omega) i)) ⊗ₜ[k]
      (b fun j : Fin (q + 1) => g (Fin.natAdd p j))

/-- `∂ ∘ ∂ = 0` for the homogeneous differential. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
theorem homogD_comp_homogD (A : Rep k G) (n : ℕ) :
    (homogD A (n + 1)).comp (homogD A n) = 0 := by
  apply LinearMap.ext
  intro f
  funext h
  simp only [LinearMap.comp_apply, homogD, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply, Pi.zero_apply, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  -- Antisymmetrize the double alternating sum via the sign-reversing involution
  -- `(i, j) ↦ (i.succAbove j, j.predAbove i)` on pairs.
  refine Finset.sum_ninvolution
    (fun p : Fin (n + 3) × Fin (n + 2) => (p.1.succAbove p.2, p.2.predAbove p.1))
    ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    have harg :
        (fun l : Fin (n + 1) =>
            h ((i.succAbove j).succAbove ((j.predAbove i).succAbove l)))
          = fun l => h (i.succAbove (j.succAbove l)) := by
      funext l; rw [Fin.succAbove_succAbove_succAbove_predAbove]
    have hsign :
        (-1 : k) ^ ((i.succAbove j : ℕ) + (j.predAbove i : ℕ))
          = -(-1 : k) ^ ((i : ℕ) + (j : ℕ)) := by
      rcases lt_or_ge (j : ℕ) (i : ℕ) with hlt | hge
      · have hc : Fin.castSucc j < i := by rw [Fin.lt_def]; simpa using hlt
        rw [Fin.succAbove_of_castSucc_lt i j hc, Fin.predAbove_of_castSucc_lt j i hc,
          Fin.val_castSucc, Fin.val_pred]
        have he : (i : ℕ) + (j : ℕ) = ((j : ℕ) + ((i : ℕ) - 1)) + 1 := by omega
        rw [he, pow_succ]; ring
      · have hc : i ≤ Fin.castSucc j := by rw [Fin.le_def]; simpa using hge
        rw [Fin.succAbove_of_le_castSucc i j hc, Fin.predAbove_of_le_castSucc j i hc,
          Fin.val_succ, Fin.coe_castPred]
        have he : ((j : ℕ) + 1) + (i : ℕ) = ((i : ℕ) + (j : ℕ)) + 1 := by omega
        rw [he, pow_succ]; ring
    simp only [harg, hsign, neg_smul, add_neg_cancel]
  · rintro ⟨i, j⟩ _ heq
    exact (Fin.succAbove_ne i j) (congrArg Prod.fst heq)
  · rintro ⟨i, j⟩
    simp only [Prod.mk.injEq]
    exact ⟨Fin.succAbove_succAbove_predAbove i j, Fin.predAbove_predAbove_succAbove i j⟩

/-- `Ψ` lands in the homogeneous (equivariant) cochains. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
theorem isHomogeneous_Psi (A : Rep k G) (n : ℕ) (y : (Fin n → G) → A) :
    IsHomogeneous A (Psi A n y) := by
  intro τ g
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
  have hinner : (fun i : Fin n => (τ * g i.castSucc)⁻¹ * (τ * g i.succ)) =
      (fun i : Fin n => (g i.castSucc)⁻¹ * g i.succ) := by
    funext i; group
  rw [hinner, map_mul]
  rfl

/-- `Φ` and `Ψ` are mutually inverse: `Φ ∘ Ψ = id` on inhomogeneous cochains. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
theorem Phi_Psi (A : Rep k G) (n : ℕ) (y : (Fin n → G) → A) :
    Phi A n (Psi A n y) = y := by
  funext g
  simp only [Phi, Psi, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.partialProd_zero, map_one]
  have : (fun i : Fin n => (Fin.partialProd g i.castSucc)⁻¹ * Fin.partialProd g i.succ) = g := by
    funext i; rw [Fin.partialProd_succ]; group
  rw [this]; rfl

/-- `Φ` and `Ψ` are mutually inverse: `Ψ ∘ Φ = id` on homogeneous cochains
(uses equivariance of the input). -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
theorem Psi_Phi (A : Rep k G) (n : ℕ) (f : (Fin (n + 1) → G) → A)
    (hf : IsHomogeneous A f) : Psi A n (Phi A n f) = f := by
  funext h
  simp only [Psi, Phi, LinearMap.coe_mk, AddHom.coe_mk]
  have key : ∀ j : Fin (n + 1),
      Fin.partialProd (fun i : Fin n => (h i.castSucc)⁻¹ * h i.succ) j = (h 0)⁻¹ * h j := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i ih => rw [Fin.partialProd_succ, ih]; group
  rw [show (Fin.partialProd (fun i : Fin n => (h i.castSucc)⁻¹ * h i.succ)) =
        (fun j => (h 0)⁻¹ * h j) from funext key, ← hf (h 0)]
  congr 1
  funext j
  group

/-- `Φ` is a chain map: it intertwines the homogeneous differential `homogD`
with the inhomogeneous differential of `TateCohomology.cochainComplex`, on the
equivariant (homogeneous) subcomplex. The `i = 0` term of `Φ(∂f)` produces the
twist `σ₀ • f(…)` matched by the leading `A.ρ (g 0)` term of the inhomogeneous
differential only when `f` is homogeneous (`hf`); this is why the identity is
stated on `C^•_hom` rather than on all set-functions. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
theorem Phi_homogD (A : Rep k G) (n : ℕ) (f : (Fin (n + 1) → G) → A)
    (hf : IsHomogeneous A f) :
    Phi A (n + 1) (homogD A n f) =
      (inhomogeneousCochains.d A n).hom (Phi A n f) := by
  funext g
  simp only [Phi, homogD, LinearMap.coe_mk, AddHom.coe_mk,
    inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_succ]
  congr 1
  · -- `i = 0` term: the leading twist `A.ρ (g 0)`, extracted via homogeneity of `f`.
    have hcast : (fun j : Fin (n + 1) => Fin.partialProd g ((0 : Fin (n + 2)).succAbove j))
        = fun j : Fin (n + 1) => g 0 * Fin.partialProd (Fin.tail g) j := by
      funext j
      rw [Fin.succAbove_zero, Fin.partialProd_succ']
    simp only [Fin.val_zero, pow_zero, one_smul, hcast, hf (g 0)]
    rfl
  · -- `i = j.succ` terms: reindexing `partialProd ∘ succAbove` as `partialProd ∘ contractNth`.
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hc := Fin.partialProd_contractNth g i
    simp only [Fin.val_succ]
    rw [show (fun j : Fin (n + 1) => Fin.partialProd g (i.succ.succAbove j))
          = Fin.partialProd (Fin.contractNth i (· * ·) g) from by rw [hc]; rfl]

/-- `Ψ` is a chain map: it intertwines the inhomogeneous differential with the
homogeneous differential `homogD`. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
-- PORT_STANDARD rule 7 (48-line tactic proof), the three questions:
-- * Is the length necessary?  Yes, and it is all index bookkeeping: the inhomogeneous
--   differential reindexes by `Fin.contractNth` (Mathlib's convention) while `homogD`
--   reindexes by `Fin.succAbove`, and matching them is a genuine three-case comparison
--   (`l < j`, `l = j`, `l > j`), plus the separate `i = 0` term where the two leading
--   twists `h 0` and `(h 0)⁻¹ * h 1` collapse.  No `simp` set knows this dictionary.
-- * A general lemma to extract, or a wrong construction?  The bookkeeping is already
--   isolated as the single `have hcontract`, stated in closed form; nothing else in the
--   proof exceeds a few lines, and the constructions (`Psi`, `homogD`) are the blueprint's.
--   `hcontract` speaks only about Mathlib's `Fin.contractNth`/`Fin.succAbove`, so when a
--   second consumer appears (`Psi_cup` in the later Cup modules) it should be promoted to a
--   top-level `Fin` lemma (upstream material); with one consumer a local `have` is the
--   right scope.
-- * Suboptimal or circular strategy?  Neither: the proof goes forward from the two
--   differentials to a termwise equality of sums, and uses no consequence of `Psi_d`.
theorem Psi_d (A : Rep k G) (n : ℕ) :
    (Psi A (n + 1)).comp (inhomogeneousCochains.d A n).hom =
      (homogD A n).comp (Psi A n) := by
  apply LinearMap.ext; intro y; funext h
  -- Abbreviation for the inhomogeneous coordinates of the homogeneous tuple `h`.
  set g : Fin (n + 1) → G := fun i => (h i.castSucc)⁻¹ * h i.succ with hg
  -- The `contractNth` reindexing of `g`, matched termwise against the `succAbove`
  -- reindexing coming from `homogD ∘ Psi`.
  have hcontract : ∀ j : Fin (n + 1),
      (Fin.contractNth j (· * ·) g)
        = fun l : Fin n =>
            (h (j.succ.succAbove l.castSucc))⁻¹ * h (j.succ.succAbove l.succ) := by
    intro j
    funext l
    rcases lt_trichotomy (l : ℕ) (j : ℕ) with hlt | heq | hgt
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ hlt,
        Fin.succAbove_of_castSucc_lt j.succ l.castSucc
          (by rw [Fin.lt_def]; simp; omega),
        Fin.succAbove_of_castSucc_lt j.succ l.succ
          (by rw [Fin.lt_def]; simp; omega)]
      simp only [hg, Fin.succ_castSucc]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ heq,
        Fin.succAbove_of_castSucc_lt j.succ l.castSucc
          (by rw [Fin.lt_def]; simp; omega),
        Fin.succAbove_of_le_castSucc j.succ l.succ
          (by rw [Fin.le_def]; simp; omega)]
      simp only [hg, Fin.succ_castSucc]
      group
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt,
        Fin.succAbove_of_le_castSucc j.succ l.castSucc
          (by rw [Fin.le_def]; simp; omega),
        Fin.succAbove_of_le_castSucc j.succ l.succ
          (by rw [Fin.le_def]; simp; omega)]
      simp only [hg, Fin.succ_castSucc]
  simp only [LinearMap.comp_apply, Psi, homogD, LinearMap.coe_mk, AddHom.coe_mk,
    inhomogeneousCochains.d_hom_apply, map_add, map_sum, map_smul]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · -- `i = 0` term: the two leading twists combine to `h 1`.
    rw [← Module.End.mul_apply, ← map_mul]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_zero]
    rw [show h 0 * ((h 0)⁻¹ * h 1) = h 1 from by group]
    congr 2
  · -- The remaining `contractNth` terms match the `succAbove` terms via `hcontract`.
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hzero : j.succ.succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · rw [Fin.lt_def]; simp
    rw [hcontract j, hzero]
    simp only [Fin.val_succ]

/-- Cup-compatibility of the comparison: `Φ` carries the homogeneous cup product
to the inhomogeneous cup product `cupCochain`. The `b`-block of the inhomogeneous
cup carries the twisting prefactor `σ₁⋯σ_p`, which is absorbed by moving the
`b`-block's base point from `1` to `σ_p`; this translation is exactly the
equivariance of a *homogeneous* cochain, so the identity requires `b` to be a
homogeneous cochain (`hb`), matching the blueprint's `b ∈ C^q_hom(G,B)`. Without
this hypothesis the statement is false (the prefactor cannot be absorbed).
The `a`-block needs no such hypothesis. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
-- PORT_STANDARD rule 7 (45-line tactic proof), the three questions:
-- * Is the length necessary?  Yes: the two blocks of the cup product are reindexed by
--   partial products (`Fin.partialProd`), and each needs its own induction — `L1` for the
--   `a`-block (the partial products of the first `p` coordinates are the first `p` partial
--   products) and `L2` for the `b`-block (shifting the base point by the prefactor
--   `cupPrefix`).  The mathematical content proper is two lines: `hpre` and the appeal to
--   the homogeneity `hb` that absorbs the prefactor.
-- * A general lemma to extract, or a wrong construction?  `L1`/`L2`/`hpre` are facts about
--   Mathlib's `Fin.partialProd` and are stated as such; they are upstream candidates
--   rather than Cup lemmas, and each is used exactly once here, so they stay local `have`s.
--   The constructions are not at fault: `cupCochain`'s twisting prefactor is the blueprint's
--   inhomogeneous formula, and the proof shows it is exactly the base-point shift.
-- * Suboptimal or circular strategy?  Neither: both inductions are `Fin.induction` over the
--   block length and are independent of this theorem.
theorem Phi_homogCup (A B : Rep k G) (p q : ℕ)
    (a : (Fin (p + 1) → G) → A) (b : (Fin (q + 1) → G) → B)
    (hb : IsHomogeneous B b) :
    cupCochain A B p q (Phi A p a) (Phi B q b) =
      Phi (A ⊗ B) (p + q) (homogCup A B p q a b) := by
  funext g
  -- The `a`-block: the first `p` partial products of `g` are exactly the partial
  -- products of its first `p` coordinates.
  have L1 : ∀ i : Fin (p + 1),
      Fin.partialProd (fun i : Fin p => g (Fin.castAdd q i)) i
        = Fin.partialProd g (Fin.castLE (by omega) i) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hk : (Fin.castLE (by omega : p + 1 ≤ p + q + 1) i.succ)
          = (Fin.castAdd q i).succ := by ext; simp
      have hk2 : (Fin.castLE (by omega : p + 1 ≤ p + q + 1) i.castSucc)
          = (Fin.castAdd q i).castSucc := by ext; simp
      rw [Fin.partialProd_succ, ih, hk, Fin.partialProd_succ, hk2]
  -- `cupPrefix` is the full product of the first `p` coordinates, i.e. `partialProd g`
  -- evaluated at index `p`.
  have hpre : cupPrefix p q g = Fin.partialProd g (Fin.natAdd p (0 : Fin (q + 1))) := by
    have hthis : cupPrefix p q g
        = Fin.partialProd (fun i : Fin p => g (Fin.castAdd q i)) (Fin.last p) := by
      simp only [cupPrefix, Fin.partialProd, Fin.val_last]
      rw [List.take_of_length_le (by simp)]
    rw [hthis, L1 (Fin.last p)]
    congr 1
  -- The `b`-block: shifting the base point of the `b`-partial products by `cupPrefix`.
  have L2 : ∀ j : Fin (q + 1),
      cupPrefix p q g * Fin.partialProd (fun l : Fin q => g (Fin.natAdd p l)) j
        = Fin.partialProd g (Fin.natAdd p j) := by
    intro j
    induction j using Fin.induction with
    | zero => rw [Fin.partialProd_zero, mul_one, hpre]
    | succ i ih =>
      rw [Fin.partialProd_succ, ← mul_assoc, ih]
      rw [show (Fin.natAdd p i.succ : Fin (p + q + 1)) = (Fin.natAdd p i).succ from by
            ext; simp; omega, Fin.partialProd_succ]
      congr 2
  simp only [cupCochain_apply, Phi, LinearMap.coe_mk, AddHom.coe_mk, homogCup]
  congr 1
  · -- `a`-block
    rw [show (Fin.partialProd (fun i : Fin p => g (Fin.castAdd q i)))
          = (fun i : Fin (p + 1) => Fin.partialProd g (Fin.castLE (by omega) i)) from funext L1]
  · -- `b`-block
    rw [← hb (cupPrefix p q g) (Fin.partialProd (fun l : Fin q => g (Fin.natAdd p l)))]
    congr 1
    funext j
    exact L2 j

end groupCohomology
