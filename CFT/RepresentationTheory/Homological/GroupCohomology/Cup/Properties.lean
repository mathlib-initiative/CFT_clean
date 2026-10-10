/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Basic


/-!
# Cup product: the Leibniz rule and descent to cohomology (cochain level)

This module scaffolds the analytic core of Part 2 (`cup`) of the CFT blueprint:
the **Leibniz rule** for the cochain-level cup product `cupCochain` of
`groupCohomology.Basic`, together with the cocycle/coboundary lemmas that make the cup
product **descend to cohomology**.

## Main statements (scaffold)

* `groupCohomology.cupCochain_leibniz` — the Leibniz identity
  `∂(a ∪ b) = (∂a) ∪ b + (−1)ᵖ a ∪ (∂b)` on inhomogeneous cochains.
  -- blueprint.tex cup:leibniz (Prop. 2.3)

* `groupCohomology.cupCochain_cocycle` — cocycles cup to cocycles: if `∂a = 0` and
  `∂b = 0` then `∂(a ∪ b) = 0`.
  -- blueprint.tex cup:leibniz (Prop. 2.3), descent

* `groupCohomology.cupCochain_coboundary_right`, `groupCohomology.cupCochain_coboundary_left` —
  cupping a cocycle with a coboundary (resp. a coboundary with a cocycle) yields
  a coboundary, with the exact `(−1)ᵖ` sign.
  -- blueprint.tex cup:leibniz (Prop. 2.3), descent

Every statement's proof is deferred to task `cup-4` (`sorry -- proof: cup-4`).

## What is *not* here (deferred to `cup-3-1`, `cup-5`, `cup-6`, `cup-7`)

The blueprint's `cup:leibniz` also asserts that `∪` descends to a **bilinear map
on cohomology**
`∪ : Hᵖ(G,A) × Hᵍ(G,B) → H^{p+q}(G, A⊗B)`, and the propositions `cup:delta`,
`cup:delta-both`, `cup:assoc-comm`, `cup:hom-pairing` are all stated at the level
of these cohomology classes. Bundling that cohomology-level cup product is a real
definition (`cupH`) whose well-definedness *is* the descent proved here in `cup-4`;
per the faithfulness policy of `tasks/sources/SOURCE.md` a placeholder `cupH := sorry`
is not acceptable. The bundled definition `cupH` and the cohomology-level
statements of `cup:delta` / `cup:assoc-comm` / `cup:hom-pairing` are therefore
scaffolded in task `cup-3-1` (which depends on `cup-4`), and discharged in
`cup-5` / `cup-6` / `cup-7`.

## Conventions

The differential is the inhomogeneous coboundary `inhomogeneousCochains.d A n`
(applied via `.hom`) of `TateCohomology.cochainComplex`. Degree bookkeeping:
`p + (q + 1)` is definitionally `p + q + 1`, but `(p + 1) + q` is not, so terms
whose degree reads `(p + 1) + q` are reindexed onto `Fin (p + q + 1)` by
`Fin.cast`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-! ## Homogeneous-complex reduction of the Leibniz rule

Rather than compute the inhomogeneous Leibniz identity termwise (with the
`cupPrefix` twist and the `A.ρ (g 0)` leading term), we transport it from the
*homogeneous* complex of `groupCohomology.Basic`, where the differential `homogD` is a
plain alternating sum and the cup product `homogCup` carries no twisting
prefactor. The comparison maps `Phi`/`Psi` are mutually inverse chain maps
(`Phi_Psi`, `Phi_homogD`) that intertwine the two cup products (`Phi_homogCup`),
so the inhomogeneous identity follows from its homogeneous counterpart
`homogCup_leibniz` by applying `Phi` and rewriting. The core combinatorial
identity `homogCup_leibniz` is isolated into task `cup-4-1-1`. -/

/-- `Fin.partialProd` commutes with a cardinality-preserving `Fin.cast`
reindexing of its argument. Used to match the `(∂a)∪b` term across the
`(p+1)+q = p+q+1` reindexing in the transport of the Leibniz rule. -/
theorem partialProd_cast {M : Type*} [Monoid M] {m n : ℕ} (h : m = n) (g : Fin n → M) :
    Fin.partialProd (fun j : Fin m => g (Fin.cast h j))
      = fun i : Fin (m + 1) => Fin.partialProd g (Fin.cast (by rw [h]) i) := by
  subst h
  simp

/-- The homogeneous cup product of homogeneous cochains is homogeneous. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
theorem isHomogeneous_homogCup (A B : Rep k G) (p q : ℕ)
    (a : (Fin (p + 1) → G) → A) (b : (Fin (q + 1) → G) → B)
    (ha : IsHomogeneous A a) (hb : IsHomogeneous B b) :
    IsHomogeneous (A ⊗ B) (homogCup A B p q a b) := by
  intro τ g
  simp only [homogCup]
  rw [ha τ (fun i => g (Fin.castLE (by omega) i)),
    hb τ (fun j => g (Fin.natAdd p j)), Rep.tensor_ρ, Representation.tprod_apply,
    TensorProduct.map_tmul]

/-- The homogeneous differential preserves homogeneity. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
theorem isHomogeneous_homogD (A : Rep k G) (n : ℕ) (f : (Fin (n + 1) → G) → A)
    (hf : IsHomogeneous A f) : IsHomogeneous A (homogD A n f) := by
  intro τ g
  simp only [homogD, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact hf τ (fun j => g (i.succAbove j))

/-- Value of `Fin.succAbove`: it inserts a hole at `p`, keeping indices below `p`
and shifting indices `≥ p` up by one. This scalar description lets us discharge
the coordinate bookkeeping of the homogeneous Leibniz rule with `omega`. -/
private theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rcases lt_or_ge (i : ℕ) (p : ℕ) with h | h
  · have hc : Fin.castSucc i < p := by rw [Fin.lt_def]; simpa using h
    rw [Fin.succAbove_of_castSucc_lt _ _ hc, Fin.val_castSucc, ite_eq_left h]
  · have hc : p ≤ Fin.castSucc i := by rw [Fin.le_def]; simpa using h
    rw [Fin.succAbove_of_le_castSucc _ _ hc, Fin.val_succ, ite_eq_right (not_lt.mpr h)]

-- PORT (PORT_STANDARD.md rule 7, proof of 101 lines — the > 100 threshold, so an extraction
-- attempt is mandatory).  Is the length necessary?  Yes: this is the combinatorial core of
-- `cup:leibniz`.  The alternating sum of `p+q+2` faces is split into the `a`-block and the
-- `b`-block (`Fin.sum_univ_add`), each block is matched termwise with a cup of a differential
-- (which costs one `Fin`-index identity per block, all of them `Fin.ext`/`omega` after
-- `val_succAbove`), and the two seam faces are shown to cancel.  Every step is one of those three
-- kinds; there is no shorter route through Mathlib, which has no `homogD`/`homogCup`.
-- Is there a general lemma to extract, or a construction to fix?  The extraction that was
-- available has been done: `port-source` proved the *same* identity a second time, 139 lines, as
-- `groupCohomology.TateExplicitHomog.homogD_homogCup`; that module now imports this one and
-- derives its
-- (pointwise, `Fin.cast`-ed) form from this lemma in three lines.  Splitting this proof further
-- would only name the two block-matching steps, whose statements are longer than their proofs.
-- Is the strategy suboptimal or circular?  Not circular — `homogD`, `homogCup` and the private
-- `val_succAbove` are all defined before it and none is proved from it.
/-- **Homogeneous Leibniz rule** — the combinatorial core of `cup:leibniz`.
On the homogeneous complex the differential is the plain alternating sum
`homogD` and the cup product `homogCup` carries no twisting prefactor, so the
identity holds for arbitrary set-functions `a`, `b` (no equivariance needed):
```
∂(a ∪ b) = (∂a) ∪ b + (−1)ᵖ · a ∪ (∂b),
```
the first summand reindexed from degree `(p+1)+q+1` onto `p+q+2` by `Fin.cast`.
Proof deferred to task `cup-4-1-1`. -/
-- blueprint.tex cup:leibniz (Prop. 2.3), homogeneous form
theorem homogCup_leibniz (A B : Rep k G) (p q : ℕ)
    (a : (Fin (p + 1) → G) → A) (b : (Fin (q + 1) → G) → B) :
    homogD (A ⊗ B) (p + q) (homogCup A B p q a b)
      = (fun g : Fin (p + q + 2) → G =>
          homogCup A B (p + 1) q (homogD A p a) b
            (fun i => g (Fin.cast (by omega : (p + 1) + q + 1 = p + q + 2) i)))
        + (-1 : k) ^ p • homogCup A B p (q + 1) a (homogD B q b) := by
  funext g
  simp only [homogD, homogCup, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply]
  rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.smul_sum]
  simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have hc : (p + 1) + (q + 1) = p + q + 2 := by omega
  have hsplit : ∀ {M : Type u} [AddCommMonoid M] (L : Fin (p + q + 2) → M),
      (∑ x, L x)
        = (∑ i : Fin (p + 1), L (Fin.cast hc (Fin.castAdd (q + 1) i)))
          + ∑ j : Fin (q + 1), L (Fin.cast hc (Fin.natAdd (p + 1) j)) := by
    intro M _ L
    rw [Fintype.sum_equiv (finCongr hc).symm L (fun y => L (Fin.cast hc y))
        (fun x => rfl), Fin.sum_univ_add]
  rw [hsplit]
  conv_rhs => lhs; rw [Fin.sum_univ_castSucc]
  conv_rhs => rhs; rw [Fin.sum_univ_succ]
  -- `SA`: the `i ≤ p` faces of the LHS match the `∂a ∪ b` sum termwise.
  have hSAterm : ∀ i : Fin (p + 1),
      (-1 : k) ^ (Fin.cast hc (Fin.castAdd (q + 1) i) : ℕ) •
          ((a fun l : Fin (p + 1) =>
            g ((Fin.cast hc (Fin.castAdd (q + 1) i)).succAbove (Fin.castLE (by omega) l)))
          ⊗ₜ[k] (b fun m : Fin (q + 1) =>
            g ((Fin.cast hc (Fin.castAdd (q + 1) i)).succAbove (Fin.natAdd p m))))
        = ((-1 : k) ^ (i.castSucc : ℕ) •
            a fun l : Fin (p + 1) =>
              g (Fin.cast (by omega) (Fin.castLE (by omega) (i.castSucc.succAbove l))))
            ⊗ₜ[k] (b fun m : Fin (q + 1) =>
              g (Fin.cast (by omega) (Fin.natAdd (p + 1) m))) := by
    intro i
    have esign : (Fin.cast hc (Fin.castAdd (q + 1) i) : ℕ) = (i.castSucc : ℕ) := by simp
    have ea : (fun l : Fin (p + 1) =>
          g ((Fin.cast hc (Fin.castAdd (q + 1) i)).succAbove (Fin.castLE (by omega) l)))
        = (fun l : Fin (p + 1) =>
          g (Fin.cast (by omega) (Fin.castLE (by omega) (i.castSucc.succAbove l)))) := by
      funext l; congr 1; apply Fin.ext
      -- BUMP (A.3-style): `simp only` now closes the goal outright.
      simp only [val_succAbove, Fin.val_cast, Fin.val_castAdd, Fin.val_castLE, Fin.val_castSucc]
    have eb : (fun m : Fin (q + 1) =>
          g ((Fin.cast hc (Fin.castAdd (q + 1) i)).succAbove (Fin.natAdd p m)))
        = (fun m : Fin (q + 1) => g (Fin.cast (by omega) (Fin.natAdd (p + 1) m))) := by
      funext m; congr 1
      rw [Fin.succAbove_of_le_castSucc]
      · apply Fin.ext; simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]; omega
      · rw [Fin.le_def]
        simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd]
        have := i.isLt; omega
    rw [esign, ea, eb]
    exact TensorProduct.smul_tmul' _ _ _
  -- `SB`: the `i ≥ p+1` faces match `(-1)^p • a ∪ ∂b` termwise.
  have hSBterm : ∀ j : Fin (q + 1),
      (-1 : k) ^ (Fin.cast hc (Fin.natAdd (p + 1) j) : ℕ) •
          ((a fun l : Fin (p + 1) =>
            g ((Fin.cast hc (Fin.natAdd (p + 1) j)).succAbove (Fin.castLE (by omega) l)))
          ⊗ₜ[k] (b fun m : Fin (q + 1) =>
            g ((Fin.cast hc (Fin.natAdd (p + 1) j)).succAbove (Fin.natAdd p m))))
        = (-1 : k) ^ p •
            (((-1 : k) ^ (j.succ : ℕ) • a fun l : Fin (p + 1) => g (Fin.castLE (by omega) l))
              ⊗ₜ[k] (b fun m : Fin (q + 1) => g (Fin.natAdd p (j.succ.succAbove m)))) := by
    intro j
    have ea : (fun l : Fin (p + 1) =>
          g ((Fin.cast hc (Fin.natAdd (p + 1) j)).succAbove (Fin.castLE (by omega) l)))
        = (fun l : Fin (p + 1) => g (Fin.castLE (by omega) l)) := by
      funext l; congr 1; apply Fin.ext
      simp only [val_succAbove, Fin.val_cast, Fin.val_natAdd, Fin.val_castLE]
      have := l.isLt; have := j.isLt; split_ifs <;> omega
    have eb : (fun m : Fin (q + 1) =>
          g ((Fin.cast hc (Fin.natAdd (p + 1) j)).succAbove (Fin.natAdd p m)))
        = (fun m : Fin (q + 1) => g (Fin.natAdd p (j.succ.succAbove m))) := by
      funext m; congr 1; apply Fin.ext
      simp only [val_succAbove, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
      have := m.isLt; have := j.isLt; split_ifs <;> omega
    have hval : (Fin.cast hc (Fin.natAdd (p + 1) j) : ℕ) = p + (j.succ : ℕ) := by
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
    rw [ea, eb, hval, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul, ← pow_add]
  -- The two boundary faces cancel.
  have hcancel :
      (((-1 : k) ^ (Fin.last (p + 1) : ℕ) •
          a fun l : Fin (p + 1) =>
            g (Fin.cast (by omega) (Fin.castLE (by omega) ((Fin.last (p + 1)).succAbove l))))
          ⊗ₜ[k] (b fun m : Fin (q + 1) => g (Fin.cast (by omega) (Fin.natAdd (p + 1) m))))
        + (-1 : k) ^ p •
            (((-1 : k) ^ ((0 : Fin (q + 2)) : ℕ) •
                a fun l : Fin (p + 1) => g (Fin.castLE (by omega) l))
              ⊗ₜ[k] (b fun m : Fin (q + 1) => g (Fin.natAdd p (Fin.succAbove 0 m)))) = 0 := by
    have eaR : (fun l : Fin (p + 1) =>
          g (Fin.cast (by omega) (Fin.castLE (by omega) ((Fin.last (p + 1)).succAbove l))))
        = (fun l : Fin (p + 1) => g (Fin.castLE (by omega) l)) := by
      funext l; congr 1; apply Fin.ext
      simp only [Fin.succAbove_last, Fin.val_cast, Fin.val_castLE, Fin.val_castSucc]
    have ebR : (fun m : Fin (q + 1) => g (Fin.cast (by omega) (Fin.natAdd (p + 1) m)))
        = (fun m : Fin (q + 1) => g (Fin.natAdd p (Fin.succAbove 0 m))) := by
      funext m; congr 1; apply Fin.ext
      simp only [Fin.succAbove_zero, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
    rw [eaR, ebR, TensorProduct.smul_tmul', smul_smul, ← TensorProduct.add_tmul, ← add_smul]
    rw [show ((-1 : k) ^ (Fin.last (p + 1) : ℕ)
          + (-1 : k) ^ p * (-1 : k) ^ ((0 : Fin (q + 2)) : ℕ)) = 0 by
        rw [Fin.val_last, Fin.val_zero, pow_succ]; ring]
    rw [zero_smul, TensorProduct.zero_tmul]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hSAterm i),
    Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hSBterm j),
    eq_neg_of_add_eq_zero_left hcancel]
  abel

/-- **Leibniz rule** (`cup:leibniz`). For `a ∈ Cᵖ(G,A)` and `b ∈ Cᵍ(G,B)`,
```
∂(a ∪ b) = (∂a) ∪ b + (−1)ᵖ · a ∪ (∂b).
```
The first summand has native degree `(p+1)+q`; it is reindexed onto
`Fin (p+q+1)` by `Fin.cast`. The second summand has degree `p+(q+1)`, which is
definitionally `p+q+1`, so it needs no cast. -/
-- blueprint.tex cup:leibniz (Prop. 2.3)
theorem cupCochain_leibniz (A B : Rep k G) (p q : ℕ)
    (a : (Fin p → G) → A) (b : (Fin q → G) → B) :
    (inhomogeneousCochains.d (A ⊗ B) (p + q)).hom (cupCochain A B p q a b)
      = (fun g : Fin (p + q + 1) → G =>
          cupCochain A B (p + 1) q ((inhomogeneousCochains.d A p).hom a) b
            (fun i => g (Fin.cast (by omega : (p + 1) + q = p + q + 1) i)))
        + (-1 : k) ^ p •
          cupCochain A B p (q + 1) a ((inhomogeneousCochains.d B q).hom b) := by
  -- Lift `a`, `b` to homogeneous cochains via `Psi`; `Phi` inverts `Psi`.
  have hah : IsHomogeneous A (Psi A p a) := isHomogeneous_Psi A p a
  have hbh : IsHomogeneous B (Psi B q b) := isHomogeneous_Psi B q b
  set a' := Psi A p a with ha'def
  set b' := Psi B q b with hb'def
  have ha' : Phi A p a' = a := Phi_Psi A p a
  have hb' : Phi B q b' = b := Phi_Psi B q b
  have hcuph : IsHomogeneous (A ⊗ B) (homogCup A B p q a' b') :=
    isHomogeneous_homogCup A B p q a' b' hah hbh
  -- Transport the differential/cup to the homogeneous complex and apply the
  -- homogeneous Leibniz identity.
  rw [← ha', ← hb', Phi_homogCup A B p q a' b' hbh,
    ← Phi_homogD (A ⊗ B) (p + q) (homogCup A B p q a' b') hcuph,
    homogCup_leibniz A B p q a' b', map_add, map_smul]
  have hDbh : IsHomogeneous B (homogD B q b') := isHomogeneous_homogD B q b' hbh
  -- The `(∂a)∪b` term (first summand) as an inhomogeneous cochain.
  have E1 : cupCochain A B (p + 1) q ((inhomogeneousCochains.d A p).hom (Phi A p a')) (Phi B q b')
      = Phi (A ⊗ B) (p + 1 + q) (homogCup A B (p + 1) q (homogD A p a') b') := by
    rw [← Phi_homogD A p a' hah, Phi_homogCup A B (p + 1) q (homogD A p a') b' hbh]
  -- The `a∪(∂b)` term (second summand) as an inhomogeneous cochain.
  have HST : Phi (A ⊗ B) (p + (q + 1)) (homogCup A B p (q + 1) a' (homogD B q b'))
      = cupCochain A B p (q + 1) (Phi A p a') ((inhomogeneousCochains.d B q).hom (Phi B q b')) := by
    rw [← Phi_homogD B q b' hbh, Phi_homogCup A B p (q + 1) a' (homogD B q b') hDbh]
  congr 1
  · -- first summand: `Phi FT = (∂a)∪b` reindexed
    funext g
    rw [E1]
    simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    exact (partialProd_cast (by omega) g).symm
  · -- second summand: `Phi ST = a∪(∂b)`
    exact congrArg (fun z => (-1 : k) ^ p • z) HST

/-- **Descent, cocycle case** (`cup:leibniz`). If `a` and `b` are cocycles then
`a ∪ b` is a cocycle. Immediate from `cupCochain_leibniz`. -/
-- blueprint.tex cup:leibniz (Prop. 2.3), descent to cohomology
theorem cupCochain_cocycle (A B : Rep k G) (p q : ℕ)
    (a : (Fin p → G) → A) (b : (Fin q → G) → B)
    (ha : (inhomogeneousCochains.d A p).hom a = 0)
    (hb : (inhomogeneousCochains.d B q).hom b = 0) :
    (inhomogeneousCochains.d (A ⊗ B) (p + q)).hom (cupCochain A B p q a b) = 0 := by
  rw [cupCochain_leibniz, ha, hb]
  ext g
  simp only [Pi.add_apply, map_zero, LinearMap.zero_apply,
    Pi.zero_apply, smul_zero, add_zero]
  rfl

/-- **Descent, right-coboundary case** (`cup:leibniz`). Cupping a cocycle `a`
with a coboundary `∂b` gives a coboundary: `a ∪ ∂b = (−1)ᵖ · ∂(a ∪ b)`. -/
-- blueprint.tex cup:leibniz (Prop. 2.3), descent to cohomology
theorem cupCochain_coboundary_right (A B : Rep k G) (p q : ℕ)
    (a : (Fin p → G) → A) (b : (Fin q → G) → B)
    (ha : (inhomogeneousCochains.d A p).hom a = 0) :
    cupCochain A B p (q + 1) a ((inhomogeneousCochains.d B q).hom b)
      = (-1 : k) ^ p •
          (inhomogeneousCochains.d (A ⊗ B) (p + q)).hom (cupCochain A B p q a b) := by
  rw [cupCochain_leibniz, ha]
  funext g
  simp only [map_zero, LinearMap.zero_apply, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, zero_add, smul_smul, ← pow_add]
  rw [show p + p = 2 * p by ring, pow_mul]
  simp

/-- **Descent, left-coboundary case** (`cup:leibniz`). Cupping a coboundary `∂a`
with a cocycle `b` gives a coboundary: `(∂a) ∪ b = ∂(a ∪ b)`. Both sides live in
degree `p+q+1`; the left side's native degree `(p+1)+q` is reindexed by
`Fin.cast`. -/
-- blueprint.tex cup:leibniz (Prop. 2.3), descent to cohomology
theorem cupCochain_coboundary_left (A B : Rep k G) (p q : ℕ)
    (a : (Fin p → G) → A) (b : (Fin q → G) → B)
    (hb : (inhomogeneousCochains.d B q).hom b = 0) :
    (fun g : Fin (p + q + 1) → G =>
        cupCochain A B (p + 1) q ((inhomogeneousCochains.d A p).hom a) b
          (fun i => g (Fin.cast (by omega : (p + 1) + q = p + q + 1) i)))
      = (inhomogeneousCochains.d (A ⊗ B) (p + q)).hom (cupCochain A B p q a b) := by
  rw [cupCochain_leibniz, hb]
  simp

end groupCohomology
