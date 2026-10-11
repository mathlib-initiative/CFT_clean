/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Diagonal

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalComposite

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChainPlusMinus

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChainPlusMinusBoundary

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalNegPos

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalNegNeg

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMinusPlusBoundary

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedRHS

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedLHS

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedCancel

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedBridge

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalCornerBridge

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalCornerBridgeRHS1

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalNegEdgeBridge

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedAW

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedCancelMinusPlus


/-!
# Chain identity of the diagonal approximation (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof of the chain identity `eq:cup-diag-chain`).

This module holds the six sign-range branch verifications of the chain identity
for the assembled family `groupCohomology.diagonalφ` (defined in `CFT/Cup/Diagonal.lean`),
their dispatcher `groupCohomology.diagonalφ_chain`, and the existence assembly
`groupCohomology.exists_diagonalApprox`.

## Why these live here (import discipline)

The residual τ-sum proofs of the branch identities must cite the composite
expansion lemmas that live in the *downstream* modules `DiagonalComposite`,
`DiagonalChainPlusMinus`, `DiagonalNegPos`, `DiagonalMinusPlusBoundary`, … — all
of which begin with `import groupCohomology.Diagonal`. Keeping the branch identities in
`Diagonal.lean` would make those citations a circular import. Relocating the
consumers here (a module that imports both `Diagonal` and every composite file)
breaks the cycle, so each leaf proof can `rw`/`exact` the composite lemmas
directly. This module changes no proof content — only file location; every
`sorry -- proof: <task-id>` marker is preserved verbatim.

## Main declarations

* `groupCohomology.diagonalφ_chain_pos / _neg / _plusMinus / _posNeg / _minusPlus /
  _negPos` — the six sign-range branch verifications.
* `groupCohomology.diagonalφ_chain` — the assembled chain identity for all `p, q ∈ ℤ`.
* `groupCohomology.exists_diagonalApprox` — existence of a `DiagonalApprox`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

/-! ### BUMP (B.1) helpers

`MonoidAlgebra` is a one-field structure post-bump, so the `Finsupp` lemmas
`Finsupp.smul_single_one`, `Finsupp.mapDomain_finsetSum`, `Finsupp.mapDomain_id` and
`Finsupp.lmapDomain_apply` no longer apply to the `k[Fin n → H]` carriers of
`Rep.ofMulAction`. Mathlib has no `ma_smul_single_one` / `mapDomain_finsetSum` /
`mapDomain_id` / `mapDomainLinearMap_apply` at `b0df0c4b`; these four are the local stand-ins
(proof-level only; every statement below is translated per BUMP.md B.1). -/
section BumpHelpers
variable {k : Type*} [CommRing k]

lemma ma_smul_single_one {M : Type*} (m : M) (r : k) :
    r • (MonoidAlgebra.single m (1 : k) : MonoidAlgebra k M) = MonoidAlgebra.single m r := by
  rw [MonoidAlgebra.smul_single', mul_one]

lemma ma_mapDomain_finsetSum {M N ι : Type*} (f : M → N) (s : Finset ι)
    (v : ι → MonoidAlgebra k M) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, v i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (v i) :=
  map_sum (MonoidAlgebra.mapDomainLinearMap k k f) v s

lemma ma_mapDomain_id {M : Type*} (x : MonoidAlgebra k M) :
    MonoidAlgebra.mapDomain id x = x := by
  ext; simp [Finsupp.mapDomain_id]

lemma ma_mapDomainLinearMap_apply {M N : Type*} (f : M → N) (x : MonoidAlgebra k M) :
    MonoidAlgebra.mapDomainLinearMap k k f x = MonoidAlgebra.mapDomain f x := rfl

end BumpHelpers

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteDiagonalChain : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

section Assembly

variable [DecidableEq H]

local notation3 "H¹₀" =>
  (((classifyingSpaceUniversalCover H).obj (Opposite.op (SimplexCategory.mk 0))).V)

/-- **Basis-single extensionality out of a term of `X`.** Two morphisms out of the degree-`n`
term `(X).X n` agree once they agree on every permutation-basis single
`(termIso k H n).inv (single c 1)`. This is the ext preamble shared by the branch
verifications below (cancel `termIso.symm`, `Rep.hom_ext`, `MonoidAlgebra.lhom_ext'`,
`LinearMap.ext_ring`). -/
private lemma termIso_inv_single_hom_ext {n : ℤ} {Y : Rep k H} {f g : (X).X n ⟶ Y}
    (h : ∀ c : Fin (termEntries n) → H,
      f.hom ((termIso k H n).inv.hom (MonoidAlgebra.single c 1))
        = g.hom ((termIso k H n).inv.hom (MonoidAlgebra.single c 1))) : f = g := by
  rw [← Iso.cancel_iso_hom_left (termIso k H n).symm]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply MonoidAlgebra.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  simpa only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Iso.symm_hom, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply] using h c

/-- Value of `Fin.succAbove` as an explicit `if`, for combinatorial computations. -/
private lemma val_succAbove_eq {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    ((p.succAbove i : Fin (n + 1)) : ℕ)
      = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rcases lt_or_ge (Fin.castSucc i) p with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, ite_eq_left]
    simpa [Fin.lt_def, Fin.val_castSucc] using h
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ, ite_eq_right]
    simp only [Fin.le_def, Fin.val_castSucc] at h; omega

/-! ### `Fin.append` / `Fin.insertNth` value-congruence helpers

Value-level congruences for `Fin.append`/`Fin.insertNth` across arity equalities: blocks
agreeing value-wise and indices with equal underlying values give equal entries. -/

/-- `Fin.append` congruence across an arity equality of the front block. -/
private lemma fin_append_congr_left {α : Type*} {n n' m : ℕ} (a : Fin n → α)
    (a' : Fin n' → α) (t : Fin m → α) (J : Fin (n + m)) (J' : Fin (n' + m)) (hn : n = n')
    (hJ : (J : ℕ) = (J' : ℕ)) (ha : ∀ (v : ℕ) (h : v < n) (h' : v < n'), a ⟨v, h⟩ = a' ⟨v, h'⟩) :
    Fin.append a t J = Fin.append a' t J' := by
  subst hn
  have haa : a = a' := funext fun v => ha v.1 v.2 v.2
  rw [haa, (Fin.ext hJ : J = J')]

/-- `Fin.append` congruence across an arity equality of the back block. -/
private lemma fin_append_congr_right {α : Type*} {a b b' : ℕ} (v : Fin a → α) (w : Fin b → α)
    (w' : Fin b' → α) (J : Fin (a + b)) (J' : Fin (a + b')) (hb : b = b')
    (hJ : (J : ℕ) = (J' : ℕ)) (hw : ∀ (u : ℕ) (h : u < b) (h' : u < b'), w ⟨u, h⟩ = w' ⟨u, h'⟩) :
    Fin.append v w J = Fin.append v w' J' := by
  subst hb
  have hww : w = w' := funext fun u => hw u.1 u.2 u.2
  rw [hww, (Fin.ext hJ : J = J')]

/-- `Fin.append` congruence across arity equalities of both blocks. -/
private lemma fin_append_congr {α : Type*} {n n' m m' : ℕ} (a : Fin n → α) (a' : Fin n' → α)
    (t : Fin m → α) (t' : Fin m' → α) (J : Fin (n + m)) (J' : Fin (n' + m'))
    (hn : n = n') (hm : m = m') (hJ : (J : ℕ) = (J' : ℕ))
    (ha : ∀ (v : ℕ) (h : v < n) (h' : v < n'), a (Fin.mk v h) = a' (Fin.mk v h'))
    (ht : ∀ (v : ℕ) (h : v < m) (h' : v < m'), t (Fin.mk v h) = t' (Fin.mk v h')) :
    Fin.append a t J = Fin.append a' t' J' := by
  subst hn; subst hm
  have haa : a = a' := funext fun v => ha v.1 v.2 v.2
  have htt : t = t' := funext fun v => ht v.1 v.2 v.2
  rw [haa, htt, (Fin.ext hJ : J = J')]

/-- `Fin.insertNth` congruence across an arity equality. -/
private lemma fin_insertNth_congr {α : Type*} {n n' : ℕ} (p : Fin (n + 1)) (p' : Fin (n' + 1))
    (x : α) (f : Fin n → α) (f' : Fin n' → α) (J : Fin (n + 1)) (J' : Fin (n' + 1))
    (hn : n = n') (hp : (p : ℕ) = (p' : ℕ)) (hJ : (J : ℕ) = (J' : ℕ))
    (hf : ∀ (v : ℕ) (h : v < n) (h' : v < n'), f (Fin.mk v h) = f' (Fin.mk v h')) :
    (Fin.insertNth p x f : Fin (n + 1) → α) J = (Fin.insertNth p' x f' : Fin (n' + 1) → α) J' := by
  subst hn
  have hpp : p = p' := Fin.ext hp
  have hff : f = f' := funext fun v => hf v.1 v.2 v.2
  have hJJ : J = J' := Fin.ext hJ
  rw [hpp, hff, hJJ]

/-- `Fin.insertNth` congruence for value-matched tails of possibly different arities. -/
private lemma fin_insertNth_congr_val {α : Type*} {N M : ℕ} (t : α) (P : Fin (N + 1))
    (P' : Fin (M + 1)) (cc : Fin N → α) (cc' : Fin M → α) (j : Fin (N + 1)) (j' : Fin (M + 1))
    (hP : (P : ℕ) = (P' : ℕ)) (hj : (j : ℕ) = (j' : ℕ))
    (hcc : ∀ (a : Fin N) (a' : Fin M), (a : ℕ) = (a' : ℕ) → cc a = cc' a') :
    (Fin.insertNth P t cc : Fin (N + 1) → α) j = (Fin.insertNth P' t cc' : Fin (M + 1) → α) j' := by
  by_cases hjp : (j : ℕ) = (P : ℕ)
  · have e1 : j = P := Fin.ext hjp
    have e2 : j' = P' := Fin.ext (by omega)
    subst e1 e2
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := P)
      (by intro h; exact hjp (by rw [h]))
    obtain ⟨z', hz'⟩ := Fin.exists_succAbove_eq (x := j') (y := P')
      (by intro h; apply hjp; have hv := congrArg Fin.val h; omega)
    rw [← hz', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    apply hcc
    have hzz : (P.succAbove z : ℕ) = (P'.succAbove z' : ℕ) := by rw [hj, hz']
    rw [val_succAbove_eq, val_succAbove_eq] at hzz
    split_ifs at hzz <;> omega

/-- `Fin.insertNth` into a `Fin.append` with a fixed front block, across an arity equality of
the back block. -/
private lemma fin_insertNth_append_congr_right {α : Type*} {a b b' : ℕ} (P : Fin (a + b + 1))
    (P' : Fin (a + b' + 1)) (τ : α) (v : Fin a → α) (w : Fin b → α) (w' : Fin b' → α)
    (J : Fin (a + b + 1)) (J' : Fin (a + b' + 1)) (hb : b = b') (hP : (P : ℕ) = (P' : ℕ))
    (hJ : (J : ℕ) = (J' : ℕ)) (hw : ∀ (u : ℕ) (h : u < b) (h' : u < b'), w ⟨u, h⟩ = w' ⟨u, h'⟩) :
    (Fin.insertNth (α := fun _ => α) P τ (Fin.append v w) J : α)
      = (Fin.insertNth (α := fun _ => α) P' τ (Fin.append v w') J' : α) := by
  subst hb
  have hww : w = w' := funext fun u => hw u.1 u.2 u.2
  rw [hww, (Fin.ext hP : P = P'), (Fin.ext hJ : J = J')]


omit [Finite H] [DecidableEq H] in
/-- **Pure Alexander–Whitney `Finset.sum` cancellation** (the combinatorial core of
the positive-branch chain identity `diagonalφ_chain_pos`).

On the free permutation modules, after transport, the chain identity reduces to a
pure equality of `Finset.sum`s of tensors of basis singles over `Fin (P+Q+2)`
face-drop indices.  The Alexander–Whitney matching: the LHS face-drop sum splits
into the front block (`x = 0..P`, matching `∂⊗1` on the first factor) and the back
block (`x = P+1..P+Q+1`, matching `1⊗∂` on the second factor with the `(-1)^P`
realignment); the two RHS "shared middle vertex" boundary terms (drop `c_{P+1}`
from the front vs. drop `c_P` from the back) cancel because their signs are
`(-1)^{P+1}` and `(-1)^P`.

blueprint.tex `cup:tate` (proof, positive degree formula, ~line 2036). -/
-- Long proof (123 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: four face families (two RHS splits at the shared middle
--   vertex, LHS front/back reindex) are matched explicitly.
-- * A general lemma to extract, or a construction to fix? Extraction attempt: the middle-vertex
--   split is already `phiNonneg` helper lemmas above; what is left is the per-family
--   `Fintype.sum_equiv` matching, each step used once.
-- * Suboptimal or circular? Not circular (uses only the face lemmas above); strategy is the
--   blueprint's.
lemma diagonalφ_chain_pos_faceSum (P Q : ℕ) {M : ℕ} (c : Fin M → H)
    (hM : P + Q + 1 + 1 = M) :
    (∑ x : Fin (P + Q + 1 + 1),
        (MonoidAlgebra.single (phiNonnegBasis (H := H) P Q
              ((fun i => c (Fin.cast hM i)) ∘ x.succAbove)).1
            ((1 : k) * (-1 : k) ^ (x : ℕ))
          ⊗ₜ[k] MonoidAlgebra.single (phiNonnegBasis (H := H) P Q
              ((fun i => c (Fin.cast hM i)) ∘ x.succAbove)).2 (1 : k)
          : (Rep.ofMulAction k H (Fin (P + 1) → H) ⊗
              Rep.ofMulAction k H (Fin (Q + 1) → H) : Rep k H)))
      = (∑ i : Fin (P + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
            MonoidAlgebra.single (faceDrop (H := H) i
              (phiNonnegBasis (H := H) (P + 1) Q
                (fun j => c (Fin.cast hM (Fin.cast (by omega) j)))).1) (1 : k))
          ⊗ₜ[k] MonoidAlgebra.single (phiNonnegBasis (H := H) (P + 1) Q
              (fun j => c (Fin.cast hM (Fin.cast (by omega) j)))).2 (1 : k)
        + ((Int.negOnePow (P : ℤ) : ℤ)) •
          (MonoidAlgebra.single (phiNonnegBasis (H := H) P (Q + 1)
              (fun j => c (Fin.cast hM (Fin.cast (by omega) j)))).1 (1 : k)
            ⊗ₜ[k] (∑ i : Fin (Q + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
              MonoidAlgebra.single (faceDrop (H := H) i
                (phiNonnegBasis (H := H) P (Q + 1)
                  (fun j => c (Fin.cast hM (Fin.cast (by omega) j)))).2) (1 : k))) := by
  subst hM
  simp only [Fin.cast_refl, Function.comp_def, id_eq]
  have hsign : ∀ (a : Fin (P + 1) → H) (n : ℕ),
      MonoidAlgebra.single (R := k) a ((-1 : k) ^ n) = (-1 : k) ^ n • MonoidAlgebra.single a
          (1 : k) := by
    intro a n; rw [ma_smul_single_one]
  simp only [one_mul, hsign, ← TensorProduct.smul_tmul', TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    Int.cast_negOnePow_natCast]
  rw [← Int.cast_smul_eq_zsmul (R := k)]
  simp only [Finset.smul_sum, smul_smul, Int.coe_negOnePow_natCast, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  -- Abbreviate the reindexed base tuple of the RHS front-face family.
  set c1 : Fin (P + 1 + Q + 1) → H := fun j => c (Fin.cast (by omega) j) with hc1
  -- The RHS front-face summand (over `Fin (P+2)`) and back-face summand (over `Fin (Q+2)`).
  set FR1 : Fin (P + 1 + 1) → (Rep.ofMulAction k H (Fin (P + 1) → H) ⊗
      Rep.ofMulAction k H (Fin (Q + 1) → H) : Rep k H) :=
    fun i => (-1 : k) ^ (i : ℕ) •
      (MonoidAlgebra.single (faceDrop (H := H) i (phiNonnegBasis (H := H) (P + 1) Q c1).1) (1 : k)
        ⊗ₜ[k] MonoidAlgebra.single (phiNonnegBasis (H := H) (P + 1) Q c1).2 (1 : k)) with hFR1
  set FR2 : Fin (Q + 1 + 1) → (Rep.ofMulAction k H (Fin (P + 1) → H) ⊗
      Rep.ofMulAction k H (Fin (Q + 1) → H) : Rep k H) :=
    fun j => ((-1 : k) ^ P * (-1 : k) ^ (j : ℕ)) •
      (MonoidAlgebra.single (phiNonnegBasis (H := H) P (Q + 1) c).1 (1 : k)
        ⊗ₜ[k] MonoidAlgebra.single (faceDrop (H := H) j (phiNonnegBasis (H := H) P (Q + 1) c).2)
            (1 : k))
      with hFR2
  -- Split each RHS family at the shared middle vertex.
  rw [Fin.sum_univ_castSucc (f := FR1), Fin.sum_univ_succ (f := FR2)]
  -- Reindex the LHS into a front block `Fin (P+1)` and a back block `Fin (Q+1)`.
  rw [← Fin.sum_congr' _ (show (P + 1) + (Q + 1) = P + Q + 1 + 1 by omega), Fin.sum_univ_add]
  -- Cancel the two shared-middle-vertex boundary terms.
  set u := FR1 (Fin.last (P + 1)) with hu
  set w := FR2 0 with hw
  have hc0 : u + w = 0 := by
    simp only [hu, hw, hFR1, hFR2]
    have htens :
        (MonoidAlgebra.single (faceDrop (H := H) (Fin.last (P + 1))
              (phiNonnegBasis (H := H) (P + 1) Q c1).1) (1 : k)
          ⊗ₜ[k] MonoidAlgebra.single (phiNonnegBasis (H := H) (P + 1) Q c1).2 (1 : k)
          : (Rep.ofMulAction k H (Fin (P + 1) → H) ⊗
              Rep.ofMulAction k H (Fin (Q + 1) → H) : Rep k H))
        = (MonoidAlgebra.single (phiNonnegBasis (H := H) P (Q + 1) c).1 (1 : k)
            ⊗ₜ[k] MonoidAlgebra.single (faceDrop (H := H) 0 (phiNonnegBasis (H := H) P (Q + 1) c).2)
              (1 : k)) := by
      refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
      · refine congrArg (MonoidAlgebra.single · (1 : k)) ?_
        funext s
        simp only [hc1, phiNonnegBasis, faceDrop]
        congr 1
        apply Fin.ext
        have hs := s.isLt
        simp only [val_succAbove_eq, Fin.val_cast, Fin.val_castLE, Fin.val_last]
        split_ifs; omega
      · refine congrArg (MonoidAlgebra.single · (1 : k)) ?_
        funext s
        simp only [hc1, phiNonnegBasis, faceDrop]
        congr 1
        apply Fin.ext
        have hs := s.isLt
        simp only [val_succAbove_eq, Fin.val_cast, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
        omega
    rw [htens, ← add_smul]
    have hz : (-1 : k) ^ (Fin.last (P + 1) : ℕ)
          + (-1 : k) ^ P * (-1 : k) ^ ((0 : Fin (Q + 1 + 1)) : ℕ) = 0 := by
      simp only [Fin.val_last, Fin.val_zero, pow_zero, mul_one, pow_succ]
      ring
    rw [hz, zero_smul]
  conv_rhs => rw [add_assoc, ← add_assoc u w, hc0, zero_add]
  -- Match the two blocks termwise.
  congr 1
  · -- front block: LHS front-drop vs `FR1 ∘ castSucc`
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change _ = FR1 i.castSucc
    rw [hFR1]
    congr 1
    -- (the sign `(-1)^i` matches definitionally); split the tensor factors
    congr 1
    · refine congrArg (MonoidAlgebra.single · (1 : k)) ?_
      funext s
      simp only [hc1, phiNonnegBasis, faceDrop]
      congr 1
      apply Fin.ext
      have hi := i.isLt
      have hs := s.isLt
      simp only [val_succAbove_eq, Fin.val_cast, Fin.val_castAdd, Fin.val_castLE,
        Fin.val_castSucc]
    · refine congrArg (MonoidAlgebra.single · (1 : k)) ?_
      funext s
      simp only [hc1, phiNonnegBasis]
      congr 1
      apply Fin.ext
      have hi := i.isLt
      have hs := s.isLt
      simp only [val_succAbove_eq, Fin.val_cast, Fin.val_castAdd]
      split_ifs <;> omega
  · -- back block: LHS back-drop vs `FR2 ∘ succ`
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change _ = FR2 j.succ
    rw [hFR2]
    congr 1
    · -- signs: `(-1)^(P+1+j) = (-1)^P * (-1)^(j+1)`
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ, pow_add, pow_succ]
      ring
    · congr 1
      · refine congrArg (MonoidAlgebra.single · (1 : k)) ?_
        funext s
        simp only [phiNonnegBasis]
        congr 1
        apply Fin.ext
        have hj := j.isLt
        have hs := s.isLt
        simp only [val_succAbove_eq, Fin.val_cast, Fin.val_natAdd, Fin.val_castLE]
        split_ifs <;> omega
      · refine congrArg (MonoidAlgebra.single · (1 : k)) ?_
        funext s
        simp only [phiNonnegBasis, faceDrop]
        congr 1
        apply Fin.ext
        have hj := j.isLt
        have hs := s.isLt
        simp only [val_succAbove_eq, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
        split_ifs <;> omega

/-- **The chain identity `eq:cup-diag-chain`, restricted to the range `p, q ≥ 0`**
(the positive branch `phiNonneg` of `diagonalφ`).  At the boundaries `p = 0` /
`q = 0` the neighbours `(p+1, q)`, `(p, q+1)` and the degree `p+q` all stay in the
same branch, so this range is self-contained.

blueprint.tex `cup:tate` (proof, positive degree formula). -/
-- Long proof (115 lines, was 123), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: three `phiNonneg` occurrences are reduced to the ℕ-cast
--   frame, then the four component lemmas fire.
-- * A general lemma to extract, or a construction to fix? Extraction: the AW identity itself is
--   `diagonalφ_chain_pos_faceSum`; the remaining length is the ℤ→ℕ degree normalization plus the
--   shared `termIso`-basis-single ext preamble (`termIso_inv_single_hom_ext`).
-- * Suboptimal or circular? Strategy as blueprint; not circular.
theorem diagonalφ_chain_pos (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  -- Reduce all three `diagonalφ` occurrences to their `phiNonneg` branch; the
  -- remaining goal is the Alexander–Whitney combinatorial identity for the
  -- front/back split against the standard-resolution differential.
  rw [diagonalφ_pos k H p q hp hq,
      diagonalφ_pos k H (p + 1) q (by omega) hq,
      diagonalφ_pos k H p (q + 1) hp (by omega)]
  -- Put the degrees in explicit `ℕ`-cast form so that the domain permutation
  -- modules reduce (`termEntries`) and the four component lemmas apply:
  --   * LHS `X.d ≫ phiNonneg P Q`            → `d_comp_phiNonneg_termIso_inv_single`;
  --   * RHS term1 `phiNonneg (P+1) Q ≫ (∂⊗1)` → `phiNonneg_comp_dTensorOne_termIso_inv_single`;
  --   * RHS term2 `phiNonneg P (Q+1) ≫ (1⊗∂)` → `phiNonneg_comp_oneTensorD_termIso_inv_single`.
  -- What remains is the Alexander–Whitney combinatorial `Finset.sum` identity over
  -- `Fin (P+Q+2)` face-drop indices (shared-middle-vertex cancellation + `(-1)^P`
  -- realignment), after reducing the morphism equation to permutation-basis
  -- singles via `Rep.hom_ext`/`Finsupp` extensionality and discharging the
  -- `reindexDiag`/`eqToHom` transport.
  obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨Q, rfl⟩ := Int.eq_ofNat_of_zero_le hq
  simp only [Int.toNat_natCast]
  -- Normalise the `Int.toNat` degrees to clean `ℕ`-casts *while `reindexDiag` is
  -- still folded*.  `reindexDiag`'s result type `X A' ⟶ X B' ⊗ X C'` does not
  -- mention the consumed input degree `A`, so `change` (defeq) can relabel the
  -- whole `reindexDiag` application — including its otherwise `Int.toNat`-shaped
  -- input degree `A` — to the clean form.  Doing this now means every downstream
  -- `X.d`/`termIso` degree is already `↑(P+1)`/`↑(Q+1)`, so the component helpers
  -- match under ordinary `rw` (after unfolding, those degrees sit in dependent
  -- type-index position where neither `rw` nor `simp` can rewrite them).
  conv in (reindexDiag k H _ _ _ (phiNonneg k H (Int.toNat ((P : ℤ) + 1)) Q)) =>
    change reindexDiag k H (by omega) (by omega) (by omega) (phiNonneg k H (P + 1) Q)
  conv in (reindexDiag k H _ _ _ (phiNonneg k H P (Int.toNat ((Q : ℤ) + 1)))) =>
    change reindexDiag k H (by omega) (by omega) (by omega) (phiNonneg k H P (Q + 1))
  refine termIso_inv_single_hom_ext k H fun c => ?_
  simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply]
  -- Reduced to the element-level Alexander–Whitney identity on the permutation
  -- basis single `termIso.inv (single c 1)`, `c : Fin (termEntries (↑P+↑Q+1)) → H`.
  -- The three legs are: LHS `reindexDiag (phiNonneg P Q)` ∘ `X.d` (matched by
  -- `d_comp_phiNonneg_termIso_inv_single`), RHS1 `(∂⊗1)` ∘ `reindexDiag (phiNonneg
  -- (P+1) Q)` ∘ `eqToHom` (matched by `phiNonneg_comp_dTensorOne_termIso_inv_single`),
  -- RHS2 `(-1)^P • (1⊗∂)` ∘ `reindexDiag (phiNonneg P (Q+1))` ∘ `eqToHom` (matched by
  -- `phiNonneg_comp_oneTensorD_termIso_inv_single`).  Remaining: reconcile the
  -- `reindexDiag`/`eqToHom`/degree-cast (`↑P+↑Q` vs `↑(P+Q)`) transports so the four
  -- helpers apply, then the pure `Finset.sum` cancellation over `Fin (P+Q+2)`.
  -- Unfold `reindexDiag` into its `eqToHom` transports (keep the tensor factors
  -- as `⊗ₘ` morphisms so the four component helpers, stated with `⊗ₘ`, match).
  simp only [reindexDiag, Rep.hom_comp, Rep.hom_tensorHom,
    Representation.IntertwiningMap.comp_apply]
  -- LHS leg: absorb the leading degree-cast `eqToHom` into `X.d`/`termIso`
  -- (`eqToHom_d_termIso_inv_single`), then apply the LHS face-sum helper.
  rw [eqToHom_d_termIso_inv_single k H (↑P + ↑Q) (↑(P + Q)) (by push_cast; ring),
    d_comp_phiNonneg_termIso_inv_single]
  -- The LHS codomain `eqToHom`s are on `X ↑P`, `X ↑Q` (identity relabels); collapse
  -- them and push the outer tensor through the face sum.
  simp only [eqToHom_refl, map_sum]
  -- LHS is now the explicit Alexander–Whitney face sum
  --   `∑ i, termIso ↑P⁻¹(single (front i) (-1)^i) ⊗ termIso ↑Q⁻¹(single (back i) 1)`.
  -- Distribute RHS2's leading integer `•` (the `(-1)^P` sign) and split its `≫`
  -- composite, so both RHS legs are in applied `.comp`/`.tensor` normal form over
  -- the domain single `termIso.inv (single c 1)`.
  simp only [Rep.zsmul_hom, Rep.hom_comp, Representation.IntertwiningMap.coe_zsmul,
    Pi.smul_apply, Representation.IntertwiningMap.comp_apply]
  -- Resolve every RHS domain `eqToHom` by *metavariable* inference: `rw` reads the
  -- actual (possibly `Int.toNat`-shaped) codomain degree off the goal, leaving the
  -- degree equality as an `omega`-discharged side goal.  This sidesteps the
  -- degree-normal-form/`termEntries` transparency obstruction that blocks giving the
  -- codomain degree by hand.
  -- `simp` has already collapsed every `eqToHom` above to `𝟙` (at objects agreeing only at
  -- `default`).  Strip the residual identity frames, then apply the two face-sum helpers at the
  -- `↑P + 1` / `↑P + 1 + ↑Q` degree spellings the goal carries.
  have hidt : ∀ (Y Z : Rep k H) (u : (Y ⊗ Z : Rep k H)),
      ((Rep.Hom.hom (𝟙 Y)).tensor (Rep.Hom.hom (𝟙 Z))) u = u := fun Y Z u => by
    rw [← Rep.hom_tensorHom, MonoidalCategory.id_tensorHom_id]; rfl
  have hidt' : ∀ (Y Z : Rep k H) (u : (Y ⊗ Z : Rep k H)),
      (Rep.Hom.hom (𝟙 Y ⊗ₘ 𝟙 Z)) u = u := fun Y Z u => by
    rw [MonoidalCategory.id_tensorHom_id]; rfl
  simp only [hidt, hidt']
  -- One domain `eqToHom` (`↑P + ↑Q + 1` → `↑P + 1 + ↑Q`) survives: resolve it explicitly.
  rw [eqToHom_termIso_inv_single' k H ((P : ℤ) + Q + 1) ((P : ℤ) + 1 + Q) (by ring) c]
  -- Restate the two face-sum helpers at the degree spellings the goal carries
  -- (`↑P + 1` vs `↑(P + 1)`, `↑P + 1 + ↑Q` vs `↑(P + 1 + Q)`: `default`-defeq via `Int.add`).
  have h1 := phiNonneg_comp_dTensorOne_termIso_inv_single k H P Q
    (fun i => c (Fin.cast (by rw [termEntries_of_nonneg _ (by omega)]; omega) i))
  have h2 := phiNonneg_comp_oneTensorD_termIso_inv_single k H P Q
    (fun i => c (Fin.cast (by rw [termEntries_of_nonneg _ (by omega)]; omega) i))
  rw [Rep.hom_tensorHom] at h1
  have h1' : ((Rep.Hom.hom ((X).d ((P : ℤ) + 1) (P : ℤ))).tensor
        (Rep.Hom.hom (𝟙 ((X).X (Q : ℤ)))))
      ((Rep.Hom.hom (phiNonneg k H (P + 1) Q))
        ((Rep.Hom.hom (termIso k H ((P : ℤ) + 1 + Q)).inv)
          (MonoidAlgebra.single
            (fun i => c (Fin.cast (congrArg termEntries (by ring :
              (P : ℤ) + 1 + Q = (P : ℤ) + Q + 1)) i)) (1 : k)))) = _ := h1
  have h2' : (Rep.Hom.hom (𝟙 ((X).X (P : ℤ)) ⊗ₘ (X).d ((Q : ℤ) + 1) (Q : ℤ)))
      ((Rep.Hom.hom (phiNonneg k H P (Q + 1)))
        ((Rep.Hom.hom (termIso k H ((P : ℤ) + Q + 1)).inv)
          (MonoidAlgebra.single c (1 : k)))) = _ := h2
  -- The three residual `𝟙`s sit at objects that agree only at `default`; `simp`/`rw` cannot
  -- strip them, but `change` (elaborated at `default`) can: restate the RHS without them.
  change _ = ((Rep.Hom.hom ((X).d ((P : ℤ) + 1) (P : ℤ))).tensor
        (Rep.Hom.hom (𝟙 ((X).X (Q : ℤ)))))
      ((Rep.Hom.hom (phiNonneg k H (P + 1) Q))
        ((Rep.Hom.hom (termIso k H ((P : ℤ) + 1 + Q)).inv)
          (MonoidAlgebra.single
            (fun i => c (Fin.cast (congrArg termEntries (by ring :
              (P : ℤ) + 1 + Q = (P : ℤ) + Q + 1)) i)) (1 : k))))
    + (((P : ℤ).negOnePow : ℤ)) •
      (Rep.Hom.hom (𝟙 ((X).X (P : ℤ)) ⊗ₘ (X).d ((Q : ℤ) + 1) (Q : ℤ)))
        ((Rep.Hom.hom (phiNonneg k H P (Q + 1)))
          ((Rep.Hom.hom (termIso k H ((P : ℤ) + Q + 1)).inv)
            (MonoidAlgebra.single c (1 : k))))
  rw [h1', h2']
  -- What remains is the pure Alexander–Whitney `Finset.sum` cancellation over
  -- `Fin (P+Q+2)` face-drop indices (shared-middle-vertex cancellation + `(-1)^P`
  -- realignment).
  exact diagonalφ_chain_pos_faceSum k H P Q c rfl

/-- Index-cast wrapper for `rhsTerm2_reindexDiag_negEdge_single`: the second RHS
neighbour of the negative edge chain arrives with the `φneg` back-degree in the
form `(-(q+1)-1).toNat` (with `q = Int.negSucc (n+1)`), which is *propositionally*
but not definitionally `n`.  Carrying that degree as a variable `m` with `m = n`
lets `subst` reduce it to the bridge's clean `φneg 0 n` form.

blueprint.tex `cup:tate` (proof, negative degree formula, back co-face sum). -/
private lemma rhsTerm2_reindexDiag_negEdge_single' (n m : ℕ) (hm : m = n)
    (c : Fin (termEntries (-1 + Int.negSucc (n + 1) + 1)) → H) :
    (tensorIso (termIso k H (-1)) (termIso k H (Int.negSucc (n + 1)))
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries (-1 : ℤ)) → H) (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom
      ((Int.negOnePow (-1 : ℤ) : ℤ) •
        ((eqToHom (show (X).X (-1 + Int.negSucc (n + 1) + 1)
                = (X).X (-1 + (Int.negSucc (n + 1) + 1)) by
              rw [show (-1 + Int.negSucc (n + 1) + 1 : ℤ) = -1 + (Int.negSucc (n + 1) + 1) by ring])
            ≫ (reindexDiag k H (by omega) (by omega) (by omega)
                (φneg k H 0 m) :
                (X).X (-1 + (Int.negSucc (n + 1) + 1)) ⟶
                  (X).X (-1) ⊗ (X).X (Int.negSucc (n + 1) + 1)))
          ≫ MonoidalCategory.tensorHom (𝟙 ((X).X (-1)))
              ((X).d (Int.negSucc (n + 1) + 1) (Int.negSucc (n + 1)))).hom
        ((termIso k H (-1 + Int.negSucc (n + 1) + 1)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = (Int.negOnePow (-1 : ℤ) : ℤ) •
        (tensorIso (termIso k H (-1)) (termIso k H (Int.negSucc (n + 1)))
          ≪≫ ofMulActionTensorIso (k := k) (H := H)
              (Fin (termEntries (-1 : ℤ)) → H)
              (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom
          (((termIso k H (Int.negSucc 0)).inv.hom
              (MonoidAlgebra.single (negSplitFun 0 n
                (c ∘ finCongr (show 0 + n + 2 = termEntries (-1 + Int.negSucc (n + 1) + 1) by
                  rw [show (-1 + Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc (n + 1) by ring,
                    termEntries_negSucc]; omega))).1 (1 : k)))
            ⊗ₜ[k] ((termIso k H (Int.negSucc (n + 1))).inv.hom
                (∑ pos : Fin (n + 2), ∑ τ : H,
                  MonoidAlgebra.single (Fin.insertNth pos τ
                    (negSplitFun 0 n
                      (c ∘ finCongr (show 0 + n + 2 = termEntries (-1 + Int.negSucc (n + 1) + 1) by
                        rw [show (-1 + Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc (n + 1) by ring,
                          termEntries_negSucc]; omega))).2)
                    ((1 : k) * (-1 : k) ^ (pos : ℕ))))) := by
  subst m
  -- After `subst` the two statements differ only in their `by omega` degree proofs; `exact`
  -- compares them whole and exceeds the default `maxRecDepth`, `convert` closes the proof
  -- arguments by congruence + proof irrelevance at default depth.
  convert rhsTerm2_reindexDiag_negEdge_single (k := k) (H := H) n c using 3

/-- **Alexander–Whitney combinatorial match for the fully-negative interior case
of `eq:cup-diag-chain`, wrapper-free** (`p = Int.negSucc (m+1)`,
`q = Int.negSucc (n+1)`, both `≤ -2`).

This is the pure combinatorial dual Alexander–Whitney τ-sum identity that the
interior-`neg` case of `diagonalφ_chain_neg` reduces to once the three codomain
wrappers `eqToHom _ ⊗ₘ eqToHom _` (defeq to `𝟙`) are stripped: it matches the
LHS insertion double sum (the wrapper-argument of `diagonalφ_neg_lhs_single`)
against the front (`d ⊗ 1`) neighbour term `F` (wrapper-argument of
`diagonalφ_neg_rhs_front_single`) plus the `Int.negOnePow`-signed back (`1 ⊗ d`)
neighbour term `B` (wrapper-argument of `diagonalφ_neg_rhs_back_single`), all
specialised at `p = Int.negSucc (m+1)`, `q = Int.negSucc (n+1)` and expressed in
the single canonical module `X_{negSucc(m+1)} ⊗[k] X_{negSucc(n+1)}`.

Proof: distribute `termIso.inv` and `⊗ₜ` over the sums, split the LHS
`Fin ((m+2)+(n+2))` position sum at the block boundary `pos = m+2`
(`Fin.sum_univ_add`).  The `pos ≤ m+1` block inserts `t` in the FRONT split
block and matches `F` term-for-term; the `pos ≥ m+2` block inserts `t` in the
BACK split block, and `(-1)^pos = (-1)^{m+2}·(-1)^{pos-(m+2)}` with
`Int.negOnePow (Int.negSucc (m+1)) = (-1)^{m+2}` peels the overall sign to leave
`B`.

Mirrors `diagonalφ_chain_minusPlus_AW_match` / `mixedTauCancel`.

blueprint.tex `cup:tate` (proof, negative degree formula, interior, dual AW). -/
-- Long proof (105 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: front and back co-face insertion blocks are matched
--   separately after splitting the position sum at `m + 2`.
-- * A general lemma to extract, or a construction to fix? Extraction: the back reindex is already
--   `diagonalφ_chain_neg_interior_back_reindex`; the two block bullets share the split and are
--   each used once.
-- * Suboptimal or circular? Strategy as blueprint (dual AW); not circular.
theorem diagonalφ_chain_neg_interior_AW_match (m n : ℕ)
    (c : Fin (m + 1 + (n + 1) + 1) → H) :
    (∑ pos : Fin (m + 1 + (n + 1) + 1 + 1), ∑ t : H, (-1 : k) ^ (pos : ℕ) •
        (((termIso k H (Int.negSucc (m + 1))).inv.hom
            (MonoidAlgebra.single (negSplitFun (m + 1) (n + 1) (Fin.insertNth pos t c)).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (Int.negSucc (n + 1))).inv.hom
            (MonoidAlgebra.single (negSplitFun (m + 1) (n + 1) (Fin.insertNth pos t c)).2
                (1 : k)))))
      = (((termIso k H (Int.negSucc (m + 1))).inv.hom
            (∑ pos : Fin (m + 1 + 1), ∑ τ : H,
              MonoidAlgebra.single
                (Fin.insertNth pos τ
                  (negSplitFun m (n + 1)
                    (c ∘ finCongr (by omega : m + (n + 1) + 2 = m + 1 + (n + 1) + 1))).1)
                ((1 : k) * (-1 : k) ^ (pos : ℕ))))
          ⊗ₜ[k] ((termIso k H (Int.negSucc (n + 1))).inv.hom
            (MonoidAlgebra.single
              (negSplitFun m (n + 1)
                (c ∘ finCongr (by omega : m + (n + 1) + 2 = m + 1 + (n + 1) + 1))).2 (1 : k))))
        + (Int.negOnePow (Int.negSucc (m + 1)) : k) •
          (((termIso k H (Int.negSucc (m + 1))).inv.hom
              (MonoidAlgebra.single
                (negSplitFun (m + 1) n
                  (c ∘ finCongr (by omega : m + 1 + n + 2 = m + 1 + (n + 1) + 1))).1 (1 : k)))
            ⊗ₜ[k] ((termIso k H (Int.negSucc (n + 1))).inv.hom
              (∑ pos : Fin (n + 1 + 1), ∑ τ : H,
                MonoidAlgebra.single
                  (Fin.insertNth pos τ
                    (negSplitFun (m + 1) n
                      (c ∘ finCongr (by omega : m + 1 + n + 2 = m + 1 + (n + 1) + 1))).2)
                  ((1 : k) * (-1 : k) ^ (pos : ℕ))))) := by
  classical
  have hcf : m + (n + 1) + 2 = m + 1 + (n + 1) + 1 := by omega
  have hcb : m + 1 + n + 2 = m + 1 + (n + 1) + 1 := by omega
  have hAB : m + 1 + 1 + (n + 1 + 1) = m + 1 + (n + 1) + 1 + 1 := by omega
  -- The two combinatorial split identities (front insertion / back insertion).
  have hFront : ∀ (i : Fin (m + 1 + 1)) (t : H),
      negSplitFun (m + 1) (n + 1)
          (Fin.insertNth (Fin.cast hAB (Fin.castAdd (n + 1 + 1) i)) t c)
        = (Fin.insertNth i t
              (negSplitFun m (n + 1) (c ∘ finCongr hcf)).1,
            (negSplitFun m (n + 1) (c ∘ finCongr hcf)).2) := by
    intro i t
    have hi : (i : ℕ) < m + 1 + 1 := i.isLt
    set P := Fin.cast hAB (Fin.castAdd (n + 1 + 1) i) with hPdef
    have hPval : (P : ℕ) = (i : ℕ) := by rw [hPdef]; simp
    refine Prod.ext ?_ ?_
    · refine Fin.eq_insertNth_iff.2 ⟨?_, ?_⟩
      · change (Fin.insertNth P t c : Fin (m + 1 + (n + 1) + 1 + 1) → H) ⟨(i : ℕ), by omega⟩ = t
        rw [show (⟨(i : ℕ), by omega⟩ : Fin (m + 1 + (n + 1) + 1 + 1)) = P from
            Fin.ext (by simp [hPval])]
        exact Fin.insertNth_apply_same (α := fun _ => H) P t c
      · funext κ
        have hκ : (κ : ℕ) < m + 1 := κ.isLt
        have hik : ((i.succAbove κ : Fin (m + 1 + 1)) : ℕ) < m + 1 + 1 := (i.succAbove κ).isLt
        change (Fin.insertNth P t c : Fin (m + 1 + (n + 1) + 1 + 1) → H)
              ⟨(i.succAbove κ : ℕ), by omega⟩
            = c (finCongr hcf ⟨(κ : ℕ), by omega⟩)
        rw [show (⟨(i.succAbove κ : ℕ), by omega⟩ : Fin (m + 1 + (n + 1) + 1 + 1))
              = P.succAbove (Fin.castAdd (n + 1 + 1) κ) from
            Fin.ext (by simp only [val_succAbove_eq, Fin.val_castAdd, hPval])]
        rw [Fin.insertNth_apply_succAbove]
        exact congrArg c (Fin.ext (by simp []))
    · funext l
      have hl : (l : ℕ) < n + 1 + 1 := l.isLt
      change (Fin.insertNth P t c : Fin (m + 1 + (n + 1) + 1 + 1) → H)
            ⟨m + 1 + 1 + (l : ℕ), by omega⟩
          = c (finCongr hcf ⟨m + 1 + (l : ℕ), by omega⟩)
      rw [show (⟨m + 1 + 1 + (l : ℕ), by omega⟩ : Fin (m + 1 + (n + 1) + 1 + 1))
            = P.succAbove ⟨m + 1 + (l : ℕ), by omega⟩ from
          Fin.ext (by simp only [val_succAbove_eq, hPval]; split_ifs <;> omega)]
      rw [Fin.insertNth_apply_succAbove]
      exact congrArg c (Fin.ext (by simp))
  have hBack : ∀ (j : Fin (n + 1 + 1)) (t : H),
      negSplitFun (m + 1) (n + 1)
          (Fin.insertNth (Fin.cast hAB (Fin.natAdd (m + 1 + 1) j)) t c)
        = ((negSplitFun (m + 1) n (c ∘ finCongr hcb)).1,
            Fin.insertNth j t (negSplitFun (m + 1) n (c ∘ finCongr hcb)).2) := by
    intro j t
    have hj : (j : ℕ) < n + 1 + 1 := j.isLt
    set P := Fin.cast hAB (Fin.natAdd (m + 1 + 1) j) with hPdef
    have hPval : (P : ℕ) = m + 1 + 1 + (j : ℕ) := by rw [hPdef]; simp []
    refine Prod.ext ?_ ?_
    · funext l
      have hl : (l : ℕ) < m + 1 + 1 := l.isLt
      change (Fin.insertNth P t c : Fin (m + 1 + (n + 1) + 1 + 1) → H) ⟨(l : ℕ), by omega⟩
          = c (finCongr hcb ⟨(l : ℕ), by omega⟩)
      rw [show (⟨(l : ℕ), by omega⟩ : Fin (m + 1 + (n + 1) + 1 + 1))
            = P.succAbove ⟨(l : ℕ), by omega⟩ from
          Fin.ext (by simp only [val_succAbove_eq, hPval]; split_ifs <;> omega)]
      rw [Fin.insertNth_apply_succAbove]
      exact congrArg c (Fin.ext (by simp))
    · refine Fin.eq_insertNth_iff.2 ⟨?_, ?_⟩
      · change (Fin.insertNth P t c : Fin (m + 1 + (n + 1) + 1 + 1) → H)
              ⟨m + 1 + 1 + (j : ℕ), by omega⟩ = t
        rw [show (⟨m + 1 + 1 + (j : ℕ), by omega⟩ : Fin (m + 1 + (n + 1) + 1 + 1)) = P from
            Fin.ext (by simp [hPval])]
        exact Fin.insertNth_apply_same (α := fun _ => H) P t c
      · funext κ
        have hκ : (κ : ℕ) < n + 1 := κ.isLt
        have hjk : ((j.succAbove κ : Fin (n + 1 + 1)) : ℕ) < n + 1 + 1 := (j.succAbove κ).isLt
        change (Fin.insertNth P t c : Fin (m + 1 + (n + 1) + 1 + 1) → H)
              ⟨m + 1 + 1 + (j.succAbove κ : ℕ), by omega⟩
            = c (finCongr hcb ⟨m + 1 + 1 + (κ : ℕ), by omega⟩)
        rw [show (⟨m + 1 + 1 + (j.succAbove κ : ℕ), by omega⟩ : Fin (m + 1 + (n + 1) + 1 + 1))
              = P.succAbove ⟨m + 1 + 1 + (κ : ℕ), by omega⟩ from
            Fin.ext (by
              simp only [val_succAbove_eq, hPval]
              split_ifs <;> omega)]
        rw [Fin.insertNth_apply_succAbove]
        exact congrArg c (Fin.ext (by simp))
  have hsign : (Int.negOnePow (Int.negSucc (m + 1)) : k) = (-1 : k) ^ (m + 2) := by
    rw [show (Int.negSucc (m + 1)) = -((m + 2 : ℕ) : ℤ) from by
        rw [Int.negSucc_eq]; push_cast; ring,
      Int.negOnePow_neg, Int.cast_negOnePow_natCast]
  -- Reindex the LHS position sum and split at the block boundary `pos = m + 2`.
  rw [← Fin.sum_congr' _ hAB, Fin.sum_univ_add]
  congr 1
  · -- FRONT block: matches `F`.
    rw [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [hFront i t, Fin.val_cast, Fin.val_castAdd]
    rw [TensorProduct.smul_tmul', ← map_smul, ma_smul_single_one, one_mul]
  · -- BACK block: matches `Int.negOnePow • B`.
    rw [map_sum, TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_sum, TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [hBack j t, Fin.val_cast, Fin.val_natAdd]
    have hsc : (-1 : k) ^ (m + 1 + 1 + (j : ℕ))
        = (-1 : k) ^ (m + 2) * ((1 : k) * (-1 : k) ^ (j : ℕ)) := by
      rw [one_mul, ← pow_add]
    rw [hsc, ← hsign, ← smul_smul, ← TensorProduct.tmul_smul, ← map_smul,
      ma_smul_single_one]

/-- Degree-cast wrapper for `rhsTerm1_seam_reindexDiag_single` at the negative
edge `p = -1`, `q = Int.negSucc (n+1)`.

The first RHS neighbour leg of the negative edge chain arrives with the
`phiPosNeg` front/back arities in the raw `diagonalφ`-produced form
`(-1 + 1).toNat` / `(-(-1 + 1 + q)).toNat` and the seam differential
`X.d (-1 + 1) (-1)`, all carrying the unreduced seam `-1 + 1`.  These are
*propositionally* but not definitionally the bridge's clean `0` / `(-q).toNat`
shapes.  Carrying the two front/back arities as variables `a, b` with `a = 0`,
`b = (-Int.negSucc (n+1)).toNat` lets `subst` reduce them to the bridge form,
after which the residual `-1 + 1` ↔ `0` degree casts close by defeq.  Mirrors
`rhsTerm2_reindexDiag_negEdge_single'`.

blueprint.tex `cup:tate` (proof, the norm seam `∂₀ = ε ⊕ μ`). -/
private lemma rhsTerm1_seam_reindexDiag_negEdge_single' (n : ℕ) (p1 : ℤ) (hp1 : p1 = 0)
    (a b : ℕ) (ha : a = 0) (hb : b = (-(Int.negSucc (n + 1))).toNat) [NeZero b]
    [NeZero (-(Int.negSucc (n + 1))).toNat]
    (c : Fin (termEntries ((-1 : ℤ) + Int.negSucc (n + 1) + 1)) → H) (r : k) :
    (tensorIso (termIso k H (-1 : ℤ)) (termIso k H (Int.negSucc (n + 1)))
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries (-1 : ℤ)) → H)
            (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom
      ((MonoidalCategory.tensorHom ((X).d p1 (-1)) (𝟙 ((X).X (Int.negSucc (n + 1))))).hom
        ((reindexDiag k H (by omega) (by omega) (by omega)
              (phiPosNeg k H a b) :
              (X).X (p1 + Int.negSucc (n + 1)) ⟶
                (X).X p1 ⊗ (X).X (Int.negSucc (n + 1))).hom
          ((eqToHom (show (X).X ((-1 : ℤ) + Int.negSucc (n + 1) + 1)
                = (X).X (p1 + Int.negSucc (n + 1)) by
              rw [hp1, show ((-1 : ℤ) + Int.negSucc (n + 1) + 1) = 0 + Int.negSucc (n + 1)
                  by ring])).hom
            ((termIso k H ((-1 : ℤ) + Int.negSucc (n + 1) + 1)).inv.hom
                (MonoidAlgebra.single c r)))))
      = r • (tensorIso (termIso k H (-1 : ℤ)) (termIso k H (Int.negSucc (n + 1)))
            ≪≫ ofMulActionTensorIso (k := k) (H := H)
                (Fin (termEntries (-1 : ℤ)) → H)
                (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom
          (∑ t : Fin 0 → H,
            ((termIso k H (-1 : ℤ)).inv.hom (seamNorm k H))
              ⊗ₜ[k] ((eqToHom (show (X).X (-(0 : ℤ) - ((-(Int.negSucc (n + 1))).toNat : ℤ))
                        = (X).X (Int.negSucc (n + 1)) by congr 1)).hom
                ((mixedNegIso k H 0 (-(Int.negSucc (n + 1))).toNat).inv.hom
                  (MonoidAlgebra.single (Fin.append (fun j : Fin 0 => t j.rev)
                    (fun i => c (finCongr
                      (termEntries_negEdge (Int.negSucc (n + 1)) (by omega)).symm i)))
                    (1 : k))))) := by
  subst hp1; subst ha; subst hb
  -- Unfold the bridge's composite to nested applications; the two sides then differ only in
  -- the `-1 + 1` vs `0` seam degree of the transport `eqToHom`s and in `by omega` proofs,
  -- which `convert` closes by congruence (an `exact` here exceeds the default `maxRecDepth`).
  have h := rhsTerm1_seam_reindexDiag_single (k := k) (H := H) (Int.negSucc (n + 1)) (by omega) c r
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
  convert h using 4

omit [Group H] [Finite H] [DecidableEq H] in
/-- Evaluating a front co-face insertion `Fin.cons t g` above the leading vertex
(`position 0 + 1 + m`) reproduces the back-block entry `g ⟨m, _⟩`. -/
private lemma cons_insertNth_pos {N : ℕ} (t : H) (g : Fin (N + 1) → H) (m : ℕ)
    (h : m < N + 1) :
    (Fin.cons t g : Fin (N + 1 + 1) → H) (⟨0 + 1 + m, by omega⟩) = g ⟨m, h⟩ := by
  have hidx : (⟨0 + 1 + m, by omega⟩ : Fin (N + 1 + 1)) = (⟨m, h⟩ : Fin (N + 1)).succ :=
    Fin.ext (by simp []; omega)
  rw [hidx]
  exact @Fin.cons_succ (N + 1) (fun _ => H) t g ⟨m, h⟩

omit [Group H] [Finite H] [DecidableEq H] in
/-- Appending onto an empty front block reindexes to the back block. -/
private lemma append_fin_zero {L : ℕ} (f : Fin 0 → H) (g : Fin L → H) (k : Fin (0 + L)) :
    Fin.append f g k = g ⟨k.val, by omega⟩ := by
  conv_lhs => rw [show k = Fin.natAdd 0 ⟨k.val, by omega⟩ from Fin.ext (by simp)]
  rw [Fin.append_right]

omit [Finite H] [DecidableEq H] in
/-- An `eqToHom` degree cast of `X` at a self-equal degree acts as the identity on
elements (proof irrelevance collapses the cast to `𝟙`).  Used to peel the
`eqToHom` frames off the corner Alexander–Whitney legs. -/
private lemma Xhom_eqToHom_apply (h : (X).X (-1 : ℤ) = (X).X (-1 : ℤ))
    (z : (X).X (-1 : ℤ)) :
    (Rep.Hom.hom (eqToHom h)) z = z := by
  obtain rfl : h = rfl := Subsingleton.elim _ _
  simp only [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply]

omit [Finite H] [DecidableEq H] in
/-- The tensor of two identity intertwining maps acts as the identity on the
tensor product carrier (it is `TensorProduct.map id id`). -/
private lemma idtensorid_apply
    {V₀ U₀ : Type u} [AddCommGroup V₀] [Module k V₀] [AddCommGroup U₀] [Module k U₀]
    {ρ : Representation k H V₀} {σ : Representation k H U₀}
    (w : TensorProduct k V₀ U₀) :
    ((Representation.IntertwiningMap.id ρ).tensor (Representation.IntertwiningMap.id σ)) w = w := by
  rw [← Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_tensor,
    Representation.IntertwiningMap.toLinearMap_id,
    Representation.IntertwiningMap.toLinearMap_id,
    TensorProduct.map_id, LinearMap.id_apply]

omit [Finite H] [DecidableEq H] in
/-- An `eqToHom ⊗ eqToHom` frame between the self-equal degree `-1` factors acts as
the identity (proof irrelevance collapses each `eqToHom` to `𝟙`). -/
private lemma Xeqtensor_neg_apply (h1 h2 : (X).X (-1 : ℤ) = (X).X (-1 : ℤ))
    (w : TensorProduct k ((X).X (-1 : ℤ)).V ((X).X (-1 : ℤ)).V) :
    ((Rep.Hom.hom (eqToHom h1)).tensor (Rep.Hom.hom (eqToHom h2))) w = w := by
  classical
  obtain rfl : h1 = rfl := Subsingleton.elim _ _
  obtain rfl : h2 = rfl := Subsingleton.elim _ _
  simp only [eqToHom_refl, Rep.hom_id]
  exact idtensorid_apply k H w

omit [Finite H] [DecidableEq H] in
/-- An `eqToHom ⊗ 𝟙` frame between the self-equal degree `-1` factors acts as the
identity. -/
private lemma Xeqid_neg_apply (h1 : (X).X (-1 : ℤ) = (X).X (-1 : ℤ))
    (w : TensorProduct k ((X).X (-1 : ℤ)).V ((X).X (-1 : ℤ)).V) :
    ((Rep.Hom.hom (eqToHom h1)).tensor
        (Representation.IntertwiningMap.id ((X).X (-1 : ℤ)).ρ)) w = w := by
  classical
  obtain rfl : h1 = rfl := Subsingleton.elim _ _
  simp only [eqToHom_refl, Rep.hom_id]
  exact idtensorid_apply k H w

/-- Strip the `eqToHom ⊗ 𝟙` frame off the corner RHS2 back-face `d`-sum (whole-sum
rewrite). -/
private lemma neg_corner_rhs2_strip
    (front : Fin (termEntries (-1 : ℤ)) → H) (h : (X).X (-1 : ℤ) = (X).X (-1 : ℤ)) :
    (∑ d : Fin 1 → H,
        ((Rep.Hom.hom (eqToHom h)).tensor (Representation.IntertwiningMap.id ((X).X (-1 : ℤ)).ρ))
          ((Rep.Hom.hom (termIso k H (-1 : ℤ)).inv) (MonoidAlgebra.single front 1) ⊗ₜ[k]
            (Rep.Hom.hom (termIso k H (-1 : ℤ)).inv) (MonoidAlgebra.single d 1)))
      = ∑ d : Fin 1 → H,
          ((Rep.Hom.hom (termIso k H (-1 : ℤ)).inv) (MonoidAlgebra.single front 1) ⊗ₜ[k]
            (Rep.Hom.hom (termIso k H (-1 : ℤ)).inv) (MonoidAlgebra.single d 1)) := by
  obtain rfl : h = rfl := Subsingleton.elim _ _
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [eqToHom_refl, Rep.hom_id]
  exact idtensorid_apply k H _

/-- **Interior-negative RHS back-addend wrapper-strip + reindex bridge.**

The pure transport bridge for the back (`1 ⊗ d`, `negOnePow`-signed) neighbour of
the interior-negative RHS of `diagonalφ_chain_neg`: the wrapped `single ⊗ (∑∑
single)` produced by `diagonalφ_neg_rhs_back_single` (at `p = negSucc (m+1)`,
`q = negSucc (n+1)`) equals the clean back term of
`diagonalφ_chain_neg_interior_AW_match`.  The two `.toNat` block sizes `A`, `B`
are abstracted and `subst`ed (`A = m+1`, `B = n`), collapsing the codomain
wrappers `eqToHom ⊗ₘ eqToHom` to `𝟙`; the residual is the `finCongr` reindexing
of `c`, discharged by `Fin.ext`.

blueprint.tex `cup:tate` (proof, negative degree formula, interior, RHS back). -/
private lemma diagonalφ_chain_neg_interior_back_reindex
    (m n A B : ℕ) (hA : A = m + 1) (hB : B = n)
    (c : Fin (termEntries (Int.negSucc (m + 1) + Int.negSucc (n + 1) + 1)) → H)
    (hac : A + B + 2 = termEntries (Int.negSucc (m + 1) + Int.negSucc (n + 1) + 1))
    (hH1 : m + 1 + (n + 1) + 1 = termEntries (Int.negSucc (m + 1) + Int.negSucc (n + 1) + 1))
    (hH2 : m + 1 + n + 2 = m + 1 + (n + 1) + 1) :
    (Rep.Hom.hom
        (eqToHom (show (X).X (Int.negSucc A) = (X).X (Int.negSucc (m + 1)) by rw [hA])
          ⊗ₘ eqToHom (show (X).X (Int.negSucc (B + 1)) = (X).X (Int.negSucc (n + 1)) by rw [hB])))
      ((Rep.Hom.hom (termIso k H (Int.negSucc A)).inv)
          (MonoidAlgebra.single (negSplitFun A B (fun i => c (finCongr hac i))).1 1)
        ⊗ₜ[k] (Rep.Hom.hom (termIso k H (Int.negSucc (B + 1))).inv)
          (∑ pos : Fin (B + 2), ∑ τ : H,
            MonoidAlgebra.single
              (Fin.insertNth pos τ (negSplitFun A B (fun i => c (finCongr hac i))).2)
              (1 * (-1 : k) ^ (pos : ℕ))))
    = (Rep.Hom.hom (termIso k H (Int.negSucc (m + 1))).inv)
          (MonoidAlgebra.single
            (negSplitFun (m + 1) n ((c ∘ finCongr hH1) ∘ finCongr hH2)).1 1)
        ⊗ₜ[k] (Rep.Hom.hom (termIso k H (Int.negSucc (n + 1))).inv)
          (∑ pos : Fin (n + 1 + 1), ∑ τ : H,
            MonoidAlgebra.single
              (Fin.insertNth pos τ
                (negSplitFun (m + 1) n ((c ∘ finCongr hH1) ∘ finCongr hH2)).2)
              (1 * (-1 : k) ^ (pos : ℕ))) := by
  subst hA
  subst hB
  simp only [eqToHom_refl, Rep.hom_tensorHom, Rep.hom_id]
  have hcr : (fun i => c (finCongr hac i))
      = (c ∘ finCongr hH1) ∘ finCongr hH2 := by
    funext i
    simp only [Function.comp_apply]
    apply congrArg c
    apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast]
  rw [hcr]
  rfl

/-- **Front-addend wrapper-strip + reindex bridge** for the interior fully-negative
case of `diagonalφ_chain_neg`.  Strips the codomain wrapper `eqToHom ⊗ₘ eqToHom`
(whose source/target objects are defeq once `a = m'`, `b = n'`) off the front
(`d ⊗ 1`) neighbour term — a `sum ⊗ single` — and reindexes the tuple argument
`g` of the two `negSplitFun` blocks to the clean `ℕ`-degree frame.  Proved by
`subst` on the two nat equalities (which collapses the wrappers to `𝟙` and the
`Fin.cast` reindexing to the identity).

blueprint.tex `cup:tate` (proof, negative degree formula, interior, RHS front). -/
lemma diagonalφ_neg_front_addend_bridge (a b m' n' : ℕ) (ha : a = m') (hb : b = n')
    (g : Fin (a + b + 2) → H) (g' : Fin (m' + n' + 2) → H)
    (hgg : ∀ i, g' i = g (Fin.cast (by rw [ha, hb]) i)) :
    (Rep.Hom.hom (eqToHom (show (X).X (Int.negSucc (a + 1)) = (X).X (Int.negSucc (m' + 1)) by
            rw [ha]) ⊗ₘ
        eqToHom (show (X).X (Int.negSucc b) = (X).X (Int.negSucc n') by rw [hb])))
      ((termIso k H (Int.negSucc (a + 1))).inv.hom
          (∑ pos : Fin (a + 2), ∑ τ : H,
            MonoidAlgebra.single (Fin.insertNth pos τ (negSplitFun a b g).1)
              ((1 : k) * (-1 : k) ^ (pos : ℕ)))
        ⊗ₜ[k] (termIso k H (Int.negSucc b)).inv.hom
          (MonoidAlgebra.single (negSplitFun a b g).2 (1 : k)))
    = (termIso k H (Int.negSucc (m' + 1))).inv.hom
          (∑ pos : Fin (m' + 2), ∑ τ : H,
            MonoidAlgebra.single (Fin.insertNth pos τ (negSplitFun m' n' g').1)
              ((1 : k) * (-1 : k) ^ (pos : ℕ)))
      ⊗ₜ[k] (termIso k H (Int.negSucc n')).inv.hom
          (MonoidAlgebra.single (negSplitFun m' n' g').2 (1 : k)) := by
  subst ha hb
  have hg : g' = g := by
    funext i; rw [hgg]; congr 1
  subst hg
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]

/-- **Pure frame-free Alexander–Whitney basis identity at the corner `p = q = -1`.**

Stated in the uniform clean degree spelling `termIso (-1)` (the corner residual
goal mixes the definitionally-equal spellings `termIso (-(↑0+1))` on the LHS and
`termIso (-1)` on the RHS; proving it uniformly here and discharging the corner
goal by `exact` lets defeq bridge the two spellings without the
instance-transparency poisoning that mixing them in one goal causes).

Both sides equal `S - D` with `S = ∑_{x:H} T[fun _ => x] ⊗ T[fun _ => c₀]`,
`D = ∑_{x:H} T[fun _ => c₀] ⊗ T[fun _ => x]`, `T[f] := (termIso (-1)).inv (single f 1)`,
`c₀ := c ⟨0, _⟩`.

blueprint.tex `cup:tate` (proof, negative degree formula, corner `p=q=-1`). -/
private lemma neg_corner_AW_final (c : Fin (termEntries (-1 + -1 + 1 : ℤ)) → H) :
    (∑ x : H, (1 : k) •
        ((termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single (fun _ : Fin (0 + 1) => x) 1) ⊗ₜ[k]
          (termIso k H (-1 : ℤ)).inv.hom
            (MonoidAlgebra.single (fun _ : Fin (0 + 1) => c ⟨0, by decide⟩) 1)))
      + (∑ x : H, (-1 : k) •
          ((termIso k H (-1 : ℤ)).inv.hom
              (MonoidAlgebra.single (fun _ : Fin (0 + 1) => c ⟨0, by decide⟩) 1) ⊗ₜ[k]
            (termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single (fun _ : Fin (0 + 1) => x) 1)))
    = ((termIso k H (-1 : ℤ)).inv.hom
            (∑ d : Fin (0 + 1) → H, MonoidAlgebra.single d 1) ⊗ₜ[k]
          (termIso k H (-1 : ℤ)).inv.hom
            (MonoidAlgebra.single (fun _ : Fin (0 + 1) => c ⟨0, by decide⟩) 1))
      + ((Int.negOnePow (-1) : ℤ)) •
          (∑ x : Fin (0 + 1) → H,
            ((termIso k H (-1 : ℤ)).inv.hom
                (MonoidAlgebra.single (fun _ : Fin (0 + 1) => c ⟨0, by decide⟩) 1) ⊗ₜ[k]
              (termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single x 1))) := by
  classical
  have huniq : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  have hsub : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hlt : (0 : ℕ) < termEntries (-1 + -1 + 1 : ℤ) := by decide
  set c₀ : H := c ⟨0, hlt⟩ with hc₀
  -- Reduce the whole identity to `S - D = S - D`.
  trans (∑ x : H,
      ((termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single (fun _ : Fin (0 + 1) => x) 1) ⊗ₜ[k]
        (termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single (fun _ : Fin (0 + 1) => c₀) 1))
      - ∑ x : H,
        ((termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single (fun _ : Fin (0 + 1) => c₀) 1) ⊗ₜ[k]
          (termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single (fun _ : Fin (0 + 1) => x) 1)))
  · -- LHS = S - D.
    simp only [one_smul, neg_smul]
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  · -- RHS = S - D.
    have hng : ((Int.negOnePow (-1 : ℤ)) : ℤ) = -1 := by
      rw [show (-1 : ℤ) = -(1 : ℤ) by ring, Int.negOnePow_neg, Int.negOnePow_one]; simp
    rw [hng, neg_one_zsmul, ← sub_eq_add_neg]
    refine congr_arg₂ (· - ·) ?_ ?_
    · rw [map_sum, TensorProduct.sum_tmul]
      refine (Fintype.sum_equiv (Equiv.funUnique (Fin (0 + 1)) H) _ _ (fun d => ?_)).symm
      refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
      exact congrArg _ (congrArg (MonoidAlgebra.single · (1 : k))
        (funext fun j => congrArg d (Subsingleton.elim _ _)))
    · refine (Fintype.sum_equiv (Equiv.funUnique (Fin (0 + 1)) H) _ _ (fun d => ?_)).symm
      refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
      exact congrArg _ (congrArg (MonoidAlgebra.single · (1 : k))
        (funext fun j => congrArg d (Subsingleton.elim _ _)))

/-- Factor reconciliation at arity one, negative side: `mixedNegIso 0 1` on a basis single is
`termIso (-1)` on the same (constant) tuple.  Shared by the corners of `diagonalφ_chain_neg` and
`diagonalφ_chain_negPos`. -/
private lemma mixedNegIso_zero_one_inv_single (g : Fin (0 + 1) → H) :
    (mixedNegIso k H 0 1).inv.hom (MonoidAlgebra.single g (1 : k))
      = (termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single (fun _ : Fin 1 => g 0) (1 : k)) := by
  have hg : g = (fun _ : Fin 1 => g 0) := by funext i; fin_cases i; rfl
  rw [hg, mixedNegIso, Iso.trans_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, eqToIso.inv,
    eqToHom_ofMulAction_single_smul]
  all_goals rfl

/-- Factor reconciliation at arity one, positive side: `mixedPosIso 0` on a basis single is
`termIso 0` on the same (constant) tuple. -/
private lemma mixedPosIso_zero_inv_single (f : Fin (0 + 1) → H) :
    (mixedPosIso k H 0).inv.hom (MonoidAlgebra.single f (1 : k))
      = (termIso k H (0 : ℤ)).inv.hom (MonoidAlgebra.single (fun _ : Fin 1 => f 0) (1 : k)) := by
  have hf : f = (fun _ : Fin 1 => f 0) := by funext i; fin_cases i; rfl
  rw [hf]; rfl

-- `c` is typed at `termEntries (Int.negSucc 0)`, not `termEntries (-1 + -1 + 1)`: in a header the
-- latter's literal instances are still pending when `Fin.insertNth pos τ c` is elaborated, so
-- `termEntries (-1 + -1 + 1) =?= 1` fails there (it succeeds in a proof body).
/-- **Residual Alexander–Whitney identity of the corner `p = q = -1`** of
`diagonalφ_chain_neg`, after its three transport legs are discharged: on
`X_{-1} ⊗ X_{-1}` (modulo the `eqToHom ⊗ eqToHom` / `eqToHom ⊗ 𝟙` frames)
`(∑_τ T[τ]⊗T[c]) − (∑_τ T[c]⊗T[τ]) = (∑_d T[d]⊗T[c]) − (∑_d T[c]⊗T[d])`, via the bijection
`d ↔ d 0` on `Fin 1 → H`, the `Fin 0 → H` singleton-sum collapse,
`seamNorm = ∑_d single d 1` and the `mixedNegIso 0 1 ↔ termIso (-1)` reconciliation.  Every
frame and relabel proof of the ℤ statement is a bound hypothesis (bound-arity frame idiom of
`CFT/Cup/DiagonalNegNeg.lean`), so the caller closes the branch by unification.

blueprint.tex `cup:tate` (negative degree formula, corner `p = q = -1`). -/
private lemma neg_corner_AW_residual (c : Fin (termEntries (Int.negSucc 0)) → H)
    (h₁ : (X).X (-(((-(-1 : ℤ) - 1).toNat + 1 : ℕ) : ℤ)) = (X).X (-1))
    (h₂ : (X).X ((((-1 + 1 : ℤ).toNat : ℕ) : ℤ) - 1) = (X).X (-1))
    (h₃ : (X).X (-(((-1 + 1 : ℤ).toNat : ℕ) : ℤ) - (((-(-1 + 1 + -1 : ℤ)).toNat : ℕ) : ℤ))
      = (X).X (-1))
    (h₄ : (X).X (-((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (X).X (-1))
    (e₁ : termEntries (-1 + 1 + -1 : ℤ) = termEntries (Int.negSucc 0))
    (e₂ : (-(-1 + 1 + -1 : ℤ)).toNat = termEntries (-1 + 1 + -1 : ℤ))
    (e₃ : termEntries (-1 + (-1 + 1) : ℤ) = termEntries (Int.negSucc 0))
    (e₄ : 1 = termEntries (-1 + (-1 + 1) : ℤ)) :
    (eqToHom h₁ ⊗ₘ eqToHom h₁).hom
      (∑ pos : Fin 2, ∑ τ : H, (-1 : k) ^ (pos : ℕ) •
        ((termIso k H (Int.negSucc 0)).inv.hom
            (MonoidAlgebra.single (negSplitFun 0 0 (Fin.insertNth pos τ c)).1 (1 : k))
          ⊗ₜ[k] (termIso k H (Int.negSucc 0)).inv.hom
            (MonoidAlgebra.single (negSplitFun 0 0 (Fin.insertNth pos τ c)).2 (1 : k))))
    = (eqToHom h₂ ⊗ₘ eqToHom h₃).hom
        (∑ t : Fin 0 → H, (termIso k H (-1)).inv.hom (seamNorm k H) ⊗ₜ[k]
          (mixedNegIso k H 0 1).inv.hom
            (MonoidAlgebra.single (Fin.append (fun j : Fin 0 => t j.rev) fun i =>
              c (Fin.cast e₁ (finCongr e₂ i))) (1 : k)))
      + (((-1 : ℤ).negOnePow : ℤˣ) : ℤ) • (eqToHom h₄ ⊗ₘ 𝟙 ((X).X (-1))).hom
          (∑ t : Fin 0 → H, ∑ d : Fin 1 → H,
            ((mixedNegIso k H 0 1).inv.hom (MonoidAlgebra.single
                (fun i => Fin.append (fun i' : Fin 1 => c (Fin.cast e₃ (finCongr e₄ i')))
                  t (finCongr (Nat.add_comm 0 1) i)) (1 : k)))
              ⊗ₜ[k] ((termIso k H (-1 : ℤ)).inv.hom (MonoidAlgebra.single d (1 : k)))) := by
  rw [seamNorm_eq_sum]
  have hNeg := mixedNegIso_zero_one_inv_single k H
  simp only [Fintype.sum_unique, map_add, map_sum, Rep.hom_tensorHom, Fin.isValue,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    Int.reduceNeg, Int.reduceSub, Int.reduceAdd, Int.toNat_zero,
    Int.reduceToNat, Nat.reduceAdd, Int.negSucc_eq, eqToHom_refl, Rep.hom_id, hNeg,
    TensorProduct.sum_tmul, Fin.sum_univ_two]
  -- The `simp only` above already collapsed the `eqToHom ⊗ eqToHom` / `eqToHom ⊗ 𝟙` frames
  -- to `IntertwiningMap.id`; strip the `id ⊗ id` frames that `map_sum` pushed under the binders.
  simp only [idtensorid_apply k H]
  -- What remains is the pure frame-free Alexander–Whitney basis identity `S - D = S - D` on
  -- `X_{-1} ⊗ X_{-1}`.  Both sides equal `E1 - E2` with
  --   E1 = ∑_x T[fun _ => x] ⊗ T[fun _ => c₀],
  --   E2 = ∑_x T[fun _ => c₀] ⊗ T[fun _ => x],  T[f] := (termIso (-1)).inv (single f 1).
  have hlt : (0 : ℕ) < termEntries (-1 + -1 + 1 : ℤ) := by decide
  have L1 : ∀ x : H, (negSplitFun 0 0 (Fin.insertNth 0 x c)).1
      = fun _ : Fin (0 + 1) => x := by
    intro x; funext i; fin_cases i; rfl
  have L2 : ∀ x : H, (negSplitFun 0 0 (Fin.insertNth 0 x c)).2
      = fun _ : Fin (0 + 1) => c ⟨0, hlt⟩ := by
    intro x; funext i; fin_cases i; rfl
  have L3 : ∀ x : H, (negSplitFun 0 0 (Fin.insertNth 1 x c)).1
      = fun _ : Fin (0 + 1) => c ⟨0, hlt⟩ := by
    intro x; funext i; fin_cases i; rfl
  have L4 : ∀ x : H, (negSplitFun 0 0 (Fin.insertNth 1 x c)).2
      = fun _ : Fin (0 + 1) => x := by
    intro x; funext i; fin_cases i; rfl
  simp only [L1, L2, L3, L4]
  -- Normalise the scalars on the closing lemma.
  have hfin := neg_corner_AW_final k H c
  simp only [one_smul, neg_smul] at hfin
  refine hfin.trans ?_
  rw [map_sum, TensorProduct.sum_tmul]
  congr 1

-- blueprint.tex `cup:tate` (negative degree formula, corner `p = q = -1`).
-- branch extracted from `diagonalφ_chain_neg` (rule 7).
-- Long proof (74 lines, was 134), PORT_STANDARD rule 7.
-- * Is the length necessary? Yes: three legs (`phiPosNeg`, `phiNegPos`, `φneg`) are each reduced
--   to a basis single at `p = q = -1` by their frame reconcilers (the explicit `h1`/`h2`
--   instantiations carry the raw `toNat` degree spellings); the AW residual is
--   `neg_corner_AW_residual`.
-- * A general lemma to extract, or a construction to fix? Done: ext preamble
--   (`termIso_inv_single_hom_ext`) and the residual frame lemma (port-cup-l10-1-1-1).
-- * Suboptimal or circular? Not circular; strategy as blueprint.
private theorem diagonalφ_chain_neg_corner (p q : ℤ) (hp : p ≤ -1) (hq : q ≤ -1)
    (hpb : p = -1) (hqb : q = -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  rw [diagonalφ_neg k H p q hp hq]
  -- `p = -1, q = -1`: `(p+1,q) = (0,-1)` is `phiPosNeg`,
  -- `(p,q+1) = (-1,0)` is `phiNegPos`.
  have : NeZero (-((p + 1) + q)).toNat := ⟨by omega⟩
  have : NeZero (-(p + (q + 1))).toNat := ⟨by omega⟩
  rw [diagonalφ_posNeg k H (p + 1) q (by omega) hq (by omega),
      diagonalφ_negPos k H p (q + 1) hp (by omega) (by omega)]
  subst hpb hqb
  refine termIso_inv_single_hom_ext k H fun c => ?_
  simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply]
  -- Reduced to the element-level Alexander–Whitney identity on the
  -- permutation basis single `(termIso (-1+-1+1)).inv (single c 1)`,
  -- `c : Fin (termEntries (-1+-1+1)) → H` (`= Fin 1 → H`).  The three legs are:
  --   * LHS  `reindexDiag (φneg 0 0)` ∘ `X.d (-1) (-2)`  — reconcile the
  --     `reindexDiag`/`eqToHom`/`negSucc`-literal transports to the raw
  --     `φneg_zero_comp_d_negSucc_single` form (child cup-12-1-2-2-4-4-1);
  --   * RHS1 `(X.d 0 (-1) ⊗ 𝟙)` ∘ `reindexDiag (phiPosNeg 0 1)` ∘ `eqToHom`
  --     — reconcile to `phiPosNeg_comp_dTensorOne_seam_single`
  --     (child cup-12-1-2-2-4-4-2);
  --   * RHS2 `(-1) • (𝟙 ⊗ X.d 0 (-1))` ∘ `reindexDiag (phiNegPos 0 1)` ∘ `eqToHom`
  --     — reconcile to `phiNegPos_comp_oneTensorD_seam_single`
  --     (child cup-12-1-2-2-4-4-3), reusing the existing
  --     `reindexDiag_phiNegPos_*` strippers.
  -- Final basis-level identity (child cup-12-1-2-2-4-4-4):
  --   LHS = ∑_τ T[τ]⊗T[c] − ∑_τ T[c]⊗T[τ]   (pos=0 gives [τ,c₀], +; pos=1 gives
  --         [c₀,τ], −; T = (termIso (-1)).inv ∘ single);
  --   RHS = (∑_d T[d]⊗T[c]) + (-1)·(∑_d T[c]⊗T[d]),
  --   equal via the bijection `d ↔ d 0` on `Fin 1 → H` (`c = [c₀]`).
  -- Reduce the LHS leg `reindexDiag(φneg 0 0) ∘ X.d` to its explicit
  -- co-face insertion double sum (frame reconciler cup-12-1-2-2-4-4-1),
  -- and absorb the RHS1 domain degree-cast `eqToHom` into the basis single.
  rw [reindexDiag_φneg_zero_comp_d_termIso_inv_single k H c,
    eqToHom_termIso_inv_single' (k := k) (H := H) (a := -1 + -1 + 1) (b := -1 + 1 + -1)
      (by ring) c]
  -- RHS1: fold applied form into composite, apply the phiPosNeg frame reconciler
  have h1 := reindexDiag_phiPosNeg_comp_dTensorOne_termIso_inv_single k H
    (-1 + 1).toNat (-(-1 + 1 + -1)).toNat (-1 + 1 + -1) (-1 + 1) (-1) (-1)
    (by omega) (by omega) (by omega) (by omega)
    (fun i => c (Fin.cast (by rw [show (-1 + 1 + -1 : ℤ) = -1 + -1 + 1 by ring]) i))
  have h1seam : _ = _ :=
    Eq.trans h1 (congrArg _ (phiPosNeg_comp_dTensorOne_seam_single k
      (σ := fun i : Fin 1 =>
        c (Fin.cast (by rw [show (-1 + 1 + -1 : ℤ) = -1 + -1 + 1 by ring])
          (finCongr (show (-(-1 + 1 + -1 : ℤ)).toNat = termEntries (-1 + 1 + -1) by
            decide) i)))))
  conv_rhs => rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp]
  rw [h1seam]
  rw [Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply]
  rw [Category.assoc, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    eqToHom_termIso_inv_single' (k := k) (H := H) (a := -1 + -1 + 1) (b := -1 + (-1 + 1))
      (by ring) c]
  -- RHS2 leg: reduce the `phiNegPos` seam value via the corner reconciler
  -- (`reindexDiag_phiNegPos_comp_oneTensorD_seam_single`), matched to the
  -- native `(-1+1).toNat`/`(-(-1+(-1+1))).toNat` degree spellings by defeq.
  have h2 :
      (reindexDiag k H
          (show (-1 + (-1 + 1) : ℤ) = -(((-(-1 + (-1 + 1)) : ℤ).toNat : ℤ)) from by decide)
          (show -(((-1 + 1 : ℤ).toNat : ℤ)) - (((-(-1 + (-1 + 1)) : ℤ).toNat : ℤ)) = (-1 : ℤ)
            from by decide)
          (show (((-1 + 1 : ℤ).toNat : ℤ)) = (-1 + 1 : ℤ) from by decide)
          (phiNegPos k H (-1 + 1).toNat (-(-1 + (-1 + 1))).toNat)
        ≫ MonoidalCategory.tensorHom (𝟙 ((X).X (-1))) ((X).d (-1 + 1) (-1))).hom
        ((termIso k H (-1 + (-1 + 1))).inv.hom
          (MonoidAlgebra.single (fun i => c (Fin.cast (show termEntries (-1 + (-1 + 1))
              = termEntries (-1 + -1 + 1) by
            rw [show (-1 + (-1 + 1) : ℤ) = -1 + -1 + 1 by ring]) i)) 1))
      = _ :=
    reindexDiag_phiNegPos_comp_oneTensorD_seam_single k H (-1 + (-1 + 1)) (-1) (-1 + 1)
      (by ring) (by norm_num) (by norm_num)
      (fun i => c (Fin.cast (show termEntries (-1 + (-1 + 1)) = termEntries (-1 + -1 + 1) by
        rw [show (-1 + (-1 + 1) : ℤ) = -1 + -1 + 1 by ring]) i))
  rw [h2]
  exact neg_corner_AW_residual k H c _ _ _ _ _ _ _ _

/-- Push the codomain tensor iso of the `p = -1` negative edge through a basis
single ⊗ single (helper of `diagonalφ_chain_neg_edge`). -/
private lemma negEdge_tensorIso_single_collapse (n : ℕ) (u : Fin (termEntries (-1 : ℤ)) → H)
    (s : Fin (termEntries (Int.negSucc (n + 1))) → H) (r : k) :
    (tensorIso (termIso k H (-1)) (termIso k H (Int.negSucc (n + 1)))
      ≪≫ ofMulActionTensorIso (k := k) (H := H) (Fin (termEntries (-1 : ℤ)) → H)
          (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom
      ((termIso k H (Int.negSucc 0)).inv.hom (MonoidAlgebra.single u 1) ⊗ₜ[k]
        (termIso k H (Int.negSucc (n + 1))).inv.hom (MonoidAlgebra.single s r))
      = MonoidAlgebra.single (u, s) (1 * r) := by
  rw [Iso.trans_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    tensorIso_hom, Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
    Rep.hom_inv_apply]
  -- `erw`: the first leg is `(termIso k H (-1)).hom` applied to `(termIso k H (Int.negSucc 0)).inv`
  -- (the statement spells the two degrees differently); `-1 : ℤ` reduces to `Int.negSucc 0`
  -- only by unfolding core `Int.neg`, so `rw` finds no occurrence.  A `-1 ↦ Int.negSucc 0`
  -- rewrite is not type-correct either way (`u`'s type and `single u 1`'s carrier pin both).
  erw [Rep.hom_inv_apply]
  rw [ofMulActionTensorIso_hom_single]

-- Long proof (63 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Yes: the seam back transport `mixedNegIso.inv ≫ eqToHom ≫
--   termIso.hom` is a permutation-module reindex (`hmor`/`hB`, ~25 lines), then the
--   `(Fin 1 → H) ≃ H` match of the norm sum and the two tuple factors.
-- * A general lemma to extract? `hB` is specific to the `0 + M` seam arity; no other consumer.
-- * Suboptimal or circular? Neither; the arity frame removed the `set`/`toNat` bookkeeping.
/-- **Leading-vertex residual of `diagonalφ_chain_neg_edge`** (`p = -1`, `q = negSucc (n+1)`,
co-face position `pos = 0`), in the bound-arity frame of `CFT/Cup/DiagonalNegNeg.lean`
(`negneg_seam_interior_frame`): the arities `L`, `B`, `M` of the ℤ statement are bound naturals
tied only by the relabel equations the `finCongr`s carry, so the caller instantiates it by
unification.  The front-inserted vertex gives the norm-seam block of RHS term 1.

blueprint.tex `cup:tate` (negative degree formula, edge `p = -1`; AW leading vertex). -/
private lemma negEdge_lead_frame (n : ℕ) {L B M : ℕ} [NeZero M] (c : Fin L → H)
    (e₀ : 0 + B + 1 = L) (e₁ : termEntries (-1 : ℤ) = 0 + 1)
    (e₂ : termEntries (Int.negSucc (n + 1)) = B + 1) (e₃ : M = L)
    (h₀ : (X).X (-(0 : ℤ) - (M : ℤ)) = (X).X (Int.negSucc (n + 1))) (hMval : M = n + 2) :
    ∑ t : H, MonoidAlgebra.single
        ((fun j => (negSplitFun 0 B (Fin.insertNth 0 t fun l => c (finCongr e₀ l))).1
            (finCongr e₁ j)),
          (fun j => (negSplitFun 0 B (Fin.insertNth 0 t fun l => c (finCongr e₀ l))).2
            (finCongr e₂ j)))
        ((1 : k) * (-1 : k) ^ ((0 : Fin (0 + B + 1 + 1)) : ℕ))
      = (1 : k) • (tensorIso (termIso k H (-1)) (termIso k H (Int.negSucc (n + 1)))
          ≪≫ ofMulActionTensorIso (k := k) (H := H) (Fin (termEntries (-1 : ℤ)) → H)
              (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom
        (∑ t : Fin 0 → H, (termIso k H (-1)).inv.hom (seamNorm k H) ⊗ₜ[k]
          (eqToHom h₀).hom ((mixedNegIso k H 0 M).inv.hom
            (MonoidAlgebra.single (Fin.append (fun j : Fin 0 => t j.rev)
              fun i => c (finCongr e₃ i)) (1 : k)))) := by
  -- Leading vertex `pos = 0` → RHS term 1 (norm-seam block).
  -- Inserting `t` at the front makes the split front factor the constant
  -- `fun _ => t` and leaves the back block `= c`; the RHS norm-seam block
  -- `iso.hom (seamNorm ⊗ mixedNegIso …)` collapses, via the tensor-basis
  -- identity, to `∑_d single (d, c) 1`, matched by `(Fin 1 → H) ≃ H`.
  rw [one_smul]
  conv_rhs => rw [Fintype.sum_unique]
  have hdq : (-(0 : ℤ) - (M : ℤ)) = Int.negSucc (n + 1) := by rw [hMval]; omega
  have hEq : termEntries (Int.negSucc (n + 1)) = 0 + M := by
    rw [termEntries_negSucc]; omega
  have hObj : (X).X (-(0 : ℤ) - (M : ℤ)) = (X).X (Int.negSucc (n + 1)) :=
    congrArg (fun d : ℤ => (X).X d) hdq
  have hMod : Rep.ofMulAction k H (Fin (0 + M) → H)
      = Rep.ofMulAction k H (Fin (termEntries (Int.negSucc (n + 1))) → H) :=
    congrArg (fun m => Rep.ofMulAction k H (Fin m → H)) hEq.symm
  -- The seam back transport is a pure permutation-module reindex.
  have hmor :
      (mixedNegIso k H 0 M).inv ≫ eqToHom hObj
          ≫ (termIso k H (Int.negSucc (n + 1))).hom
        = eqToHom hMod := by
    rw [mixedNegIso, termIso_eqToIso k (-((0 : ℕ) : ℤ) - (M : ℤ)) (Int.negSucc (n + 1)) hdq]
    simp only [Iso.trans_inv, eqToIso.inv, Category.assoc, eqToHom_trans_assoc,
      Iso.inv_hom_id, eqToHom_refl, Category.comp_id, Category.id_comp]
  have hB : ∀ v : Fin (0 + M) → H,
      (termIso k H (Int.negSucc (n + 1))).hom.hom
          ((eqToHom hObj).hom
            ((mixedNegIso k H 0 M).inv.hom (MonoidAlgebra.single v (1 : k))))
        = MonoidAlgebra.single (fun i => v (finCongr hEq i)) (1 : k) := by
    intro v
    have hap := congrArg
      (fun f : Rep.ofMulAction k H (Fin (0 + M) → H) ⟶
          Rep.ofMulAction k H (Fin (termEntries (Int.negSucc (n + 1))) → H) =>
        f.hom (MonoidAlgebra.single v (1 : k))) hmor
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hap
    rw [hap, eqToHom_ofMulAction_single]
    exact hEq.symm
  -- Push `iso.hom` through the tensor: the front factor is the norm seam
  -- (`Rep.hom_inv_apply`), the back factor collapses via `hB`; then
  -- distribute over the norm sum and evaluate the tensor basis products.
  rw [Iso.trans_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    tensorIso_hom, Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
    Rep.hom_inv_apply, hB, seamNorm_eq_sum, TensorProduct.sum_tmul, map_sum]
  -- Match `∑_{t:H}` with `∑_{d:Fin 1→H}` via `(Fin 1 → H) ≃ H`.
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) H).symm _ _ (fun t => ?_)
  -- Collapse the tensor basis product and match the singles (`(-1)^0 = 1`).
  rw [ofMulActionTensorIso_hom_single]
  simp only [mul_one, Fin.val_zero, pow_zero]
  refine congrArg (fun p => MonoidAlgebra.single p (1 : k)) ?_
  refine Prod.ext ?_ ?_
  · -- Front factor `= fun _ => t`.
    funext j
    fin_cases j
    rfl
  · -- Back factor `= c`: the front-inserted `t` sits above position `0`,
    -- so the split back block reproduces the `c`-tuple.
    funext j
    simp only [negSplitFun, Fin.insertNth_zero']
    rw [cons_insertNth_pos, append_fin_zero]
    · refine congrArg c (Fin.ext ?_)
      simp only [finCongr_apply, Fin.val_cast]
    · have hj := j.isLt
      have ht : termEntries (Int.negSucc (n + 1)) = n + 1 + 1 := termEntries_negSucc (n + 1)
      omega

-- Long proof (54 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Yes: a `finCongr` reindex of the outer sum and a three-way
--   (`Prod.ext` front / back / coefficient) match; the back factor needs a `succAboveCases` split.
-- * A general lemma to extract? No second consumer of this index arithmetic.
-- * Suboptimal or circular? Neither.
/-- **Tail residual of `diagonalφ_chain_neg_edge`** (co-face positions `pos = i.succ`), in the
same bound-arity frame as `negEdge_lead_frame`: the interior insertions give RHS term 2, the
sign-shifted back insertion sum of the `φneg` neighbour.

blueprint.tex `cup:tate` (negative degree formula, edge `p = -1`; AW back insertions). -/
private lemma negEdge_tail_frame (n : ℕ) {L M : ℕ} (c : Fin L → H)
    (e₀ : 0 + M + 1 = L) (e₁ : termEntries (-1 : ℤ) = 0 + 1)
    (e₂ : termEntries (Int.negSucc (n + 1)) = M + 1) (e₄ : 0 + n + 2 = L) :
    ∑ i : Fin (0 + M + 1), ∑ t : H, MonoidAlgebra.single
        ((fun j => (negSplitFun 0 M (Fin.insertNth i.succ t fun l => c (finCongr e₀ l))).1
            (finCongr e₁ j)),
          (fun j => (negSplitFun 0 M (Fin.insertNth i.succ t fun l => c (finCongr e₀ l))).2
            (finCongr e₂ j)))
        ((1 : k) * (-1 : k) ^ (i.succ : ℕ))
      = (((-1 : ℤ).negOnePow : ℤˣ) : ℤ) •
        (tensorIso (termIso k H (-1)) (termIso k H (Int.negSucc (n + 1)))
          ≪≫ ofMulActionTensorIso (k := k) (H := H) (Fin (termEntries (-1 : ℤ)) → H)
              (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom
        ((termIso k H (Int.negSucc 0)).inv.hom
            (MonoidAlgebra.single (negSplitFun 0 n (c ∘ finCongr e₄)).1 1) ⊗ₜ[k]
          (termIso k H (Int.negSucc (n + 1))).inv.hom
            (∑ pos, ∑ τ : H, MonoidAlgebra.single
              (Fin.insertNth pos τ (negSplitFun 0 n (c ∘ finCongr e₄)).2)
              ((1 : k) * (-1) ^ (pos : ℕ)))) := by
  -- Tail `pos = i.succ` → RHS term 2 (sign-shifted back insertion sum).
  -- Inserting `t` at an interior vertex `pos = i.succ ≥ 1` fixes the split
  -- first entry `a₁ = (negSplitFun 0 n c).1` and pushes the inserted `t`
  -- into the back block `back₂ = (negSplitFun 0 n c).2` at position `i`,
  -- with the sign flip `(-1)^{i+1} = -(-1)^i`.  The RHS coefficient
  -- `(-1).negOnePow = -1`; expanding `iso.hom` via
  -- `ofMulActionTensorIso_hom_single` and distributing over the back
  -- `∑ pos ∑ τ` sum matches term by term.
  have hcol := negEdge_tensorIso_single_collapse k H n
  -- Normalise the RHS coefficient `(-1).negOnePow = -1` and distribute the
  -- iso over the back `∑ pos ∑ τ` sum.
  rw [Int.negOnePow_odd (-1) (by decide)]
  simp only [Units.val_neg, Units.val_one, neg_one_zsmul, map_sum,
    TensorProduct.tmul_sum, hcol]
  simp only [← Finset.sum_neg_distrib, ← MonoidAlgebra.single_neg]
  -- Bridge the differing (defeq) outer index types via `finCongr`.
  apply Fintype.sum_equiv (finCongr (show 0 + M + 1 = n + 2 by omega))
  intro i
  apply Finset.sum_congr rfl
  intro t _
  refine congr_arg₂ MonoidAlgebra.single (Prod.ext ?_ ?_) ?_
  · -- Front factor: unchanged (`= a₁`).
    funext j
    have he1 : termEntries (-1 : ℤ) = 1 := rfl
    have hj := j.isLt
    simp only [negSplitFun, Function.comp_apply, finCongr_apply, Fin.val_cast]
    rw [show (⟨↑j, by omega⟩ : Fin (0 + M + 2)) = Fin.succAbove i.succ 0 from by
        rw [Fin.succ_succAbove_zero]; apply Fin.ext; simp only [Fin.val_zero]; omega,
      Fin.insertNth_apply_succAbove]
    congr 1
    apply Fin.ext; simp only [Fin.val_cast, Fin.val_zero]; omega
  · -- Back factor: `= (finCongr i).insertNth t back₂`.
    funext j
    simp only [negSplitFun, Function.comp_apply, finCongr_apply, Fin.val_cast]
    refine Fin.succAboveCases
      (Fin.cast (show 0 + M + 1 = n + 2 by omega) i) ?_ (fun m => ?_) j
    · rw [Fin.insertNth_apply_same,
        show (⟨0 + 1 + ↑(Fin.cast (show 0 + M + 1 = n + 2 by omega) i), by omega⟩
                : Fin (0 + M + 2)) = i.succ from by
          apply Fin.ext; simp only [Fin.val_succ, Fin.val_cast]; omega,
        Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove,
        show (⟨0 + 1 + ↑(Fin.succAbove (Fin.cast (show 0 + M + 1 = n + 2 by omega) i) m),
                by omega⟩ : Fin (0 + M + 2))
              = Fin.succAbove i.succ ⟨0 + 1 + ↑m, by omega⟩ from by
          apply Fin.ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
            apply_ite Fin.val, Fin.val_cast]
          split_ifs <;> omega,
        Fin.insertNth_apply_succAbove]
      congr 1
  · -- Coefficient: `1 * (-1)^{i+1} = -(1 * (1 * (-1)^i))`.
    simp only [Fin.val_succ, finCongr_apply, Fin.val_cast, one_mul, pow_succ]
    ring

-- blueprint.tex `cup:tate` (negative degree formula, edge `p = -1, q ≤ -2`).
-- branch extracted from `diagonalφ_chain_neg` (rule 7).
-- Long proof (54 lines, was 181), PORT_STANDARD rule 7.
-- * Is the length necessary? Yes: ext reduction (`termIso_inv_single_hom_ext`), codomain
--   injectivity, the three transport bridges of `DiagonalNegEdgeBridge`; the two AW residuals
--   are the bound-arity frame lemmas `negEdge_lead_frame` / `negEdge_tail_frame`.
-- * A general lemma to extract, or a construction to fix? Done (port-cup-l10-1-1-1).
-- * Suboptimal or circular? Not circular; strategy mirrors `diagonalφ_chain_minusPlus_AW_match`.
private theorem diagonalφ_chain_neg_edge (p q : ℤ) (hp : p ≤ -1) (hq : q ≤ -1)
    (hpb : p = -1) (hqb : ¬q = -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  rw [diagonalφ_neg k H p q hp hq]
  -- `p = -1, q ≤ -2`: `(p+1,q) = (0,q)` is `phiPosNeg`,
  -- `(p,q+1) = (-1,q+1)` stays `φneg`.
  have : NeZero (-((p + 1) + q)).toNat := ⟨by omega⟩
  rw [diagonalφ_posNeg k H (p + 1) q (by omega) hq (by omega),
      diagonalφ_neg k H p (q + 1) hp (by omega)]
  -- Reduce to a basis single, fire the three transport bridges of
  -- `CFT/Cup/DiagonalNegEdgeBridge.lean`, then match the residual
  -- Alexander–Whitney τ-sum (analogue of `diagonalφ_chain_minusPlus_AW_match`).
  subst hpb
  -- Write `q = negSucc (n+1)` so the boundary arithmetic (`0 + q = q`,
  -- `-(q+1)-1 = n`) collapses definitionally to the bridge forms.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = Int.negSucc (n + 1) :=
    ⟨(-q).toNat - 2, by rw [Int.negSucc_eq]; omega⟩
  refine termIso_inv_single_hom_ext k H fun c => ?_
  simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply]
  -- Injectivity of the codomain permutation-module identification.
  have hI : Function.Injective
      ((tensorIso (termIso k H (-1)) (termIso k H (Int.negSucc (n + 1)))
          ≪≫ ofMulActionTensorIso (k := k) (H := H)
              (Fin (termEntries (-1 : ℤ)) → H)
              (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom) := by
    intro a b hab
    have := congrArg (tensorIso (termIso k H (-1)) (termIso k H (Int.negSucc (n + 1)))
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries (-1 : ℤ)) → H)
            (Fin (termEntries (Int.negSucc (n + 1))) → H)).inv.hom hab
    rwa [Rep.inv_hom_apply, Rep.inv_hom_apply] at this
  apply hI
  rw [map_add]
  have : NeZero (-(Int.negSucc (n + 1))).toNat := ⟨by omega⟩
  -- Re-fold the distributed LHS leg and fire the LHS transport bridge.
  conv_lhs => enter [2]; rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp]
  simp only [Int.reduceNeg, Int.reduceSub, Int.toNat_zero]
  rw [lhs_reindexDiag_negEdge_single (Int.negSucc (n + 1)) (by omega) c 1]
  -- RHS term 2 (`φneg`) bridge, after pushing the `Int.negOnePow` zsmul through `.hom`.
  rw [Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply]
  rw [rhsTerm2_reindexDiag_negEdge_single' k H n
        (-(Int.negSucc (n + 1) + 1) - 1).toNat (by omega) c]
  -- RHS term 1 (norm seam) via the degree-cast wrapper, which keeps the seam `-1+1`
  -- and the arities `subst`-able (avoids a `whnf` defeq timeout).
  have : NeZero (-((-1 : ℤ) + 1 + Int.negSucc (n + 1))).toNat := ⟨by omega⟩
  have : NeZero (-(Int.negSucc (n + 1))).toNat := ⟨by omega⟩
  rw [rhsTerm1_seam_reindexDiag_negEdge_single' k H n ((-1 : ℤ) + 1) (by norm_num)
        ((-1 + 1 : ℤ).toNat) (-((-1 : ℤ) + 1 + Int.negSucc (n + 1))).toNat
        (by decide) (by omega) c 1]
  -- Alexander–Whitney leading-vertex split of the LHS `τ`-sum over `pos : Fin (n+3)`:
  -- `pos = 0` is RHS term 1 (norm seam, via `(Fin 1 → H) ≃ H`); `pos = i.succ` is
  -- RHS term 2 (back insertion, sign `(-1)^{i+1} = -(-1)^i`).
  rw [Fin.sum_univ_succ]
  refine congr_arg₂ (· + ·) ?_ ?_
  · exact negEdge_lead_frame k H n c
      (by rw [show (-1 + Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc (n + 1) by ring,
          termEntries_negSucc]; omega)
      _ (by simp [termEntries_negSucc]) _ _ (by omega)
  · exact negEdge_tail_frame k H n c
      (by rw [show (-1 + Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc (n + 1) by ring,
          termEntries_negSucc]; omega)
      _ (by simp [termEntries_negSucc]) _

/-- **Codomain tensor-transport bridge.**  Strips a `(eqToHom ⊗ₘ eqToHom)`
codomain relabel off a tensor of two `termIso`-basis singles, relabelling both
index tuples by `Fin.cast` and preserving arbitrary coefficients `r, s`.  This
is the tensor/arbitrary-coefficient analogue of `eqToHom_termIso_inv_single'`
(single factor, coefficient `1`), needed to move the residual `q = -1` boundary
goal of `diagonalφ_chain_plusMinus` into the clean `ℕ`-degree frame of
`diagonalφ_chain_plusMinus_AW_match`.  Proved by `subst`.

blueprint.tex `cup:tate` (proof, mixed degree formula, transport bookkeeping). -/
lemma eqToHom_tensor_termIso_inv_single (a a' b b' : ℤ) (ha : a = a') (hb : b = b')
    (u : Fin (termEntries a) → H) (r : k) (w : Fin (termEntries b) → H) (s : k) :
    (Rep.Hom.hom (eqToHom (show (X).X a = (X).X a' by rw [ha]) ⊗ₘ
        eqToHom (show (X).X b = (X).X b' by rw [hb])))
      ((termIso k H a).inv.hom (MonoidAlgebra.single u r) ⊗ₜ[k]
       (termIso k H b).inv.hom (MonoidAlgebra.single w s))
    = (termIso k H a').inv.hom
        (MonoidAlgebra.single (fun i => u (Fin.cast (by rw [ha]) i)) r)
      ⊗ₜ[k] (termIso k H b').inv.hom
        (MonoidAlgebra.single (fun i => w (Fin.cast (by rw [hb]) i)) s) := by
  subst ha hb
  simp []

/-- **LHS wrapper-strip of the interior negative branch** (`p, q ≤ -2`) of `diagonalφ_chain_neg`,
in the bound-arity frame of `CFT/Cup/DiagonalNegNeg.lean`: the arities `A = (-p - 1).toNat`,
`B = (-q - 1).toNat`, `L = termEntries (p + q + 1)` are bound naturals tied only by the relabel
equations, so after `subst` the co-face sum of the `φneg` LHS leg is, factor by factor, the clean
`Fin (m + 1 + (n + 1) + 1)` sum of `diagonalφ_chain_neg_interior_AW_match`.

blueprint.tex `cup:tate` (negative degree formula, interior; transport bookkeeping). -/
private lemma neg_interior_lhs_frame (m n : ℕ) {A B L : ℕ} (c : Fin L → H)
    (hA : A = m + 1) (hB : B = n + 1) (e₀ : A + B + 2 = L + 1) (e₁ : m + 1 + (n + 1) + 1 = L)
    (h₁ : (X).X (-((A + 1 : ℕ) : ℤ)) = (X).X (Int.negSucc (m + 1)))
    (h₂ : (X).X (-((B + 1 : ℕ) : ℤ)) = (X).X (Int.negSucc (n + 1))) :
    (eqToHom h₁ ⊗ₘ eqToHom h₂).hom
      (∑ pos : Fin (L + 1), ∑ t : H, (-1 : k) ^ (pos : ℕ) •
        ((termIso k H (-((A + 1 : ℕ) : ℤ))).inv.hom
            (MonoidAlgebra.single
              (negSplitFun A B fun x =>
                Fin.insertNth (α := fun _ => H) pos t c (finCongr e₀ x)).1 (1 : k))
          ⊗ₜ[k] (termIso k H (-((B + 1 : ℕ) : ℤ))).inv.hom
            (MonoidAlgebra.single
              (negSplitFun A B fun x =>
                Fin.insertNth (α := fun _ => H) pos t c (finCongr e₀ x)).2 (1 : k))))
    = ∑ pos : Fin (m + 1 + (n + 1) + 1 + 1), ∑ t : H, (-1 : k) ^ (pos : ℕ) •
        ((termIso k H (Int.negSucc (m + 1))).inv.hom
            (MonoidAlgebra.single
              (negSplitFun (m + 1) (n + 1) (Fin.insertNth pos t (c ∘ finCongr e₁))).1 (1 : k))
          ⊗ₜ[k] (termIso k H (Int.negSucc (n + 1))).inv.hom
            (MonoidAlgebra.single
              (negSplitFun (m + 1) (n + 1) (Fin.insertNth pos t (c ∘ finCongr e₁))).2
                (1 : k))) := by
  subst hA hB e₁
  rw [map_sum]
  refine Finset.sum_congr rfl (fun pos _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [map_smul, eqToHom_tensor_termIso_inv_single k H (-(↑(m + 1 + 1) : ℤ)) (Int.negSucc (m + 1))
    (-(↑(n + 1 + 1) : ℤ)) (Int.negSucc (n + 1)) (by omega) (by omega)]
  simp only [finCongr_apply]
  refine congrArg₂ (· • ·) rfl (congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_)
  all_goals
    refine congrArg _ (congrArg (fun u => MonoidAlgebra.single u (1 : k)) ?_)
    funext i
    simp only [negSplitFun, Fin.val_cast]
    apply fin_insertNth_congr_val
    · simp
    · simp
    · intro a a' ha
      simp only [Function.comp_apply, finCongr_apply]
      exact congrArg c (Fin.ext (by simp [ha]))

-- blueprint.tex `cup:tate` (negative degree formula, interior `p, q ≤ -2`).
-- branch extracted from `diagonalφ_chain_neg` (rule 7).
-- Long proof (83 lines, was 158), PORT_STANDARD rule 7.
-- * Is the length necessary? Yes: basis reduction, the three composite bridges, then `convert`
--   onto the ℕ-indexed core `diagonalφ_chain_neg_interior_AW_match`, then the LHS residual
--   (frame lemma `neg_interior_lhs_frame`) and the two RHS addend bridges.
-- * A general lemma to extract, or a construction to fix? Done (port-cup-l10-1-1-1): the ext
--   preamble, the local `hstrip` (= `eqToHom_tensor_termIso_inv_single`, moved up), the frame.
-- * Suboptimal or circular? Not circular (the core is proved above, independently).
private theorem diagonalφ_chain_neg_interior (p q : ℤ) (hp : p ≤ -1) (hq : q ≤ -1)
    (hpb : ¬p = -1) (hqb : ¬q = -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  rw [diagonalφ_neg k H p q hp hq]
  -- Interior `p ≤ -2, q ≤ -2`: both neighbours stay in the `φneg` branch.
  rw [diagonalφ_neg k H (p + 1) q (by omega) hq,
      diagonalφ_neg k H p (q + 1) hp (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = Int.negSucc (m + 1) :=
    ⟨(-p).toNat - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = Int.negSucc (n + 1) :=
    ⟨(-q).toNat - 2, by omega⟩
  -- Step 1 (mirrors the positive interior reduction in case D of
  -- `diagonalφ_chain_negPos`): cancel the leading `termIso`, reduce the
  -- morphism equality to evaluation on a basis single
  -- `(termIso (p+q+1)).inv.hom (single c 1)`, and distribute both sides to
  -- `.hom`-of-single form.  The residual (substitute the three interior-neg
  -- composite lemmas `φneg_comp_dcomp_negSucc_single`,
  -- `φneg_comp_dTensorOne_termIso_inv_single`,
  -- `φneg_comp_oneTensorD_termIso_inv_single`, then the dual
  -- Alexander–Whitney τ-sum reindexing) is deferred to cup-12-1-2-2-7-4.
  refine termIso_inv_single_hom_ext k H fun c => ?_
  simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply]
  -- Substitute the three integer-frame composite bridges.  The LHS bridge is
  -- stated in composite `(d ≡≫ reindexDiag).hom` form; distribute it to the
  -- nested `.hom (….hom …)` form of the goal.  The back bridge carries the
  -- `Int.negOnePow p •` scalar *outside* the application, so push the goal's
  -- morphism-level zsmul out to match it (`Rep.zsmul_hom`).
  have hL := diagonalφ_neg_lhs_single k (Int.negSucc (m + 1)) (Int.negSucc (n + 1))
    (by omega) (by omega) c
  have hF := diagonalφ_neg_rhs_front_single k (Int.negSucc (m + 1)) (Int.negSucc (n + 1))
    (by omega) (by omega) c
  have hB := diagonalφ_neg_rhs_back_single k (Int.negSucc (m + 1)) (Int.negSucc (n + 1))
    (by omega) (by omega) c
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hL
  rw [hL, hF]
  rw [Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply, hB]
  -- Pull the back scalar inside its wrapper, then `convert` onto the wrapper-free core
  -- `diagonalφ_chain_neg_interior_AW_match`: what remains are the LHS and RHS
  -- wrapper-strip + `finCongr`/`termIso`-index reindexing bridges.
  rw [← map_zsmul]
  convert diagonalφ_chain_neg_interior_AW_match k H m n
    (c ∘ finCongr (show m + 1 + (n + 1) + 1
        = termEntries (Int.negSucc (m + 1) + Int.negSucc (n + 1) + 1) by
      rw [show (Int.negSucc (m + 1) + Int.negSucc (n + 1) + 1 : ℤ)
          = Int.negSucc (m + n + 2) by omega, termEntries_negSucc]; omega)) using 1
  · exact neg_interior_lhs_frame k H m n c (by omega) (by omega) _ _ _ _
  · -- RHS wrapper-strip + reindex bridge (front + negOnePow-signed back).
    -- Honest `map_add` split (the two RHS neighbour terms live in the same
    -- tensor module `X_{negSucc(m+1)} ⊗ X_{negSucc(n+1)}`, but carry
    -- *different* codomain wrappers `eqToHom ⊗ₘ eqToHom`, so they must be
    -- peeled separately).  This discharges the additive structure and
    -- isolates the two independent single-addend wrapper-strip + reindex
    -- bridges (front `d⊗1` term; `negOnePow`-signed back `1⊗d` term).
    refine congr_arg₂ (· + ·) ?_ ?_
    · -- Front `d⊗1` neighbour: wrapped (sum⊗single) = clean (sum⊗single).
      have hTE : termEntries (Int.negSucc (m + 1) + Int.negSucc (n + 1) + 1)
          = m + 1 + (n + 1) + 1 := by
        rw [show (Int.negSucc (m + 1) + Int.negSucc (n + 1) + 1 : ℤ)
            = Int.negSucc (m + n + 2) by omega, termEntries_negSucc]; omega
      exact diagonalφ_neg_front_addend_bridge k H
        (-(Int.negSucc (m + 1) + 1) - 1).toNat (-Int.negSucc (n + 1) - 1).toNat m (n + 1)
        (by omega) (by omega)
        (c ∘ ⇑(finCongr (termEntries_neg_split (Int.negSucc (m + 1)) (Int.negSucc (n + 1))
          (by omega) (by omega)).symm))
        ((c ∘ ⇑(finCongr hTE.symm)) ∘ ⇑(finCongr (by omega)))
        (fun i => by
          simp only [Function.comp_apply, finCongr_apply, Fin.cast_cast])
    · -- Back `1⊗d` neighbour (carrying `negOnePow (negSucc (m+1))`):
      -- wrapped (single⊗sum) = clean (single⊗sum).
      -- Pull the `negOnePow` scalar out of the codomain wrapper and reconcile
      -- the `ℤ`-`zsmul` (goal LHS) with the `k`-scalar smul (clean RHS).
      rw [map_zsmul, Int.cast_smul_eq_zsmul k]
      congr 1
      exact diagonalφ_chain_neg_interior_back_reindex k H m n _ _ (by omega) (by omega) c
        (by
          obtain ⟨N, hN⟩ : ∃ N : ℕ,
              Int.negSucc (m + 1) + Int.negSucc (n + 1) + 1 = Int.negSucc N :=
            ⟨m + n + 2, by omega⟩
          rw [hN, termEntries_negSucc]; omega)
        (by
          obtain ⟨N, hN⟩ : ∃ N : ℕ,
              Int.negSucc (m + 1) + Int.negSucc (n + 1) + 1 = Int.negSucc N :=
            ⟨m + n + 2, by omega⟩
          rw [hN, termEntries_negSucc]; omega)
        (by omega)

/-- **The chain identity, restricted to `p, q ≤ -1`** (the negative branch `φneg`
of `diagonalφ`).  The neighbours `(p+1, q)`, `(p, q+1)` may cross into the mixed
ranges when `p = -1` or `q = -1`; those boundary crossings are handled inside the
proof.  The negative half uses `X_{-i} ≅ X_{i-1}`.

blueprint.tex `cup:tate` (proof, negative degree formula). -/
theorem diagonalφ_chain_neg (p q : ℤ) (hp : p ≤ -1) (hq : q ≤ -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  -- The `(p,q)` occurrence is `φneg`; case on the two boundary crossings of the
  -- neighbours (each branch is a private theorem above):
  --   * `(p+1,q)` stays `φneg` for `p ≤ -2` and crosses to the `phiPosNeg`
  --     branch at `p = -1` (where `(p+1,q) = (0,q)`, `0 ≥ 0`, `q ≤ -1`,
  --     `p+q+1 = q < 0`);
  --   * `(p,q+1)` stays `φneg` for `q ≤ -2` and crosses to the `phiNegPos`
  --     branch at `q = -1` (where `(p,q+1) = (p,0)`, `p ≤ -1`, `0 ≥ 0`,
  --     `p+q+1 = p < 0`).
  by_cases hpb : p = -1
  · by_cases hqb : q = -1
    · exact diagonalφ_chain_neg_corner k H p q hp hq hpb hqb
    · exact diagonalφ_chain_neg_edge k H p q hp hq hpb hqb
  · by_cases hqb : q = -1
    · -- `p ≤ -2, q = -1`: `(p+1,q)` stays `φneg`,
      -- `(p,q+1) = (p,0)` is `phiNegPos`.
      rw [diagonalφ_neg k H p q hp hq]
      have : NeZero (-(p + (q + 1))).toNat := ⟨by omega⟩
      rw [diagonalφ_neg k H (p + 1) q (by omega) hq,
          diagonalφ_negPos k H p (q + 1) hp (by omega) (by omega)]
      -- After substituting the three branch formulas the goal is exactly the
      -- composite-form matching identity `diagonalφ_neg_seam_matching`.  Its
      -- basis-tuple discharge (via the three frame helpers of
      -- `DiagonalNegNeg.lean`) is deferred downstream to avoid the import cycle
      -- (those helpers import this file); mirrors `diagonalφ_negPos_seam_matching`.
      exact diagonalφ_neg_seam_matching k H p q (by omega) hqb
    · exact diagonalφ_chain_neg_interior k H p q hp hq hpb hqb

/-- **Pure Alexander–Whitney combinatorial matching for the `q = -1` boundary of
the mixed chain identity** (`phiPlusMinus` branch, clean `ℕ`-degree frame).

This is the residual combinatorial identity of `diagonalφ_chain_plusMinus`'s
`q = -1` boundary branch after the three `reindexDiag`/`eqToHom` bridge lemmas
have been consumed and both codomain transports stripped: the LHS positive
face `τ`-sum of the front block `plusMinusFront P 1` matches the alternating
face-drop `τ`-sum of `plusMinusFront (P+1) 1` (term1) plus the `H`-norm seam
(term2), with the shared middle-vertex (last) face of term1 cancelling term2 via
the sign relation `(-1)^{P+2} = -(-1)^{P+1}`.

This is the front/back mirror of the fully-proven
`diagonalφ_chain_minusPlus_AW_match` (the `p = -1` boundary), with the
Alexander–Whitney split taken at the *trailing* vertex (`Fin.sum_univ_castSucc`)
instead of the leading one.

blueprint.tex `cup:tate` (proof, mixed degree formula, norm seam, q=-1 boundary,
AW combinatorial matching). -/
-- Long proof (140 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: per-`τ` face-drop sum split at the trailing vertex plus
--   the last-vertex collapse of the front block.
-- * A general lemma to extract, or a construction to fix? Extraction attempt: the face-drop
--   naturality facts are already private helpers; the residual is one `Finset.sum` chain with no
--   repeated middle.
-- * Suboptimal or circular? Strategy as blueprint; not circular.
theorem diagonalφ_chain_plusMinus_AW_match (P : ℕ)
    (c : Fin (P + 1 + 1) → H) :
    (∑ j : Fin (P + 1 + 1), (Int.negOnePow (j : ℤ) : k) •
        ∑ τ : Fin 1 → H,
          ((termIso k H ((P : ℤ) + 1)).inv.hom
              (MonoidAlgebra.single (plusMinusFront P 1 (fun l => c (j.succAbove l)) τ) (1 : k)))
            ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k))))
      = (∑ τ : Fin 1 → H,
          ((termIso k H ((P : ℤ) + 1)).inv.hom
              (∑ i : Fin (P + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single (faceDrop (H := H) i (plusMinusFront (P + 1) 1 c τ)) (1 : k)))
            ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k))))
        + (Int.negOnePow ((P : ℤ) + 1) : k) •
          (((termIso k H ((P : ℤ) + 1)).inv.hom
              (MonoidAlgebra.single (phiNonnegBasis (H := H) (P + 1) 0 c).1 (1 : k)))
            ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
              (Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h)
                  (1 : k)))) := by
  -- Last-vertex face-drop of the front block `plusMinusFront (P+1) 1 c τ` drops
  -- the shared middle vertex `τ₀`, collapsing to the pure `c`-block
  -- `phiNonnegBasis (P+1) 0 c`.
  have hz : ∀ τ : Fin 1 → H,
      faceDrop (H := H) (Fin.last (P + 1 + 1)) (plusMinusFront (P + 1) 1 c τ)
        = (phiNonnegBasis (H := H) (P + 1) 0 c).1 := by
    intro τ
    funext l
    simp only [faceDrop, Fin.succAbove_last, plusMinusFront, phiNonnegBasis]
    rw [show (finCongr (termEntries_add_left_arity (P + 1) 1) l.castSucc)
          = Fin.castAdd 1 (Fin.cast (termEntries_ofNat (P + 1)).symm l) from
          Fin.ext rfl, Fin.append_left]
    exact congrArg c (Fin.ext rfl)
  -- The `castSucc`-indexed faces drop a `c`-entry, giving the LHS positive face.
  have hs : ∀ (τ : Fin 1 → H) (j : Fin (P + 1 + 1)),
      faceDrop (H := H) j.castSucc (plusMinusFront (P + 1) 1 c τ)
        = plusMinusFront P 1 (fun l => c (j.succAbove l)) τ := by
    intro τ j
    funext l
    simp only [faceDrop, plusMinusFront]
    refine Fin.lastCases ?_ (fun m => ?_) l
    · -- trailing `τ₀` vertex: both sides evaluate to `τ 0`.
      rw [show (finCongr (termEntries_add_left_arity (P + 1) 1)
              (j.castSucc.succAbove (Fin.last (P + 1))))
            = Fin.natAdd (termEntries ((P + 1 : ℕ) : ℤ)) (0 : Fin 1) from
            Fin.ext (by
              rw [finCongr_apply_coe,
                Fin.succAbove_castSucc_of_le j (Fin.last (P + 1)) (Fin.le_last j)]
              rfl),
        show (finCongr (termEntries_add_left_arity P 1) (Fin.last (P + 1)))
            = Fin.natAdd (termEntries ((P : ℕ) : ℤ)) (0 : Fin 1) from
            Fin.ext rfl,
        Fin.append_right, Fin.append_right]
    · -- interior `c` vertex `l = castSucc m`: shift the drop through `j.succAbove`.
      rw [show (finCongr (termEntries_add_left_arity P 1) m.castSucc)
            = Fin.castAdd 1 (Fin.cast (termEntries_ofNat P).symm m) from Fin.ext rfl,
        Fin.append_left,
        show (finCongr (termEntries_add_left_arity (P + 1) 1)
              (j.castSucc.succAbove m.castSucc))
            = Fin.castAdd 1 (Fin.cast (termEntries_ofNat (P + 1)).symm (j.succAbove m)) from
            Fin.ext (by rw [Fin.castSucc_succAbove_castSucc]; rfl),
        Fin.append_left]
      exact congrArg c (Fin.ext rfl)
  -- Per-`τ` face-drop-sum split at the trailing vertex.
  have key : ∀ τ : Fin 1 → H,
      (termIso k H ((P : ℤ) + 1)).inv.hom
        (∑ i : Fin (P + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
          MonoidAlgebra.single (faceDrop (H := H) i (plusMinusFront (P + 1) 1 c τ)) (1 : k))
        = (∑ j : Fin (P + 1 + 1), (Int.negOnePow (j : ℤ) : k) •
            (termIso k H ((P : ℤ) + 1)).inv.hom
              (MonoidAlgebra.single (plusMinusFront P 1 (fun l => c (j.succAbove l)) τ) (1 : k)))
          + (Int.negOnePow ((P : ℤ) + 1 + 1) : k) •
            (termIso k H ((P : ℤ) + 1)).inv.hom
              (MonoidAlgebra.single (phiNonnegBasis (H := H) (P + 1) 0 c).1 (1 : k)) := by
    intro τ
    rw [map_sum, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hs τ j, show ((j.castSucc : Fin (P + 1 + 1 + 1)) : ℤ) = (j : ℤ) by simp]
      rw [map_smul]
    · rw [hz τ, show ((Fin.last (P + 1 + 1) : Fin (P + 1 + 1 + 1)) : ℤ) = (P : ℤ) + 1 + 1 by
        simp [Fin.val_last]]
      rw [map_smul]
  -- The common back factor `B = ∑_h single(fun _ => h)` and its `∑_τ` form.
  have hback : ∀ τ : Fin 1 → H,
      (termIso k H (-(1 : ℤ))).inv.hom (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k))
        = (termIso k H (-(1 : ℤ))).inv.hom
            (MonoidAlgebra.single (fun _ : Fin 1 => τ 0) (1 : k)) := by
    intro τ
    congr 2
    funext j
    exact congrArg τ (Subsingleton.elim _ _)
  -- Set the common double sum `S` and the seam tensor `ST`.
  set S := ∑ τ : Fin 1 → H, ∑ j : Fin (P + 1 + 1),
      (Int.negOnePow (j : ℤ) : k) •
        (((termIso k H ((P : ℤ) + 1)).inv.hom
            (MonoidAlgebra.single (plusMinusFront P 1 (fun l => c (j.succAbove l)) τ) (1 : k)))
          ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
            (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k)))) with hSdef
  set ST :=
      ((termIso k H ((P : ℤ) + 1)).inv.hom
          (MonoidAlgebra.single (phiNonnegBasis (H := H) (P + 1) 0 c).1 (1 : k)))
        ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
          (Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h)
              (1 : k))) with hSTdef
  -- LHS `= S` (pull the sign inside and swap the two sums).
  have hLS :
      (∑ j : Fin (P + 1 + 1), (Int.negOnePow (j : ℤ) : k) •
          ∑ τ : Fin 1 → H,
            ((termIso k H ((P : ℤ) + 1)).inv.hom
                (MonoidAlgebra.single (plusMinusFront P 1 (fun l => c (j.succAbove l)) τ) (1 : k)))
              ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
                (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k)))) = S := by
    rw [hSdef, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.smul_sum]
  -- term1 `= S + (-1)^{P+2} • ST`.
  have hT1 :
      (∑ τ : Fin 1 → H,
          ((termIso k H ((P : ℤ) + 1)).inv.hom
              (∑ i : Fin (P + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single (faceDrop (H := H) i (plusMinusFront (P + 1) 1 c τ)) (1 : k)))
            ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k))))
        = S + (Int.negOnePow ((P : ℤ) + 1 + 1) : k) • ST := by
    have hb : ∀ τ : Fin 1 → H,
        ((termIso k H ((P : ℤ) + 1)).inv.hom
            (∑ i : Fin (P + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
              MonoidAlgebra.single (faceDrop (H := H) i (plusMinusFront (P + 1) 1 c τ)) (1 : k)))
          ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
            (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k)))
        = (∑ j : Fin (P + 1 + 1), (Int.negOnePow (j : ℤ) : k) •
            (((termIso k H ((P : ℤ) + 1)).inv.hom
                (MonoidAlgebra.single (plusMinusFront P 1 (fun l => c (j.succAbove l)) τ) (1 : k)))
              ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
                (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k)))))
          + (Int.negOnePow ((P : ℤ) + 1 + 1) : k) •
            (((termIso k H ((P : ℤ) + 1)).inv.hom
                (MonoidAlgebra.single (phiNonnegBasis (H := H) (P + 1) 0 c).1 (1 : k)))
              ⊗ₜ[k] ((termIso k H (-(1 : ℤ))).inv.hom
                (MonoidAlgebra.single (plusMinusBack 1 le_rfl τ) (1 : k)))) := by
      intro τ
      rw [key τ]
      simp only [TensorProduct.add_tmul, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    simp only [hb, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) rfl ?_
    rw [hSTdef, ← Finset.smul_sum]
    congr 1
    rw [← TensorProduct.tmul_sum, ← map_sum]
    congr 2
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) H) _ _ (fun τ => ?_)
    congr 1
    funext j
    exact congrArg τ (Subsingleton.elim _ _)
  rw [hLS, hT1]
  have hsgn : (Int.negOnePow ((P : ℤ) + 1 + 1) : k)
      = -(Int.negOnePow ((P : ℤ) + 1) : k) := by
    rw [Int.negOnePow_succ]; simp
  rw [hsgn, neg_smul]
  abel

-- blueprint.tex `cup:tate` (mixed degree formula, boundary `q = -1`).
-- branch extracted from `diagonalφ_chain_plusMinus` (rule 7).
-- Long proof (135 lines, was 143), PORT_STANDARD rule 7.
-- * Is the length necessary? Branch of `diagonalφ_chain_plusMinus` (extracted for
--   rule 7). Necessary: three `reindexDiag`-form bridges, then the `eqToHom` strip into the ℕ
--   frame of `diagonalφ_chain_plusMinus_AW_match`.
-- * A general lemma to extract, or a construction to fix? General lemma: the shared
--   `termIso`-basis-single ext preamble (`termIso_inv_single_hom_ext`); the strip itself is
--   `eqToHom_tensor_termIso_inv_single`.
-- * Suboptimal or circular? Not circular.
private theorem diagonalφ_chain_plusMinus_boundary (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1)
    (hs : 0 ≤ p + q) (hb : q = -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  rw [diagonalφ_plusMinus k H p q hp (by omega) hs,
      diagonalφ_plusMinus k H (p + 1) q (by omega) (by omega) (by omega)]
  -- Boundary `q = -1`: the `(p, q+1) = (p, 0)` neighbour is the positive branch.
  subst hb
  rw [diagonalφ_pos k H p (-1 + 1) hp (by norm_num)]
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = (P : ℤ) + 1 := ⟨(p - 1).toNat, by omega⟩
  refine termIso_inv_single_hom_ext k H fun c => ?_
  simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply]
  -- Rewrite each of the three legs with its `reindexDiag`-form bridge lemma
  -- (`cup-12-1-2-3-2-4-1/2/3`), converting the integer/`reindexDiag` frame of
  -- the boundary chain identity into the clean-`ℕ`-degree frame:
  --   * LHS `X.d ≫ reindexDiag (phiPlusMinus P 1)` → AW positive face sum;
  --   * term1 `reindexDiag (phiPlusMinus (P+1) 1) ≫ (∂⊗1)` → `eqToHom`-transport
  --     of the clean helper `phiPlusMinus_one_comp_dTensorOne_termIso_inv_single`;
  --   * term2 `reindexDiag (phiNonneg (P+1) 0) ≫ (1⊗∂)` → the norm-seam
  --     `eqToHom`-transport of `phiNonneg_comp_oneTensorDSeam_termIso_inv_single`.
  have hlhs := diagonalφ_plusMinus_boundary_lhs_single k H P c 1
  have hterm1 := phiPlusMinus_one_comp_dTensorOne_reindexDiag_termIso_inv_single k H P c 1
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hlhs
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hterm1
  rw [hlhs, hterm1]
  rw [Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply,
      term2_reindexDiag_boundary_termIso_inv_single k H ((P : ℤ) + 1)
        (by omega) (by omega) c 1]
  -- The three legs are now in the clean-`ℕ`-degree frame; what remains is the
  -- pure Alexander–Whitney combinatorial `Finsupp`-sum matching (the `(-1)^p`
  -- last-face / `(↑P+1).negOnePow` term2 cancellation, front τ-sum matching,
  -- and `∑_{h:H}` norm-seam matching), deferred to the final matching task.
  -- Expand term1's inner `(X.d ⊗ 𝟙) ∘ phiPlusMinus (P+1) 1 ∘ termIso.inv`
  -- (clean helper `phiPlusMinus_one_comp_dTensorOne_termIso_inv_single (P+1)`)
  -- into the τ-sum of the alternating face-drop sum of `plusMinusFront (P+1) 1`.
  -- After this rewrite the residual is a PURE `Finsupp`/tensor identity: the
  -- LHS positive face `τ`-sum vs term1's face-drop `τ`-sum plus the
  -- `(↑P+1).negOnePow`-scaled norm seam, all in the clean frame modulo the two
  -- codomain `eqToHom ⊗ eqToHom` transports.  See task notes for the reduced
  -- goal and the remaining AW face-cancellation / norm-seam matching route.
  rw [phiPlusMinus_one_comp_dTensorOne_termIso_inv_single (k := k) (H := H) (P + 1)]
  -- The residual is the pure Alexander–Whitney combinatorial matching, now
  -- fully proven (in the clean ℕ-degree frame) as
  -- `diagonalφ_chain_plusMinus_AW_match`.  What remains here is only the
  -- `eqToHom ⊗ eqToHom` codomain-transport strip (via `map_sum`,
  -- `Rep.hom_tensorHom`, `Representation.IntertwiningMap.tensor_apply`,
  -- `eqToHom_termIso_inv_single'`) plus the LHS coefficient reshape
  -- `single _ (1 * (-1)^j) = (-1)^j • single _ 1`, after which the goal is
  -- `exact diagonalφ_chain_plusMinus_AW_match k H P (c ∘ finCongr _)`.
  -- **Machine-checked reduction.**  The pure Alexander–Whitney combinatorial
  -- core is discharged by consuming `diagonalφ_chain_plusMinus_AW_match` (in the
  -- clean ℕ-degree frame at `c' := c ∘ finCongr`); `convert … using 2` then
  -- splits the residual into exactly the three *pure transport strips* between
  -- the goal's `.toNat`/`eqToHom`-wrapped frame and the clean frame:
  --   * LHS strip  (cup-12-1-2-3-2-4-4-1-1): distribute the `eqToHom ⊗ eqToHom`
  --     over the `∑ j ∑ τ` and strip both codomain transports (bridge
  --     `eqToHom_tensor_termIso_inv_single`), reshaping the `single _ (1*(-1)^j)`
  --     coefficient to the outer `negOnePow j •` and matching the `Fin.cast`
  --     relabel of `plusMinusFront (↑P+1+-1).toNat (- -1).toNat` with
  --     `plusMinusFront P 1`;
  --   * term1 strip (cup-12-1-2-3-2-4-4-1-2): same eqToHom strip on the
  --     face-drop `∑ i` sum, matching `c ∘ finCongr` with `c'`;
  --   * term2 strip (cup-12-1-2-3-2-4-4-1-3): `one_smul`, the `(↑P+1).toNat = P+1`
  --     / `phiNonnegBasis ∘ finCongr` relabel, and the `ℤ`-smul ↔ `k`-smul
  --     coefficient cast on the norm seam.
  -- Each strip is strictly smaller than the original obligation (which bundled
  -- both the combinatorics AND the transports) and they are mutually independent.
  have hc : termEntries ((P : ℤ) + 1 + -1 + 1) = P + 1 + 1 := by
    rw [show ((P : ℤ) + 1 + -1 + 1) = ((P + 1 : ℕ) : ℤ) by push_cast; ring,
      termEntries_ofNat]
  set c' : Fin (P + 1 + 1) → H := fun i => c (finCongr hc.symm i) with hc'
  convert diagonalφ_chain_plusMinus_AW_match k H P c' using 2
  · -- LHS strip: distribute the codomain `eqToHom ⊗ eqToHom` over `∑ j ∑ τ`,
    rw [map_sum]
    have hj : ((P : ℤ) + 1 + -1).toNat + 1 + 1 = P + 1 + 1 := by omega
    refine Fintype.sum_equiv (finCongr hj) _ _ (fun j => ?_)
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [eqToHom_tensor_termIso_inv_single k H
          ((((P : ℤ) + 1 + -1).toNat : ℤ) + ((- (-1 : ℤ)).toNat : ℤ)) ((P : ℤ) + 1)
          (-((- (-1 : ℤ)).toNat : ℤ)) (-1) (by omega) (by omega)
          _ (1 * (-1 : k) ^ (j : ℕ)) _ 1,
        one_mul,
        show ((((((finCongr hj j : Fin (P + 1 + 1)) : ℕ) : ℤ).negOnePow : ℤ) : k))
              = (-1 : k) ^ (j : ℕ) from by
          rw [finCongr_apply_coe]; exact Int.cast_negOnePow_natCast k _,
        TensorProduct.smul_tmul', ← map_smul, ma_smul_single_one]
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
    · -- front block match
      refine congrArg _ (congrArg (MonoidAlgebra.single · ((-1 : k) ^ (j : ℕ))) ?_)
      funext i
      simp only [plusMinusFront, termEntries_ofNat]
      refine fin_append_congr_left _ _ _ _ _ (by omega) ?_ ?_
      · rfl
      · intro v hv hv'
        change (c _ : H) = c _
        congr 1
        apply Fin.ext
        simp only [finCongr_apply_coe, Fin.succAbove, Fin.lt_def, apply_ite Fin.val,
          Fin.val_succ, Fin.val_castSucc]
    · -- back block match
      refine congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_)
      funext i
      simp only [plusMinusBack]
      refine congrArg τ ?_
      apply Fin.ext
      simp only [Fin.val_rev, finCongr_apply_coe, Fin.val_cast]
  · -- **term1 eqToHom-transport strip.**  Both sides are `∑ τ ∑ i` over the
    -- alternating face-drop front block; the only differences are the outer
    -- `eqToHom ⊗ₘ eqToHom` codomain transport (degrees `↑(P+1)`/`-↑1` vs the
    -- clean `↑P+1`/`-1`) and `c ∘ finCongr` vs `c'` (defeq by proof-irrelevance
    -- of the two `finCongr` proofs).  Fold each `negOnePow` coefficient into its
    -- `single`, linearize both inner sums and the tensor, then strip each
    -- codomain transport factorwise via the local `strip` bridge (proved by
    -- `subst`), after which the two frames coincide up to `Fin.cast`/`finCongr`
    -- proof-irrelevance (closed by `rfl`).
    have strip : ∀ (a b : ℤ) (hh : a = b) (r : k) (u : Fin (termEntries a) → H),
        (eqToHom (show (X).X a = (X).X b by rw [hh])).hom
            ((termIso k H a).inv.hom (MonoidAlgebra.single u r))
          = (termIso k H b).inv.hom
              (MonoidAlgebra.single (fun i => u (Fin.cast (by rw [hh]) i)) r) := by
      intro a b hh r u; subst hh; simp
    simp only [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, map_sum,
      TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply, hc']
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
    · refine (strip _ _ (show ((P + 1 : ℕ) : ℤ) = (P : ℤ) + 1 by push_cast; ring) _ _).trans ?_
      rfl
    · refine (strip _ _ (show -((1 : ℕ) : ℤ) = -1 by norm_num) _ _).trans ?_
      rfl
  · -- term2 norm seam: kill inner `1 •`, bridge the `k`-smul coefficient to a
    -- `ℤ`-zsmul (`Int.cast_smul_eq_zsmul`), then the two front basis keys agree
    -- definitionally (`(↑P+1).toNat = P+1` and the `Fin.cast`/`finCongr`
    -- relabels are value-preserving, so `congr` closes by `rfl`).
    rw [one_smul, Int.cast_smul_eq_zsmul]
    congr 2

-- blueprint.tex `cup:tate` (mixed degree formula, interior `q ≤ -2`).
-- branch extracted from `diagonalφ_chain_plusMinus` (rule 7).
-- Long proof (172 lines, was 178), PORT_STANDARD rule 7.
-- * Is the length necessary? Branch of `diagonalφ_chain_plusMinus` (extracted for
--   rule 7). Necessary: codomain-iso cancellation keeps the `+`/`•` canonical (avoids an instance
--   diamond, see the step comment), then three explicit families are matched.
-- * A general lemma to extract, or a construction to fix? General lemma: the shared
--   `termIso`-basis-single ext preamble (`termIso_inv_single_hom_ext`). The PERF-marked
--   `congrArg`/`congr_arg₂` steps are deliberate (whnf timeouts with `congr 1`).
-- * Suboptimal or circular? Not circular; strategy as blueprint.
private theorem diagonalφ_chain_plusMinus_interior (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1)
    (hs : 0 ≤ p + q) (hb : ¬q = -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  rw [diagonalφ_plusMinus k H p q hp (by omega) hs,
      diagonalφ_plusMinus k H (p + 1) q (by omega) (by omega) (by omega)]
  -- Interior `q ≤ -2`: all three neighbours are `phiPlusMinus`.
  rw [diagonalφ_plusMinus k H p (q + 1) hp (by omega) (by omega)]
  rw [← Iso.cancel_iso_hom_right _ _ (tensorIso (termIso k H p) (termIso k H q)
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
          (Fin (termEntries p) → H) (Fin (termEntries q) → H))]
  refine termIso_inv_single_hom_ext k H fun c => ?_
  simp only [Rep.hom_comp, Rep.add_hom, Rep.zsmul_hom,
    Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply,
    Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply,
    map_add, map_zsmul]
  have L := lhs_reindexDiag_single (k := k) (H := H) p q hp hq hs c 1
  have F1 := rhsFamily1_reindexDiag_termIso_inv_single (k := k) (H := H) p q hp hq hs hb c 1
  have F2 := rhsFamily2_codomain_single (k := k) (H := H) p q hp hq hs hb c 1
  rw [map_zsmul] at F2
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at L F1 F2
  rw [L]
  -- Machine-checked categorical reduction: the ext setup keeps the codomain
  -- iso `codIso.hom.hom` wrapped around the whole `leg1 + ↑p.negOnePow • leg2`
  -- and distributes it with `map_add`/`map_zsmul`, so the resulting `+`/`•`
  -- is the canonical codomain add (no `AddCommMonoid`/`Zero` instance diamond).
  -- The three bridges (`lhs_reindexDiag_single`,
  -- `rhsFamily1_reindexDiag_termIso_inv_single`, `rhsFamily2_codomain_single`)
  -- then `rw` directly, reducing the interior morphism identity to the pure
  -- permutation-module `Finsupp` triple-sum identity
  --   `L_SUM = F1_SUM + ↑p.negOnePow • F2_SUM`
  -- (the genuine combinatorial content — `mixedTauCancel` + `finCongr`/`Fin.ext`).
  rw [F1, F2]
  -- Pure `Finsupp` triple-sum identity (no categorical content).
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = -(b : ℤ) := ⟨(-q).toNat, by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A : ℕ, p = (A : ℤ) + (b : ℤ) := ⟨(p + -(b : ℤ)).toNat, by omega⟩
  obtain ⟨R, rfl⟩ : ∃ R : ℕ, b = R + 2 := ⟨b - 2, by omega⟩
  have hp2 : termEntries ((A : ℤ) + ((R + 2 : ℕ) : ℤ)) = A + 1 + (R + 1 + 1) := by
    rw [show ((A : ℤ) + ((R + 2 : ℕ) : ℤ)) = ((A + R + 2 : ℕ) : ℤ) from by push_cast; ring,
      termEntries_ofNat]; omega
  have hq2 : termEntries (-((R + 2 : ℕ) : ℤ)) = R + 1 + 1 := by
    rw [show (-((R + 2 : ℕ) : ℤ)) = Int.negSucc (R + 1) from by
        rw [Int.negSucc_eq]; push_cast; ring,
      termEntries_negSucc]
  have hc : termEntries ((A : ℤ) + ((R + 2 : ℕ) : ℤ) + -((R + 2 : ℕ) : ℤ) + 1) = A + 2 := by
    rw [show ((A : ℤ) + ((R + 2 : ℕ) : ℤ) + -((R + 2 : ℕ) : ℤ) + 1) = ((A + 1 : ℕ) : ℤ) from by
      push_cast; ring, termEntries_ofNat]
  set c₀ : Fin (A + 2) → H := fun x => c (finCongr hc.symm x) with hc₀
  set E : (Fin (termEntries ((A : ℤ) + ((R + 2 : ℕ) : ℤ))) → H)
        × (Fin (termEntries (-((R + 2 : ℕ) : ℤ))) → H)
      ≃ (Fin (A + 1 + (R + 1 + 1)) → H) × (Fin (R + 1 + 1) → H) :=
    Equiv.prodCongr (Equiv.arrowCongr (finCongr hp2) (Equiv.refl H))
      (Equiv.arrowCongr (finCongr hq2) (Equiv.refl H)) with hE
  have hcoef : (↑(↑((A : ℤ) + ((R + 2 : ℕ) : ℤ)).negOnePow : ℤ) : k)
      = (-1 : k) ^ (A + (R + 1) + 1) := by
    rw [show ((A : ℤ) + ((R + 2 : ℕ) : ℤ)) = ((A + R + 2 : ℕ) : ℤ) from by push_cast; ring,
      Int.coe_negOnePow_natCast]
    push_cast; rw [show A + (R + 1) + 1 = A + R + 2 from by omega]
  have hNL : ((A : ℤ) + ((R + 2 : ℕ) : ℤ) + -((R + 2 : ℕ) : ℤ)).toNat + 1 + 1 = A + 2 := by omega
  have hQL : (- -((R + 2 : ℕ) : ℤ)).toNat = R + 1 + 1 := by omega
  apply (MonoidAlgebra.mapDomainLinearEquiv k k E).injective
  -- BUMP (B.1): `mixedTauCancel` is a genuine `Finsupp` identity while the goal lives in
  -- `k[S × T]`; cross the (one-field) wrapper with `coeffLinearEquiv` first.
  apply (MonoidAlgebra.coeffLinearEquiv k).injective
  simp only [map_add, map_zsmul, map_sum, MonoidAlgebra.mapDomainLinearEquiv_single,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
  refine Eq.trans ?eqL (Eq.trans
    (mixedTauCancel A (R + 1) c₀ 1 ((-1 : k) ^ (A + (R + 1) + 1)) rfl) ?eqR)
  case eqL =>
    refine Fintype.sum_equiv (finCongr hNL) _ _ (fun i => ?_)
    refine Fintype.sum_equiv
      (Equiv.arrowCongr (finCongr hQL) (Equiv.refl H)) _ _
      (fun τ => ?_)
    rw [hE, finCongr_apply_coe]
    congr 1
    refine Prod.ext ?_ ?_
    · funext z
      simp only [Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
        Function.comp, Prod.map, finCongr_symm, finCongr_apply, id_eq]
      refine fin_append_congr_left _ _ _ _ _ (by omega) (by
        simp only [Fin.val_cast]) ?_
      intro v h h'
      change c _ = c _
      congr 1
      apply Fin.ext
      simp only [finCongr_apply_coe, Fin.val_cast, Fin.succAbove, Fin.lt_def,
        apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]
    · funext z
      simp only [Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
        Function.comp, Prod.map, finCongr_symm, finCongr_apply]
      refine congr_arg τ ?_
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_cast]
      omega
  case eqR =>
    -- `mtRHS = goalRHS`, i.e. `term1 + ε • term2 = F1 + ↑p.negOnePow • F2`.
    -- The combinatorial cancellation is already discharged by `mixedTauCancel`
    -- above; the two summands here differ only by the pure index-shape
    -- (`finCongr`/`.toNat`/`plusMinusFront`/`faceDrop`) reindexings, plus the
    -- `ℤ`-`zsmul` ↔ `k`-scalar bridge on the family-2 coefficient.
    -- PERF (hygiene-heartbeats-6-1): split the top `a + b = c + d` with an
    -- explicit `congr_arg₂ (· + ·)` rather than `congr 1`; the latter's
    -- congruence-lemma synthesis `whnf`'d the two huge tensor-sum summands
    -- and timed out at ≤400000.
    refine congr_arg₂ (· + ·) ?_ ?_
    · -- `term1 = F1` (front `Fin.append c₀ ∘ succAbove` vs `faceDrop`/`plusMinusFront`)
      have hIL : A + 1 + (R + 1 + 1) + 1 = (↑A + ↑(R + 2) : ℤ).toNat + 1 + 1 := by omega
      refine Fintype.sum_equiv
        (Equiv.arrowCongr (finCongr hQL) (Equiv.refl H)) _ _
        (fun τ => ?_)
      refine Fintype.sum_equiv (finCongr hIL) _ _ (fun i' => ?_)
      rw [hE, finCongr_apply_coe]
      congr 1
      refine Prod.ext ?_ ?_
      · funext z
        simp only [Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
          Function.comp, Prod.map, finCongr_symm, finCongr_apply, id_eq,
          faceDrop, plusMinusFront]
        refine fin_append_congr_left _ _ _ _ _ (by simp only [termEntries_ofNat]; omega) (by
          simp only [Fin.val_cast, Fin.succAbove, Fin.lt_def,
            apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]) ?_
        intro v h h'
        change c _ = c _
        congr 1
      · funext z
        simp only [Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
          Function.comp, Prod.map, finCongr_symm, finCongr_apply]
        refine congr_arg τ ?_
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_cast]
    · rw [← Int.cast_smul_eq_zsmul k, hcoef]
      -- PERF (hygiene-heartbeats-6-1): strip the common `(-1)^… •` scalar with an
      -- explicit `congrArg`; `congr 1` here `whnf`'d the scaled tensor-sum bodies
      -- and was the original ≤800000 `whnf` timeout site.
      refine congrArg (fun y => ((-1 : k) ^ (A + (R + 1) + 1)) • y) ?_
      have htoτ : R + 1 = (-(-((R + 2 : ℕ) : ℤ) + 1)).toNat := by omega
      have htoP : R + 1 + 1 = (-(-((R + 2 : ℕ) : ℤ) + 1)).toNat + 1 := by omega
      refine Fintype.sum_equiv
        (Equiv.arrowCongr (finCongr htoτ) (Equiv.refl H)) _ _ (fun τ' => ?_)
      refine Fintype.sum_equiv (finCongr htoP) _ _ (fun P' => ?_)
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [hE]
      -- PERF (hygiene-heartbeats-6-1): split `Finsupp.single key coeff` with an
      -- explicit `congr_arg₂ Finsupp.single` rather than `congr 1` (whose
      -- `whnf` on the appended/insertNth basis key dominated the budget).
      -- (BUMP B.1: the goal is on the `Finsupp` side of the `coeffLinearEquiv` bridge.)
      refine congr_arg₂ Finsupp.single ?_ ?_
      · refine Prod.ext ?_ ?_
        · -- front block: `Fin.append c₀ τ'` vs `plusMinusFront`
          funext z
          simp only [Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
            Function.comp, Prod.map, finCongr_symm, finCongr_apply, id_eq,
            plusMinusFront]
          refine fin_append_congr _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
          · simp only [termEntries_ofNat]; omega
          · omega
          · rfl
          · intro v h h'
            simp only [hc₀]
            change c _ = c _
            congr 1
          · intro v h h'
            change τ' _ = τ' _
            congr 1
        · -- back block: `P'.insertNth σ (τ' ∘ rev)` vs the reversed `plusMinusBack`
          simp only [Equiv.prodCongr_apply, Prod.map,
            finCongr_apply]
          funext z
          refine fin_insertNth_congr _ _ _ _ _ _ _ (by omega)
            (by simp only [Fin.val_cast])
            (by simp only [finCongr_symm, finCongr_apply_coe]) ?_
          intro v h h'
          change τ' _ = τ' _
          congr 1
      · simp only [finCongr_apply_coe, one_mul]

/-- **The chain identity, restricted to `p ≥ 0, q ≤ -1, p + q ≥ 0`** (the
`phiPlusMinus` branch of `diagonalφ`).

blueprint.tex `cup:tate` (proof, mixed degree formula). -/
theorem diagonalφ_chain_plusMinus (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1)
    (hs : 0 ≤ p + q) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  -- The `(p,q)` and `(p+1,q)` occurrences are `phiPlusMinus`; the `(p,q+1)`
  -- neighbour is `phiPlusMinus` when `q ≤ -2` and crosses to the positive
  -- `phiNonneg` branch at the boundary `q = -1` (`q+1 = 0`).
  by_cases hb : q = -1
  · exact diagonalφ_chain_plusMinus_boundary k H p q hp hq hs hb
  · exact diagonalφ_chain_plusMinus_interior k H p q hp hq hs hb

omit [Group H] [Finite H] [DecidableEq H] in
/-- **`posNeg` case B, front-block interior face-drop `Fin.ext` identity.**

Companion front-factor identity for the case-B telescoping: dropping the
interior vertex at position `j.succ ≥ 1` of the appended front block
`plusMinusFront 0 (R+1+1) σ τ` (`= (σ₀, τ₀,…,τ_{R+1})`, `finCongr`'d into the
core-statement frame used at `diagonalφ_posNeg_term1_front_key1`) removes exactly
`τ_j` and preserves the leading `σ₀` (since `j.succ` never equals `0`), yielding
`plusMinusFront 0 (R+1) σ (Fin.removeNth j τ)` in the one-shorter frame.

The front block `plusMinusFront 0 q σ τ` is `Fin.append σ τ` composed with an
arity `finCongr`; since `σ : Fin (termEntries 0) → H` is a length-`1` tuple
(`termEntries 0 = 1`), `Fin.append_left_eq_cons` rewrites it as
`Fin.cons (σ 0) τ` (all intervening casts are `Fin.val`-preserving, hence
definitionally the identity on the underlying index).  The identity then reduces
to `Fin.cases` on `a`:

* `a = 0`: `j.succ.succAbove 0 = 0` (`Fin.succ_succAbove_zero`), so both sides are
  the leading `σ 0`; and
* `a = b.succ`: `j.succ.succAbove b.succ = (j.succAbove b).succ`
  (`Fin.succ_succAbove_succ`), so `Fin.cons_succ` reads off
  `τ (j.succAbove b) = (Fin.removeNth j τ) b` (`Fin.removeNth_apply`).

Matches the exact cast frames the case-B assembly consumes.

blueprint.tex `cup:tate` (proof, case B, front face-drop identity). -/
lemma diagonalφ_posNeg_term1_front_faceDrop_succ (R : ℕ)
    (σ : Fin (termEntries (0 : ℤ)) → H) (τ : Fin (R + 1 + 1) → H)
    (j : Fin (R + 1 + 1)) :
    faceDrop (H := H) j.succ
        (fun a => plusMinusFront 0 (R + 1 + 1) σ τ
          (finCongr
            (show (R + 1) + 1 + 1
                = termEntries (((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)) by
              rw [show ((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)
                  = ((R + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                termEntries_ofNat]) a))
      = (fun a => plusMinusFront 0 (R + 1) σ (Fin.removeNth j τ)
          (finCongr
            (show (R + 1) + 1
                = termEntries (((0 : ℕ) : ℤ) + ((R + 1 : ℕ) : ℤ)) by
              rw [show ((0 : ℕ) : ℤ) + ((R + 1 : ℕ) : ℤ)
                  = ((R + 1 : ℕ) : ℤ) by push_cast; ring,
                termEntries_ofNat]) a)) := by
  classical
  have ht0 : termEntries (0 : ℤ) = 1 := rfl
  -- The unique index of the length-`1` head block `σ`.
  set z : Fin (termEntries (0 : ℤ)) := finCongr ht0.symm 0 with hz
  have hzval : (z : ℕ) = 0 := by rw [hz]; simp
  -- The front block `Fin.append σ τq` (with the length-`1` head `σ`) reads off
  -- as the cons `(σ z) :: τq`, evaluated at any `Fin.val`-matching index.
  have key : ∀ (q : ℕ) (τq : Fin q → H) (idx : Fin (termEntries (0 : ℤ) + q))
      (b : Fin (q + 1)), (idx : ℕ) = (b : ℕ) →
      Fin.append σ τq idx = (Fin.cons (σ z) τq : Fin (q + 1) → H) b := by
    intro q τq idx b hval
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨c, rfl⟩
    · rw [show idx = Fin.castAdd q z from
            Fin.ext (by simp only [Fin.val_castAdd, Fin.val_zero, hzval] at hval ⊢; omega),
          Fin.append_left, Fin.cons_zero]
    · rw [show idx = Fin.natAdd (termEntries (0 : ℤ)) c from
            Fin.ext (by
              simp only [Fin.val_natAdd, Fin.val_succ, ht0] at hval ⊢; omega),
          Fin.append_right, Fin.cons_succ]
  funext a
  simp only [faceDrop, plusMinusFront]
  rw [key (R + 1 + 1) τ _ (j.succ.succAbove a) (by rfl),
      key (R + 1) (Fin.removeNth j τ) _ a (by rfl)]
  -- `Fin.cons (σ 0) τ (j.succ.succAbove a) = Fin.cons (σ 0) (removeNth j τ) a`.
  refine Fin.cases ?_ ?_ a
  · -- `a = 0`: `j.succ` never hits the leading vertex, so `σ₀` survives.
    simp only [Fin.succ_succAbove_zero, Fin.cons_zero]
  · -- `a = b.succ`: drop of `j.succ` on the tail is drop of `j` on `τ`.
    intro b
    simp only [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.removeNth_apply]

omit [Group H] [Finite H] [DecidableEq H] in
/-- `diagonalφ_posNeg_term1_front_faceDrop_succ` restated at the spelling the case-B
assembly (`diagonalφ_posNeg_case_B_interior_cancel`) carries: the face-drop arity and the
right-hand binder are `termEntries ↑(R+1)` rather than the reduced `R + 1 + 1`, so a plain
`rw` fires there.  The two spellings agree at implicit transparency (`termEntries` is
`@[implicit_reducible]`), so the proof is the original lemma. -/
lemma diagonalφ_posNeg_term1_front_faceDrop_succ' (R : ℕ)
    (σ : Fin (termEntries (0 : ℤ)) → H) (τ : Fin (R + 1 + 1) → H)
    (j : Fin (R + 1 + 1)) :
    faceDrop (H := H) (m := termEntries ((R + 1 : ℕ) : ℤ)) j.succ
        (fun a => plusMinusFront 0 (R + 1 + 1) σ τ
          (finCongr
            (show (R + 1) + 1 + 1
                = termEntries (((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)) by
              rw [show ((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)
                  = ((R + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                termEntries_ofNat]) a))
      = (fun a : Fin (termEntries ((R + 1 : ℕ) : ℤ)) =>
          plusMinusFront 0 (R + 1) σ (Fin.removeNth j τ)
            (finCongr
              (show (R + 1) + 1
                  = termEntries (((0 : ℕ) : ℤ) + ((R + 1 : ℕ) : ℤ)) by
                rw [show ((0 : ℕ) : ℤ) + ((R + 1 : ℕ) : ℤ)
                    = ((R + 1 : ℕ) : ℤ) by push_cast; ring,
                  termEntries_ofNat]) a)) :=
  diagonalφ_posNeg_term1_front_faceDrop_succ (H := H) R σ τ j

/-- **`posNeg` case B, RHS term 1 FRONT-factor leading-vertex telescoping (`key1`).**

Standalone port of the `key`/`hz`/`hs`/`hsign` leading-vertex `Fin.sum_univ_succ`
split of `diagonalφ_chain_minusPlus_AW_match`, moved to the FRONT tensor factor.
At `p = R+1`, `q = -(R+2)`, term 1's front factor is the `termIso ↑(R+1)`-image of
the Alexander–Whitney face-drop `∑` of the front block
`plusMinusFront 0 (R+1+1) σ τ` (`= (σ₀,τ₁,…,τ_{R+2})`, a tuple of `Fin (R+3)`,
`finCongr`'d into the core-statement frame).  Splitting that `∑` at its leading
vertex `i = 0` isolates:

* the `i = 0` term — the seam back block `faceDrop 0` (drop of the leading `σ₀`),
  which downstream collapses the LHS `∑_d`; and
* the `i = j+1` terms — the interior/last vertices `faceDrop j.succ`, carrying the
  opposite sign `(-1)^{j+1} = -(-1)^j` (`Int.negOnePow_succ`) for the
  shared-middle-vertex cancellation.

The blocks are kept as `faceDrop 0`/`faceDrop j.succ` of the (finCongr'd) front
tuple so the identity is the pure `map_sum`/`Fin.sum_univ_succ`/`map_smul`
telescoping, ready to be consumed by the case-B core proof.

blueprint.tex `cup:tate` (proof, case B, front face-drop telescoping). -/
lemma diagonalφ_posNeg_term1_front_key1 (R : ℕ)
    (σ : Fin (termEntries (0 : ℤ)) → H) (τ : Fin (R + 1 + 1) → H) :
    (termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
        (∑ i : Fin (R + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
          MonoidAlgebra.single
            (faceDrop (H := H) i
              (fun j => plusMinusFront 0 (R + 1 + 1) σ τ
                (finCongr
                  (show (R + 1) + 1 + 1
                      = termEntries (((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)) by
                    rw [show ((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)
                        = ((R + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                      termEntries_ofNat]) j)))
            (1 : k))
      = (termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
          (MonoidAlgebra.single
            (faceDrop (H := H) (0 : Fin (R + 1 + 1 + 1))
              (fun j => plusMinusFront 0 (R + 1 + 1) σ τ
                (finCongr
                  (show (R + 1) + 1 + 1
                      = termEntries (((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)) by
                    rw [show ((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)
                        = ((R + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                      termEntries_ofNat]) j)))
            (1 : k))
        + ∑ j : Fin (R + 1 + 1), (-(Int.negOnePow (j : ℤ) : k)) •
            (termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
              (MonoidAlgebra.single
                (faceDrop (H := H) j.succ
                  (fun j => plusMinusFront 0 (R + 1 + 1) σ τ
                    (finCongr
                      (show (R + 1) + 1 + 1
                          = termEntries (((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)) by
                        rw [show ((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)
                            = ((R + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                          termEntries_ofNat]) j)))
                (1 : k)) := by
  -- Sign shift `(-1)^{j+1} = -(-1)^j`.
  have hsign : ∀ j : Fin (R + 1 + 1),
      (Int.negOnePow ((j.succ : Fin (R + 1 + 1 + 1)) : ℤ) : k)
        = -(Int.negOnePow ((j : Fin (R + 1 + 1)) : ℤ) : k) := by
    intro j
    have h1 : ((j.succ : Fin (R + 1 + 1 + 1)) : ℤ)
        = ((j : Fin (R + 1 + 1)) : ℤ) + 1 := by simp
    rw [h1, Int.negOnePow_succ]; simp
  -- Push the linear map through the face-drop `∑`, then split at the leading vertex.
  rw [map_sum, Fin.sum_univ_succ]
  congr 1
  · -- `i = 0` leading vertex: the coefficient is `(-1)^0 = 1`.
    simp only [Fin.val_zero, Nat.cast_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul]
    rfl
  · -- `i = j+1` interior/last vertices: pull the scalar out, flip the sign.
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hsign j]
    rw [map_smul]
    rfl

/-- **`posNeg` case B, RHS term 2 back-factor co-face insertion split (`key2`).**

Isolates the BACK tensor factor's co-face insertion sum appearing in RHS term 2
of `diagonalφ_chain_posNeg_AW_match_core` (at `p = R+1`, `q = -(R+2)`) and
performs its leading-vertex (`pos = 0`) split via `Fin.sum_univ_succ`.  This is
the genuinely NEW combinatorial step of case B (the two siblings use back
face-DROP, not co-face INSERT): the `pos = 0` **boundary** insertion block is
split off (its `(-1)^0 = 1` sign is the one that reconstructs the coupled sum
`S`), and the remaining `pos = j+1` **interior** insertion blocks are reindexed
via `Fin.succ`, carrying the OPPOSITE sign `-(-1)^j` (from
`(-1)^(j+1) = -(-1)^j`) that pairs against the front interior face-drops of the
sibling front telescoping helper cup-12-1-2-4-2-1-3-1-2-1.

The dependent-Pi motive `fun _ => H` is kept explicit throughout on every
`Fin.insertNth` (per the -1-1 unification pitfall note), so the extra `finCongr`
argument does not force the family metavariable off constant `H`.

blueprint.tex `cup:tate` (proof, case B, back co-face insertion collapse). -/
lemma termIso_back_coface_insert_split (R : ℕ) (τ : Fin (R + 1) → H) :
    (termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
        (∑ pos : Fin (R + 1 + 1), ∑ ν : H,
          MonoidAlgebra.single
            (fun j => Fin.insertNth (α := fun _ => H) pos ν
                (plusMinusBack (R + 1) (Nat.le_add_left 1 R) τ)
                (finCongr
                  (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
                    rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                        rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j))
            ((1 : k) * (-1 : k) ^ (pos : ℕ)))
      = (termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
          (∑ ν : H,
            MonoidAlgebra.single
              (fun j => Fin.insertNth (α := fun _ => H) (0 : Fin (R + 1 + 1)) ν
                  (plusMinusBack (R + 1) (Nat.le_add_left 1 R) τ)
                  (finCongr
                    (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
                      rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                          rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j))
              (1 : k))
        + (termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
          (∑ pos : Fin (R + 1), ∑ ν : H,
            MonoidAlgebra.single
              (fun j => Fin.insertNth (α := fun _ => H) pos.succ ν
                  (plusMinusBack (R + 1) (Nat.le_add_left 1 R) τ)
                  (finCongr
                    (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
                      rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                          rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j))
              (-((-1 : k) ^ (pos : ℕ)))) := by
  rw [← map_add]
  refine congrArg _ ?_
  rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Fin.val_zero, pow_zero, mul_one]
  · refine Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    rw [Fin.val_succ, pow_succ, mul_comm]
    ring

/-- **`posNeg` case B, interior sign reconciliation (`S1` vs `sign·T2`).**

Standalone scalar identity in `k` consumed by the case-B interior cancellation
assembly (cup-12-1-2-4-2-1-3-1-2-3-2-4).  In `S1` the paired summand at index
`j : Fin (R+2)` carries coefficient `-(Int.negOnePow (j:ℤ):k) = -(-1)^j`.  In
`(Int.negOnePow ((R+1:ℕ):ℤ)) • T2`, after the back co-face split, the block at
the mirrored position `pos = j.rev : Fin (R+2)` carries coefficient
`(-1)^{R+1}·(-1)^{pos}`.  Using `Fin.val_rev` (`(j.rev:ℕ) = (R+1) - (j:ℕ)`):
`(-1)^{R+1}·(-1)^{R+1-j} = (-1)^{2(R+1)-j} = (-1)^j`, so the two paired
coefficients are exact negatives and their summands cancel.

Note: the coefficient carried by `T2` at `pos` is `(-1)^{pos}` (no extra sign;
see the `((1:k)*(-1:k)^(pos:ℕ))` weight in `termIso_back_coface_insert_split`),
so the reconciled identity is `-(-1)^j + (-1)^{R+1}·(-1)^{j.rev} = 0` — this is
the faithful form (the tentative wording in the task description carried an
extra spurious negation that would make the sum `-2·(-1)^j ≠ 0`).

blueprint.tex `cup:tate` (proof, case B, sign reconciliation). -/
lemma diagonalφ_posNeg_case_B_sign_reconcile (R : ℕ) (j : Fin (R + 1 + 1)) :
    -(Int.negOnePow (j : ℤ) : k)
      + (Int.negOnePow ((R + 1 : ℕ) : ℤ) : k)
          * ((-1 : k) ^ ((j.rev : Fin (R + 1 + 1)) : ℕ)) = 0 := by
  have hj : (j : ℕ) ≤ R + 1 := by have := j.isLt; omega
  have hrev : ((j.rev : Fin (R + 1 + 1)) : ℕ) = R + 1 - (j : ℕ) := by
    rw [Fin.val_rev]; omega
  rw [show ((j : Fin (R + 1 + 1)) : ℤ) = ((j : ℕ) : ℤ) by simp,
    Int.cast_negOnePow_natCast, Int.cast_negOnePow_natCast, hrev, ← pow_add,
    show (R + 1) + (R + 1 - (j : ℕ)) = (j : ℕ) + 2 * (R + 1 - (j : ℕ)) by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  ring

/-- **`posNeg` case B, coupled-LHS norm-seam reindex.**

The coupled `∑_{d:Fin 1→H} ∑_{t:Fin (R+1)→H}` left-hand side of
`diagonalφ_chain_posNeg_AW_match_core` equals term 1's leading (`i = 0`)
face-drop block of that statement.

Writing `w := Fin.cons (d 0) t : Fin (R+2)→H`, the pair `(d,t)` ranges over ALL
`w : Fin (R+2)→H` (bijection via `Fin.consEquiv` composed with
`Equiv.funUnique (Fin 1) H`), the front tuple `Fin.cons (d 0) t` is `w` itself,
and the back tuple `Fin.append (fun i => t i.rev) d` equals `w.rev`.  On the
right, `faceDrop 0` of `plusMinusFront 0 (R+1+1) σ τ = (σ₀,τ₀,…,τ_{R+1})` drops
`σ₀`, leaving `τ`, and `plusMinusBack (R+1+1) τ = (τ_{R+1},…,τ₀) = τ.rev`.  Hence
both sides are the norm seam `∑_{w} F(w) ⊗ Bk(w.rev)`.

Generalises the `LHS = S` reindex step of `diagonalφ_chain_negPos_corner_AW_match`
(the `R = 0` corner) to general `R`.

blueprint.tex `cup:tate` (proof, case B, norm-seam reindex). -/
-- Long proof (63 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: the norm-seam sum is reindexed through `(Fin 1 → H) ≃ H`
--   with explicit `Fin.cast` tuples.
-- * A general lemma to extract, or a construction to fix? No reusable middle; single chain.
-- * Suboptimal or circular? Not circular.
lemma diagonalφ_posNeg_norm_seam_reindex (R : ℕ)
    (σ : Fin (termEntries (0 : ℤ)) → H) :
    (∑ d : Fin 1 → H, ∑ t : Fin (R + 1) → H,
        (((termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
            (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
          ⊗ₜ[k] ((termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
            (MonoidAlgebra.single
              (fun j => Fin.append (fun i => t i.rev) d
                (finCongr
                  (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
                    rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                        rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j))
              (1 : k)))))
      = (∑ τ : Fin (R + 1 + 1) → H,
            (((termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
                (MonoidAlgebra.single
                  (faceDrop (H := H) (0 : Fin (R + 1 + 1 + 1))
                    (fun j => plusMinusFront 0 (R + 1 + 1) σ τ
                      (finCongr
                        (show (R + 1) + 1 + 1
                            = termEntries (((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)) by
                          rw [show ((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)
                              = ((R + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                            termEntries_ofNat]) j)))
                  (1 : k)))
              ⊗ₜ[k] ((termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => plusMinusBack (R + 1 + 1) (Nat.le_add_left 1 (R + 1)) τ
                    (finCongr
                      (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))
                          = termEntries (-((R + 1 + 1 : ℕ) : ℤ)) by
                        rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                            rw [Int.negSucc_eq]; push_cast; ring,
                          show (-((R + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                            rw [Int.negSucc_eq]; push_cast; ring]) j))
                  (1 : k))))) := by
  classical
  have key : ∀ {M : Type u} [AddCommMonoid M]
      (F' : (Fin 1 → H) → (Fin (R + 1) → H) → M),
      (∑ d, ∑ t, F' d t) = ∑ p : (Fin 1 → H) × (Fin (R + 1) → H), F' p.1 p.2 :=
    fun F' => (Fintype.sum_prod_type
      (fun p : (Fin 1 → H) × (Fin (R + 1) → H) => F' p.1 p.2)).symm
  rw [key]
  refine Fintype.sum_equiv
    ((Equiv.prodCongr (Equiv.funUnique (Fin 1) H) (Equiv.refl (Fin (R + 1) → H))).trans
      (Fin.consEquiv (fun _ : Fin (R + 1 + 1) => H))) _ _ ?_
  rintro ⟨d, t⟩
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.funUnique_apply,
    Equiv.refl_apply, Fin.default_eq_zero]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
  · -- FRONT: `Fin.cons (d 0) t = faceDrop 0 (plusMinusFront 0 (R+2) σ (cons (d 0) t))`.
    refine congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_)
    symm
    funext j
    simp only [faceDrop, plusMinusFront]
    refine (congrArg (Fin.append σ (Fin.cons (d 0) t)) ?_).trans (Fin.append_right _ _ j)
    apply Fin.ext
    rw [finCongr_apply_coe, finCongr_apply_coe, Fin.val_natAdd]
    change (j : ℕ) + 1 = 1 + (j : ℕ)
    omega
  · -- BACK: `append (t.rev) d = plusMinusBack (R+2) (cons (d 0) t) = (cons (d 0) t).rev`.
    refine congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_)
    funext j
    simp only [plusMinusBack, Fin.consEquiv_apply]
    -- Both revved indices agree (coordinate-preserving `finCongr`s).
    have hidx : Fin.rev
          (finCongr (termEntries_neg_arity (R + 1 + 1) (Nat.le_add_left 1 (R + 1)))
            (finCongr
              (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))
                  = termEntries (-((R + 1 + 1 : ℕ) : ℤ)) by
                rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                    rw [Int.negSucc_eq]; push_cast; ring,
                  show (-((R + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                    rw [Int.negSucc_eq]; push_cast; ring]) j))
        = Fin.rev
          (finCongr
            (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
              rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                  rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j) := by
      apply congrArg Fin.rev; apply Fin.ext; simp only [finCongr_apply_coe]
    rw [hidx]
    generalize hi : (finCongr
            (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
              rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                  rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j)
        = i
    clear hi
    induction i using Fin.addCases with
    | left l =>
        rw [Fin.append_left,
          show Fin.rev (Fin.castAdd 1 l) = (Fin.rev l).succ from Fin.ext (by
            simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_succ]; omega),
          Fin.cons_succ]
    | right r =>
        rw [Fin.append_right,
          show Fin.rev (Fin.natAdd (R + 1) r) = (0 : Fin (R + 1 + 1)) from Fin.ext (by
            simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_zero,
              Subsingleton.elim r 0]; omega),
          Fin.cons_zero, Subsingleton.elim r 0]

omit [Group H] [Finite H] [DecidableEq H] in
/-- **Case B back-block reindexing `Fin.ext` identity.**

Reversing the full tuple `τ : Fin (R+2) → H` turns the removed position `j`
into an *inserted* position `j.rev` carrying the removed value `ν := τ j`,
with the remainder given by the reversal of `τ' := Fin.removeNth j τ`.
Concretely `plusMinusBack (R+2) τ` (the full reverse of `τ`) is obtained from
`plusMinusBack (R+1) τ'` by `Fin.insertNth` at `j.rev`.

This is the genuinely NEW combinatorial content of the case-B shared middle
vertex cancellation, factored out with pure `Fin` bookkeeping.  It rests on the
Mathlib identities `Fin.insertNth_comp_rev` (reversal commutes with insertion,
moving the pivot to `j.rev`) and `Fin.insertNth_self_removeNth`
(`insertNth j (τ j) (removeNth j τ) = τ`).  The `finCongr` casts match the
`termEntries`-frame used by the assembly at `DiagonalChain.lean:2194`/`2216`.

blueprint.tex `cup:tate` (proof, case B, back-block reindex identity). -/
lemma plusMinusBack_reindex_removeNth_insertNth_rev (R : ℕ)
    (τ : Fin (R + 1 + 1) → H) (j : Fin (R + 1 + 1)) :
    plusMinusBack (R + 1 + 1) (Nat.le_add_left 1 (R + 1)) τ
      = fun i =>
          Fin.insertNth (α := fun _ => H) j.rev (τ j)
            (fun k =>
              plusMinusBack (R + 1) (Nat.le_add_left 1 R) (Fin.removeNth j τ)
                (finCongr (termEntries_neg_arity (R + 1) (Nat.le_add_left 1 R)).symm k))
            (finCongr (termEntries_neg_arity (R + 1 + 1) (Nat.le_add_left 1 (R + 1))) i) := by
  funext i
  -- Reduce the inserted tail to the plain reversal `fun k => Fin.removeNth j τ k.rev`.
  have htail :
      (fun k : Fin (R + 1) =>
          plusMinusBack (R + 1) (Nat.le_add_left 1 R) (Fin.removeNth j τ)
            (finCongr (termEntries_neg_arity (R + 1) (Nat.le_add_left 1 R)).symm k))
        = fun k : Fin (R + 1) => Fin.removeNth j τ k.rev := by
    funext k
    simp only [plusMinusBack, finCongr_apply, Fin.cast_eq_self]
  simp only [plusMinusBack]
  -- Pointwise: `τ (rev m) = insertNth j.rev (τ j) (fun k => (removeNth j τ) k.rev) m`.
  set m : Fin (R + 1 + 1) :=
    finCongr (termEntries_neg_arity (R + 1 + 1) (Nat.le_add_left 1 (R + 1))) i with hm
  -- `insertNth j.rev (τ j) ((removeNth j τ) ∘ rev) = (insertNth j (τ j) (removeNth j τ)) ∘ rev`.
  have hcomp := Fin.insertNth_comp_rev (α := H) j (τ j) (Fin.removeNth j τ)
  have hself := Fin.insertNth_self_removeNth (α := fun _ => H) j τ
  have key : Fin.insertNth (α := fun _ => H) j.rev (τ j) (Fin.removeNth j τ ∘ Fin.rev)
      = τ ∘ Fin.rev := by rw [← hcomp, hself]
  exact (congrFun key m).symm

/-- **`posNeg` case B, interior shared-middle-vertex cancellation (`S1 + sign·T2 = 0`).**

Standalone assembly of the two interior families that remain after the norm-seam
collapse in `diagonalφ_chain_posNeg_AW_match_core`:

* `S1` — term 1's `i = j+1` interior front face-drops (sign `-(-1)^j`), tensored
  with term 1's fixed back factor `Bk(plusMinusBack (R+2) τ)`;
* `sign·T2` — term 2's back co-face insertion family scaled by `(-1)^{R+1}`.

The cancellation is witnessed summand-by-summand under the reindexing bijection
`(τ : Fin (R+2)→H, j : Fin (R+2)) ≃ (τ' : Fin (R+1)→H, pos : Fin (R+2), ν : H)`,
`(τ,j) ↦ (Fin.removeNth j τ, j.rev, τ j)`.  Under it the three peeled helpers fire:
`plusMinusBack_reindex_removeNth_insertNth_rev` (back block),
`diagonalφ_posNeg_term1_front_faceDrop_succ` (front block) and
`diagonalφ_posNeg_case_B_sign_reconcile` (signs), making each paired summand an
exact negative.

blueprint.tex `cup:tate` (proof, case B, interior shared-middle-vertex cancellation). -/
-- Long proof (44 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: one shared-middle-vertex cancellation, written out on
--   tuples.
-- * A general lemma to extract, or a construction to fix? No lemma to extract; single chain.
-- * Suboptimal or circular? Not circular.
lemma diagonalφ_posNeg_case_B_interior_cancel (R : ℕ)
    (σ : Fin (termEntries (0 : ℤ)) → H) :
    (∑ τ : Fin (R + 1 + 1) → H,
        ((∑ j : Fin (R + 1 + 1), (-(Int.negOnePow (j : ℤ) : k)) •
            (termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
              (MonoidAlgebra.single
                (faceDrop (H := H) j.succ
                  (fun j => plusMinusFront 0 (R + 1 + 1) σ τ
                    (finCongr
                      (show (R + 1) + 1 + 1
                          = termEntries (((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)) by
                        rw [show ((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)
                            = ((R + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                          termEntries_ofNat]) j)))
                (1 : k)))
          ⊗ₜ[k] ((termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
            (MonoidAlgebra.single
              (fun j => plusMinusBack (R + 1 + 1) (Nat.le_add_left 1 (R + 1)) τ
                (finCongr
                  (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))
                      = termEntries (-((R + 1 + 1 : ℕ) : ℤ)) by
                    rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                        rw [Int.negSucc_eq]; push_cast; ring,
                      show (-((R + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                        rw [Int.negSucc_eq]; push_cast; ring]) j))
              (1 : k)))))
      + (Int.negOnePow ((R + 1 : ℕ) : ℤ) : ℤ) •
        (∑ τ : Fin (R + 1) → H,
          ((termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
              (MonoidAlgebra.single
                (fun j => plusMinusFront 0 (R + 1) σ τ
                  (finCongr
                    (show termEntries ((R + 1 : ℕ) : ℤ)
                        = termEntries (((0 : ℕ) : ℤ) + ((R + 1 : ℕ) : ℤ)) by
                      rw [show ((0 : ℕ) : ℤ) + ((R + 1 : ℕ) : ℤ) = ((R + 1 : ℕ) : ℤ) by
                          push_cast; ring]) j))
                (1 : k)))
            ⊗ₜ[k] ((termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
              (∑ pos : Fin (R + 1 + 1), ∑ ν : H,
                MonoidAlgebra.single
                  (fun j => Fin.insertNth (α := fun _ => H) pos ν
                      (plusMinusBack (R + 1) (Nat.le_add_left 1 R) τ)
                      (finCongr
                        (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
                          rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                              rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j))
                  ((1 : k) * (-1 : k) ^ (pos : ℕ)))))
      = 0 := by
  classical
  -- Reindexing bijection `(τ, j) ↦ ((removeNth j τ, j.rev), τ j)`.
  set e : (Fin (R + 1 + 1) → H) × Fin (R + 1 + 1)
      ≃ ((Fin (R + 1) → H) × Fin (R + 1 + 1)) × H :=
    { toFun := fun p => ((Fin.removeNth p.2 p.1, p.2.rev), p.1 p.2)
      invFun := fun q => (Fin.insertNth q.1.2.rev q.2 q.1.1, q.1.2.rev)
      left_inv := by
        rintro ⟨τ, j⟩
        simp only [Fin.rev_rev, Fin.insertNth_self_removeNth]
      right_inv := by
        rintro ⟨⟨τ', pos⟩, ν⟩
        simp only [Fin.rev_rev, Fin.removeNth_insertNth, Fin.insertNth_apply_same] } with he
  -- Push all sums/scalars/maps through the tensor products.
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
    map_sum, Finset.smul_sum]
  -- Fold the double/triple sums into sums over product types.
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  -- Reindex the term-2 family (over `((τ',pos),ν)`) back onto `(τ,j)` via `e`.
  -- BUMP (A.1): `Finset.smul_sum` in the `simp only` above now also distributes the outer
  -- `ℤ`-scalar into the term-2 sum, so the `ℤ → k` scalar bridge moves summand-wise below.
  rw [← Equiv.sum_comp e, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  obtain ⟨τ, j⟩ := p
  simp only [he, Equiv.coe_fn_mk]
  rw [← Int.cast_smul_eq_zsmul (R := k),
    ← TensorProduct.smul_tmul' (Int.negOnePow ((R + 1 : ℕ) : ℤ) : k)]
  -- Normalize both paired summands to `scalar • (front ⊗ back)`.
  rw [← TensorProduct.smul_tmul', one_mul,
    ← ma_smul_single_one _ ((-1 : k) ^ ((j.rev : Fin (R + 1 + 1)) : ℕ)),
    map_smul, TensorProduct.tmul_smul, smul_smul]
  -- Bridge the front (helper -2) and back (helper -1) blocks so the two tensors coincide.
  -- The primed helper is stated at this goal's `termEntries ↑(R+1)` arity spelling.
  rw [diagonalφ_posNeg_term1_front_faceDrop_succ' (H := H) R σ τ j]
  rw [plusMinusBack_reindex_removeNth_insertNth_rev (H := H) R τ j]
  -- Reconcile the term-2 coefficient with `-(term-1 sign)`; the two tensors are now
  -- definitionally equal (front bridged by helper -2, back by helper -1), so the
  -- summands are exact negatives and cancel.
  rw [show (Int.negOnePow ((R + 1 : ℕ) : ℤ) : k)
          * (-1 : k) ^ ((j.rev : Fin (R + 1 + 1)) : ℕ)
        = (Int.negOnePow ((j : Fin (R + 1 + 1)) : ℤ) : k) from by
      linear_combination diagonalφ_posNeg_case_B_sign_reconcile (k := k) R j,
    neg_smul]
  exact neg_add_cancel _

/-- **Native `termIso`-frame core of `diagonalφ_chain_posNeg_AW_match`.**

Canonical relabeling of the `posNeg` case B Alexander–Whitney match, stated
entirely in the `termIso` frame at the canonical degrees `↑(R+1)` (front) and
`-↑(R+1)-↑1` (back), with every `finCongr`/`Fin.cast` cast pinned.  Both sides
live in the single tensor type
`↥((X).X ↑(R+1)).V ⊗[k] ↥((X).X (-↑(R+1)-↑1)).V` — no `mixedPosIso`/`mixedNegIso`
or `tensorHom (eqToHom …) (eqToHom …)` transport is used.

The three summands are the canonical relabelings of the native RHS legs
`phiPlusMinus_comp_dTensorOne_termIso_inv_single 0 (R+1)` (term 1) and
`phiPlusMinus_comp_oneTensorD_termIso_inv_single 0 R` (term 2, scaled by
`Int.negOnePow ↑(R+1)`), with the front frame `↑(0+(R+1))` / `↑0+↑(R+1)`
relabeled to `↑(R+1)` and the back frame `-↑(R+2)` relabeled to `-↑(R+1)-↑1`.

This is the clean-frame reformulation consumed by `diagonalφ_chain_posNeg_AW_match`
after its outer `eqToHom` transports are stripped; its proof is deferred.

blueprint.tex `cup:tate` (proof, mixed degree formula, AW cancellation, case B
core statement). -/
theorem diagonalφ_chain_posNeg_AW_match_core (R : ℕ)
    (σ : Fin (termEntries (0 : ℤ)) → H) :
    (∑ d : Fin 1 → H, ∑ t : Fin (R + 1) → H,
        (((termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
            (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
          ⊗ₜ[k] ((termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
            (MonoidAlgebra.single
              (fun j => Fin.append (fun i => t i.rev) d
                (finCongr
                  (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
                    rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                        rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j))
              (1 : k)))))
      = (∑ τ : Fin (R + 1 + 1) → H,
            ((termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
                (∑ i : Fin (R + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i
                      (fun j => plusMinusFront 0 (R + 1 + 1) σ τ
                        (finCongr
                          (show (R + 1) + 1 + 1
                              = termEntries (((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)) by
                            rw [show ((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)
                                = ((R + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                              termEntries_ofNat]) j)))
                    (1 : k)))
              ⊗ₜ[k] ((termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => plusMinusBack (R + 1 + 1) (Nat.le_add_left 1 (R + 1)) τ
                    (finCongr
                      (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))
                          = termEntries (-((R + 1 + 1 : ℕ) : ℤ)) by
                        rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                            rw [Int.negSucc_eq]; push_cast; ring,
                          show (-((R + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                            rw [Int.negSucc_eq]; push_cast; ring]) j))
                  (1 : k))))
        + (Int.negOnePow ((R + 1 : ℕ) : ℤ) : ℤ) •
          (∑ τ : Fin (R + 1) → H,
            ((termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
                (MonoidAlgebra.single
                  (fun j => plusMinusFront 0 (R + 1) σ τ
                    (finCongr
                      (show termEntries ((R + 1 : ℕ) : ℤ)
                          = termEntries (((0 : ℕ) : ℤ) + ((R + 1 : ℕ) : ℤ)) by
                        rw [show ((0 : ℕ) : ℤ) + ((R + 1 : ℕ) : ℤ) = ((R + 1 : ℕ) : ℤ) by
                            push_cast; ring]) j))
                  (1 : k)))
              ⊗ₜ[k] ((termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
                (∑ pos : Fin (R + 1 + 1), ∑ ν : H,
                  MonoidAlgebra.single
                    (fun j => Fin.insertNth (α := fun _ => H) pos ν
                        (plusMinusBack (R + 1) (Nat.le_add_left 1 R) τ)
                        (finCongr
                          (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
                            rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                                rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j))
                    ((1 : k) * (-1 : k) ^ (pos : ℕ))))) := by
  -- Assembly of the two-sided shared-middle-vertex Alexander–Whitney cancellation.
  -- Step 1 (norm-seam collapse): the coupled `∑_d ∑_t` LHS equals term 1's
  -- leading (`i = 0`) face-drop block via `diagonalφ_posNeg_norm_seam_reindex`.
  rw [diagonalφ_posNeg_norm_seam_reindex k H R σ]
  -- Step 2 (front telescope): split term 1's front face-drop `∑_i` at the leading
  -- vertex via `key1`, so its `i = 0` block is exactly the norm seam just produced
  -- and its `i = j+1` interior blocks (with sign `-(-1)^j`) form `S1`.
  simp only [diagonalφ_posNeg_term1_front_key1 k H R σ]
  -- Step 3 (distribute the seam block out of the coupled tmul).
  simp only [TensorProduct.add_tmul]
  rw [Finset.sum_add_distrib]
  -- Residual after the norm-seam block matches on both sides: the interior
  -- shared-middle-vertex families cancel by the dedicated assembly lemma.
  have hcancel := diagonalφ_posNeg_case_B_interior_cancel k H R σ
  conv_rhs => rw [add_assoc, hcancel, add_zero]

/-- **`posNeg` case B, RHS term 1 (`∂ ⊗ 1`) front-factor `eqToHom` transport.**

Strips the codomain degree transport `eqToHom : X_{↑0+(R+1)} ≅ X_{↑(R+1)}` off the
front tensor factor of the `phiPlusMinus (∂ ⊗ 1)` leg, reindexing the inner
Alexander–Whitney face-drop `∑` into the clean `termIso ↑(R+1)` frame: the outer
relabelling `Fin.cast` (from the transport) is absorbed by precomposing the
`plusMinusFront` domain with `finCongr`, using the `Fin.succAbove`/`Fin.cast`
naturality of `faceDrop`.  This is the one genuinely index-combinatorial step of
the otherwise mechanical case-B frame reduction and is factored out here so it
can be discharged independently.

blueprint.tex `cup:tate` (proof, mixed degree formula, case B, `∂ ⊗ 1` front
transport). -/
private lemma eqToHom_termIso_inv_single_coeff (a b : ℤ) (h : a = b)
    (c : Fin (termEntries a) → H) (r : k) :
    (Rep.Hom.hom (eqToHom (show (X).X a = (X).X b by rw [h])))
        ((termIso k H a).inv.hom (MonoidAlgebra.single c r))
      = (termIso k H b).inv.hom
          (MonoidAlgebra.single (fun i => c (Fin.cast (by rw [h]
            : termEntries b = termEntries a) i)) r) := by
  subst h
  simp
lemma diagonalφ_posNeg_term1_front_transport (R : ℕ)
    (σ : Fin (termEntries (0 : ℤ)) → H) (τ : Fin (R + 1 + 1) → H) :
    (Rep.Hom.hom (eqToHom (show (X).X ((↑(0 + (R + 1)) : ℤ)) = (X).X ((↑(R + 1) : ℤ))
        by norm_num)))
        ((termIso k H ((↑(0 + (R + 1)) : ℤ))).inv.hom
          (∑ i : Fin (0 + (R + 1) + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
            MonoidAlgebra.single (faceDrop (H := H) i (plusMinusFront 0 (R + 1 + 1) σ τ)) (1 : k)))
      = (termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
          (∑ i : Fin (R + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
            MonoidAlgebra.single
              (faceDrop (H := H) i
                (fun j => plusMinusFront 0 (R + 1 + 1) σ τ
                  (finCongr
                    (show (R + 1) + 1 + 1
                        = termEntries (((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)) by
                      rw [show ((0 : ℕ) : ℤ) + ((R + 1 + 1 : ℕ) : ℤ)
                          = ((R + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                        termEntries_ofNat]) j)))
              (1 : k)) := by
  have heq : 0 + (R + 1) + 1 + 1 = R + 1 + 1 + 1 := by omega
  -- Push the coefficient inside `single`, then the maps through the sum.
  simp only [ma_smul_single_one, map_sum]
  -- Reindex the LHS face-drop sum (over `Fin (0+(R+1)+1+1)`) to the RHS index
  -- set (over `Fin (R+1+1+1)`) via the value-preserving `finCongr heq`.
  refine Fintype.sum_equiv (finCongr heq) _ _ (fun i => ?_)
  -- Strip the codomain degree transport off this summand via the coeff bridge.
  rw [eqToHom_termIso_inv_single_coeff k H (((0 + (R + 1) : ℕ)) : ℤ) (((R + 1 : ℕ)) : ℤ)
      (by push_cast; ring)]
  -- Both singles now live in the clean `termIso ↑(R+1)` frame.  `finCongr`
  -- preserves `Fin.val`, so the coefficient signs agree; the tuples agree because
  -- `faceDrop`/`Fin.cast`/`Fin.succAbove` depend only on `Fin` values.
  rw [show (Int.negOnePow (i : ℤ) : k)
        = (Int.negOnePow ((finCongr heq i : Fin (R + 1 + 1 + 1)) : ℤ) : k) by
      simp [finCongr_apply]]
  refine congr_arg _ (congr_arg (fun t => MonoidAlgebra.single t
    (Int.negOnePow ((finCongr heq i : Fin (R + 1 + 1 + 1)) : ℤ) : k)) ?_)
  funext j
  simp only [faceDrop]
  refine congr_arg (plusMinusFront 0 (R + 1 + 1) σ τ) (Fin.ext ?_)
  simp only [Fin.succAbove, finCongr_apply, Fin.lt_def, Fin.val_cast, Fin.val_castSucc]
  split_ifs <;> simp [Fin.val_succ]

/-- **Pure combinatorial Alexander–Whitney match for the `posNeg` case B**
(`0 ≤ p`, `p + q = -1`, `q ≤ -2`; write `p = R + 1`) of `eq:cup-diag-chain`, on a
domain basis single tuple `σ : Fin (termEntries 0) → H` (`= Fin 1 → H`).

This is the residual identity that remains once the three composite/bridge
expansions of `diagonalφ_chain_posNeg` case B have fired (via cup-12-1-2-4-2-1-1
and cup-12-1-2-4-2-1-2), all `reindexDiag`/`eqToHom`/`.toNat` transports stripped.
Its three summands are exactly the right-hand sides of those leg lemmas:

* **LHS** — the norm-seam `τ`-sum in the mixed frame (RHS of
  `diagonalφ_posNeg_lhs_seam_single` at `p = R+1`, `(-(p+q)).toNat = 1`); the seam
  differential `X.d 0 (-1)` is the norm map, so the sum spreads over the whole
  `H`-orbit `d : Fin 1 → H` (no `(-1)^i` face sign);
* **RHS term 1** — the `phiPlusMinus (∂⊗1)` front face-drop `τ`-sum (RHS of
  `phiPlusMinus_comp_dTensorOne_termIso_inv_single 0 (R+1)`);
* **RHS term 2**, scaled by `Int.negOnePow ↑(R+1) = Int.negOnePow p` — the
  `phiPlusMinus (1⊗∂)` back co-face insertion `τ`-sum (RHS of
  `phiPlusMinus_comp_oneTensorD_termIso_inv_single 0 R`).

The genuine content is the mixed-degree Alexander–Whitney shared-middle-vertex
cancellation together with the norm-seam collapse.  It is the mirror of the
sibling `diagonalφ_chain_minusPlus_AW_match` (roles of the front/back factors
swapped: here the FRONT factor is the large positive side).  The three RHS-leg
frames (`X.X ↑(0+(R+1))`, `X.X (↑0+↑(R+1))`) are coerced into the mixed LHS frame
(`X.X ↑(R+1)`, `X.X (-↑(R+1)-↑1)`) by the codomain `eqToHom` transports.

blueprint.tex `cup:tate` (proof, mixed degree formula, AW cancellation, case B). -/
-- Long proof (78 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: case-B AW cancellation, two families matched after the
--   norm-seam reindex (lemma above).
-- * A general lemma to extract, or a construction to fix? Helpers already extracted
--   (`diagonalφ_posNeg_norm_seam_reindex`, `…_case_B_interior_cancel`).
-- * Suboptimal or circular? Not circular.
theorem diagonalφ_chain_posNeg_AW_match (R : ℕ)
    (σ : Fin (termEntries (0 : ℤ)) → H) :
    (∑ d : Fin 1 → H, ∑ t : Fin (R + 1) → H,
        (((mixedPosIso k H (R + 1)).inv.hom
            (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
          ⊗ₜ[k] ((mixedNegIso k H (R + 1) 1).inv.hom
            (MonoidAlgebra.single
              (fun x : Fin ((R + 1) + 1) =>
                Fin.append (fun j => t j.rev) d
                  (finCongr (show (R + 1) + 1 = (R + 1) + 1 from rfl).symm x))
                (1 : k)))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X ((↑(0 + (R + 1)) : ℤ)) = (X).X ((↑(R + 1) : ℤ))
              by norm_num))
            (eqToHom (show (X).X (-(↑((R + 1) + 1) : ℤ))
                = (X).X (-(↑(R + 1) : ℤ) - (↑(1 : ℕ) : ℤ)) by push_cast; ring_nf))).hom
          (∑ τ : Fin (R + 1 + 1) → H,
            ((termIso k H ((↑(0 + (R + 1)) : ℤ))).inv.hom
                (∑ i : Fin (0 + (R + 1) + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i (plusMinusFront 0 (R + 1 + 1) σ τ)) (1 : k)))
              ⊗ₜ[k] ((termIso k H (-(↑((R + 1) + 1) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (plusMinusBack (R + 1 + 1) (Nat.le_add_left 1 (R + 1)) τ) (1 : k))))
        + (Int.negOnePow ((R + 1 : ℕ) : ℤ) : ℤ) •
          (MonoidalCategory.tensorHom
              (eqToHom (show (X).X (((0 : ℤ)) + ↑(R + 1)) = (X).X ((↑(R + 1) : ℤ))
                by push_cast; ring_nf))
              (eqToHom (show (X).X (-(↑(R + 2) : ℤ))
                  = (X).X (-(↑(R + 1) : ℤ) - (↑(1 : ℕ) : ℤ)) by push_cast; ring_nf))).hom
            (∑ τ : Fin (R + 1) → H,
              ((termIso k H (((0 : ℤ)) + ↑(R + 1))).inv.hom
                  (MonoidAlgebra.single (plusMinusFront 0 (R + 1) σ τ) (1 : k)))
                ⊗ₜ[k] ((termIso k H (-(↑(R + 2) : ℤ))).inv.hom
                  (∑ pos : Fin (R + 1 + 1), ∑ ν : H,
                    MonoidAlgebra.single
                      (Fin.insertNth pos ν (plusMinusBack (R + 1) (Nat.le_add_left 1 R) τ))
                      ((1 : k) * (-1 : k) ^ (pos : ℕ))))) := by
  classical
  -- Bridge `mixedNegIso a b` → clean `termIso (-a-b)` frame on a basis single
  -- (mirror of the `hNeg` local `have` used in the sibling corner proof).
  have hnegconv : ∀ (a b : ℕ) [NeZero b] (β : Fin (a + b) → H) (r : k),
      (Rep.Hom.hom (mixedNegIso k H a b).inv) (MonoidAlgebra.single β r)
        = (Rep.Hom.hom (termIso k H (-(a : ℤ) - (b : ℤ))).inv)
            (MonoidAlgebra.single (fun i => β (finCongr (termEntries_neg_add a b) i)) r) := by
    intro a b _ β r
    rw [mixedNegIso, Iso.trans_inv]
    simp only [eqToIso.inv, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    rw [eqToHom_ofMulAction_single_smul (k := k) (H := H) (termEntries_neg_add a b).symm β r]
  -- === LHS bridge: `mixedPos`/`mixedNeg` frame → clean `termIso` frame ===
  have hL :
      (∑ d : Fin 1 → H, ∑ t : Fin (R + 1) → H,
        (((mixedPosIso k H (R + 1)).inv.hom
            (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
          ⊗ₜ[k] ((mixedNegIso k H (R + 1) 1).inv.hom
            (MonoidAlgebra.single
              (fun x : Fin ((R + 1) + 1) =>
                Fin.append (fun j => t j.rev) d
                  (finCongr (show (R + 1) + 1 = (R + 1) + 1 from rfl).symm x))
                (1 : k)))))
        = (∑ d : Fin 1 → H, ∑ t : Fin (R + 1) → H,
          (((termIso k H ((R + 1 : ℕ) : ℤ)).inv.hom
              (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
            ⊗ₜ[k] ((termIso k H (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => Fin.append (fun i => t i.rev) d
                  (finCongr
                    (show termEntries (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (R + 1) + 1 by
                      rw [show (-((R + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.negSucc (R + 1) by
                          rw [Int.negSucc_eq]; push_cast; ring, termEntries_negSucc]) j))
                (1 : k))))) := by
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hnegconv (R + 1) 1]
    rfl
  -- Rewrite the LHS into the clean frame and reduce to the core statement.
  rw [hL]
  refine (diagonalφ_chain_posNeg_AW_match_core k H R σ).trans ?_
  -- Goal: `coreRHS = goalRHS`.  Split off the two summands.
  refine congr_arg₂ (· + ·) ?_ ?_
  · -- === RHS term 1 : `∂ ⊗ 1` leg ===
    symm
    rw [Rep.hom_tensorHom, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Representation.IntertwiningMap.tensor_apply]
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
    · -- front factor: push the `eqToHom` degree transport through the face-drop `∑`
      -- reindexing the inner co-face sum into the clean `termIso ↑(R+1)` frame.
      -- Pure `Fin.cast`/`Fin.succAbove` face-drop naturality under the transport;
      -- deferred (the `simp`/`rw` sum-push over the nested `eqToHom ∘ termIso.inv`
      -- with the `Int.negOnePow` smul summand does not converge here).
      exact diagonalφ_posNeg_term1_front_transport k H R σ τ
    · -- back factor: single transport bridge
      rw [eqToHom_termIso_inv_single' k H (-(↑((R + 1) + 1) : ℤ))
          (-(↑(R + 1) : ℤ) - (↑(1 : ℕ) : ℤ)) (by push_cast; ring)]
      exact congr_arg _ (congr_arg (MonoidAlgebra.single · (1 : k)) (funext fun _ => rfl))
  · -- === RHS term 2 : `1 ⊗ ∂` leg (scaled by the sign) ===
    refine congr_arg (fun z => (Int.negOnePow ((R + 1 : ℕ) : ℤ) : ℤ) • z) ?_
    symm
    rw [Rep.hom_tensorHom, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Representation.IntertwiningMap.tensor_apply]
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
    · -- front factor: single transport bridge
      rw [eqToHom_termIso_inv_single' k H (((0 : ℤ)) + ↑(R + 1)) ((↑(R + 1) : ℤ))
          (by push_cast; ring)]
      exact congr_arg _ (congr_arg (MonoidAlgebra.single · (1 : k)) (funext fun _ => rfl))
    · -- back factor: push the transport through the `∑ pos ∑ ν` co-face sum
      simp only [map_sum]
      refine Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [← ma_smul_single_one _ ((1 : k) * (-1 : k) ^ (pos : ℕ)),
        map_smul, map_smul,
        eqToHom_termIso_inv_single' k H (-(↑(R + 2) : ℤ))
          (-(↑(R + 1) : ℤ) - (↑(1 : ℕ) : ℤ)) (by push_cast; ring),
        ← map_smul, ma_smul_single_one]
      exact congr_arg _ (congr_arg (MonoidAlgebra.single · ((1 : k) * (-1 : k) ^ (pos : ℕ)))
        (funext fun _ => rfl))

/-- **posNeg case-B RHS term1 degree-cast bridge** (`0 ≤ p`, `p + q = -1`,
`q ≤ -2`; write `p = R + 1`, `q = -(R+2)`).

Standalone bridge for the first RHS leg of the residual case-B transport strip in
`diagonalφ_chain_posNeg`, consumed by the glue task cup-12-1-2-4-2-1-4.  After
the two RHS composites of case B have fired via `phiPlusMinus_caseB_rhs1_bridge`
and `phiPlusMinus_comp_dTensorOne_termIso_inv_single`, the goal's first RHS
summand is the `phiPlusMinus (∂⊗1)` face-drop `τ`-sum wrapped by the codomain
`eqToHom ⊗ₘ eqToHom` transport, spelled at the raw `.toNat`/negSucc degrees
`P := (p+1+q).toNat`, `S := (-q).toNat - 1`.  This lemma parametrises those two
degrees as genuine `ℕ` variables with the collapsing equalities `P = 0`,
`S = R + 1` so that `subst` folds the `.toNat` casts to the clean frame and
identifies the goal term1 with the first summand of
`diagonalφ_chain_posNeg_AW_match` (front arity `plusMinusFront 0 (R+1+1) σ`,
outer degree `↑(0+(R+1))`, back degree `-↑((R+1)+1)`).  No AW combinatorics.

Model: `diagonalφ_chain_minusPlus_term1_single` (transport→clean-frame bridge).

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg case B, RHS term1). -/
theorem diagonalφ_chain_posNeg_term1_bridge (R : ℕ)
    (P S : ℕ) (hP : P = 0) (hS : S = R + 1)
    (σ : Fin (termEntries ((P : ℤ))) → H) :
    (MonoidalCategory.tensorHom
        (eqToHom (show (X).X ((↑(P + S) : ℤ)) = (X).X ((R : ℤ) + 1) by
          congr 1; rw [hP, hS]; push_cast; ring))
        (eqToHom (show (X).X (-(↑(S + 1) : ℤ)) = (X).X (-((R : ℤ) + 2)) by
          congr 1; rw [hS]; push_cast; ring))).hom
        (∑ τ : Fin (S + 1) → H,
          ((termIso k H ((↑(P + S) : ℤ))).inv.hom
              (∑ i : Fin (P + S + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single (faceDrop (H := H) i (plusMinusFront P (S + 1) σ τ)) (1 : k)))
            ⊗ₜ[k] ((termIso k H (-(↑(S + 1) : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack (S + 1) (Nat.le_add_left 1 S) τ) (1 : k))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X ((↑(0 + (R + 1)) : ℤ)) = (X).X ((↑(R + 1) : ℤ))
              by norm_num))
            (eqToHom (show (X).X (-(↑((R + 1) + 1) : ℤ))
                = (X).X (-(↑(R + 1) : ℤ) - (↑(1 : ℕ) : ℤ)) by push_cast; ring_nf))).hom
          (∑ τ : Fin (R + 1 + 1) → H,
            ((termIso k H ((↑(0 + (R + 1)) : ℤ))).inv.hom
                (∑ i : Fin (0 + (R + 1) + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i (plusMinusFront 0 (R + 1 + 1)
                      (fun i => σ (finCongr (show termEntries ((0 : ℕ) : ℤ)
                        = termEntries ((P : ℕ) : ℤ) by rw [hP]) i)) τ)) (1 : k)))
              ⊗ₜ[k] ((termIso k H (-(↑((R + 1) + 1) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (plusMinusBack (R + 1 + 1) (Nat.le_add_left 1 (R + 1)) τ) (1 : k)))) := by
  subst hP hS
  rfl

/-- **Codomain `eqToHom`-transport strip for the LHS leg of `posNeg` case B**
(`0 ≤ p`, `p + q = -1`, `q ≤ -2`; `p = R + 1`, `q = -(R + 2)`).

Bridges the goal-LHS of `diagonalφ_chain_posNeg` case B — the norm-seam `τ`-sum
produced by `diagonalφ_posNeg_lhs_seam_single`, wrapped in the codomain
`tensorHom (eqToHom) (eqToHom)` degree transports and stated at the `.toNat`
degrees `P = p.toNat`, `N = (-(p+q)).toNat` — to the bare
`diagonalφ_chain_posNeg_AW_match` LHS at the clean degree `R + 1`.

The content is purely the codomain `eqToHom` absorption into the
`mixedPosIso`/`mixedNegIso` reindexing together with the degree casts
`↑(R+1).toNat = ↑(R+1)`, `(-(…)).toNat = 1`: generalizing the `.toNat` degrees as
`ℕ` parameters `P` (`hP : P = R + 1`) and `N` (`hN : N = 1`), a single `subst`
collapses the `eqToHom`s to `𝟙` (their domain/codomain integer indices are then
definitionally equal) and the `finCongr`/`Fin.cast` to `rfl`.  Modelled on
`diagonalφ_chain_minusPlus_lhs_match`.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg case B, LHS strip). -/
lemma diagonalφ_chain_posNeg_lhs_match (R P N : ℕ) [NeZero N]
    (hP : P = R + 1) (hN : N = 1) :
    (MonoidalCategory.tensorHom
        (eqToHom (show (X).X ((P : ℤ)) = (X).X ((R : ℤ) + 1)
          by rw [hP]; push_cast; ring_nf))
        (eqToHom (show (X).X (-(P : ℤ) - (N : ℤ)) = (X).X (-((R : ℤ) + 2))
          by subst hP hN; push_cast; ring_nf))).hom
      (∑ d : Fin 1 → H, ∑ t : Fin P → H,
        (((mixedPosIso k H P).inv.hom
            (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
          ⊗ₜ[k] ((mixedNegIso k H P N).inv.hom
            (MonoidAlgebra.single
              (fun x : Fin (P + N) =>
                Fin.append (fun j => t j.rev) d
                  (finCongr (show P + 1 = P + N by omega).symm x)) (1 : k)))))
      = (∑ d : Fin 1 → H, ∑ t : Fin (R + 1) → H,
          (((mixedPosIso k H (R + 1)).inv.hom
              (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
            ⊗ₜ[k] ((mixedNegIso k H (R + 1) 1).inv.hom
              (MonoidAlgebra.single
                (fun x : Fin ((R + 1) + 1) =>
                  Fin.append (fun j => t j.rev) d
                    (finCongr (show (R + 1) + 1 = (R + 1) + 1 from rfl).symm x))
                  (1 : k))))) := by
  subst hP hN
  -- The two codomain `eqToHom`s are transports between definitionally-equal degree
  -- indices (`↑(R+1) = ↑R+1`, `-↑(R+1)-↑1 = -(↑R+2)`), so each is defeq to `𝟙`; pushing
  -- the outer tensor over the double sum leaves `(eqToHom).hom` acting as the identity
  -- on each `mixedPosIso`/`mixedNegIso` factor, and the `finCongr` reindexings coincide.
  rw [Rep.hom_tensorHom, map_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Representation.IntertwiningMap.tensor_apply]
  rfl

/-- **RHS term2 `(1⊗∂)` `eqToHom`/degree-cast bridge for `posNeg` case B**
(`0 ≤ p`, `p + q = -1`, `q ≤ -2`; `p = R + 1`, `q = -(R + 2)`).

Bridges the goal-RHS second summand of `diagonalφ_chain_posNeg` case B — the
`phiPlusMinus (1⊗∂)` back co-face insertion `τ`-sum produced by
`phiPlusMinus_comp_oneTensorD_termIso_inv_single` at the `.toNat` front/back
degrees `A = (p+(q+1)).toNat`, `B = (-(q+1)).toNat - 1`, wrapped in the codomain
`tensorHom (eqToHom) (eqToHom)` degree transports and scaled by
`Int.negOnePow p` — to the RHS term2 of `diagonalφ_chain_posNeg_AW_match` at the
clean degrees `0`, `R`.

The content is purely degree bookkeeping: generalizing the `.toNat` degrees as
`ℕ` parameters `A` (`hA : A = 0`) and `B` (`hB : B = R`), a single `subst`
collapses the `eqToHom`s, `termIso` degrees and `Fin` arities to the clean frame,
after which the two sides are definitionally equal (`(↑A:ℤ) =def 0`,
`(R:ℤ)+1 =def ↑(R+1)`, `-((R:ℤ)+2) =def -↑(R+1)-↑1` on the `negSucc` frame, and
the `negOnePow` argument `(R:ℤ)+1 =def ↑(R+1)`).  Mirror of
`diagonalφ_chain_minusPlus_term2_bridge`; no AW combinatorics.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg case B, RHS term2). -/
lemma diagonalφ_chain_posNeg_term2_bridge (R A B : ℕ)
    (hA : A = 0) (hB : B = R)
    (hf : (X).X ((A : ℤ) + ↑(B + 1)) = (X).X ((R : ℤ) + 1))
    (hb : (X).X (-(↑(B + 2) : ℤ)) = (X).X (-((R : ℤ) + 2)))
    (σ : Fin (termEntries ((A : ℕ) : ℤ)) → H) :
    (Int.negOnePow ((R : ℤ) + 1) : ℤ) •
      (MonoidalCategory.tensorHom (eqToHom hf) (eqToHom hb)).hom
        (∑ τ : Fin (B + 1) → H,
          ((termIso k H ((↑A : ℤ) + ↑(B + 1))).inv.hom
              (MonoidAlgebra.single
                (plusMinusFront A (B + 1) σ τ) (1 : k)))
            ⊗ₜ[k] ((termIso k H (-(↑(B + 2) : ℤ))).inv.hom
              (∑ pos : Fin (B + 1 + 1), ∑ ν : H,
                MonoidAlgebra.single
                  (Fin.insertNth pos ν (plusMinusBack (B + 1) (Nat.le_add_left 1 B) τ))
                  ((1 : k) * (-1 : k) ^ (pos : ℕ)))))
      = (Int.negOnePow ((R + 1 : ℕ) : ℤ) : ℤ) •
          (MonoidalCategory.tensorHom
              (eqToHom (show (X).X (((0 : ℤ)) + ↑(R + 1)) = (X).X ((↑(R + 1) : ℤ))
                by push_cast; ring_nf))
              (eqToHom (show (X).X (-(↑(R + 2) : ℤ))
                  = (X).X (-(↑(R + 1) : ℤ) - (↑(1 : ℕ) : ℤ)) by push_cast; ring_nf))).hom
            (∑ τ : Fin (R + 1) → H,
              ((termIso k H (((0 : ℤ)) + ↑(R + 1))).inv.hom
                  (MonoidAlgebra.single (plusMinusFront 0 (R + 1)
                    (fun j => σ (finCongr (show termEntries ((0 : ℕ) : ℤ)
                      = termEntries ((A : ℕ) : ℤ) by rw [hA]) j)) τ) (1 : k)))
                ⊗ₜ[k] ((termIso k H (-(↑(R + 2) : ℤ))).inv.hom
                  (∑ pos : Fin (R + 1 + 1), ∑ ν : H,
                    MonoidAlgebra.single
                      (Fin.insertNth pos ν (plusMinusBack (R + 1) (Nat.le_add_left 1 R) τ))
                      ((1 : k) * (-1 : k) ^ (pos : ℕ))))) := by
  -- After `subst`, both `.toNat` frames collapse to the clean `0`, `R` frame; the
  -- residual differences (`(↑A:ℤ) =def 0`, `(R:ℤ)+1 =def ↑(R+1)`,
  -- `-((R:ℤ)+2) =def -↑(R+1)-↑1`, and the `negOnePow` argument) are all
  -- definitional, so the two sides coincide up to `rfl`.
  subst hA hB
  rfl

-- blueprint.tex `cup:tate` (case A: p=0 boundary); performance-extracted branch of
-- `diagonalφ_chain_posNeg` (hygiene-heartbeats-6-2).
-- Long proof (86 lines, was 94), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: basis reduction plus two transport legs for case A.
-- * A general lemma to extract, or a construction to fix? General lemma: the shared
--   `termIso`-basis-single ext preamble (`termIso_inv_single_hom_ext`).
-- * Suboptimal or circular? Not circular.
private theorem diagonalφ_chain_posNeg_caseA (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1)
    (hs : p + q < 0) (hc : p + q = -1) (hb : q = -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
      have : NeZero (-(p + q)).toNat := ⟨by omega⟩
      rw [diagonalφ_posNeg k H p q hp hq hs]
      rw [diagonalφ_plusMinus k H (p + 1) q (by omega) (by omega) (by omega)]
      subst hb
      have hp0 : p = 0 := by omega
      subst hp0
      rw [diagonalφ_pos k H 0 (-1 + 1) hp (by norm_num)]
      -- Reduce the morphism equality to evaluation on a domain basis single
      -- `(termIso (p+q+1)).inv.hom (single c 1)`, distributing both sides to
      -- `.hom`-of-single form (same reduction step as case B/D).  The residual
      -- pure `τ`-sum identity — LHS via `phiPosNeg_comp_dcomp_seam_single`, RHS
      -- leg 1 via `phiPlusMinus_comp_dTensorOne_termIso_inv_single`, RHS leg 2
      -- via `phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner` — is
      -- deferred to `cup-12-1-2-4-1-2`.
      refine termIso_inv_single_hom_ext k H fun c => ?_
      simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
        Representation.IntertwiningMap.coe_add, Pi.add_apply]
      have hL := lhs_reindexDiag_posNeg_seam_single (k := k) (H := H) c (by omega) (by omega)
          (by omega)
      have hR1 := phiPlusMinus_dTensorOne_reindexDiag_corner_termIso_inv_single (k := k)
          (H := H) c 1
      have hR2 := rhsLeg2_corner_reindexDiag_termIso_inv_single k H c
      conv_lhs => rw [hL]
      conv_rhs => rw [hR1]
      simp only [Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply]
      rw [hR2, one_smul]
      rw [phiPosNeg_comp_dcomp_seam_single (k := k) 0 c,
        phiPlusMinus_comp_dTensorOne_termIso_inv_single (k := k) 0 0 _]
      simp only [mixedPosIso, Nat.reduceAdd,
        Int.reduceNeg, Int.reduceAdd,
        Fintype.sum_unique, Fin.sum_univ_two]
      have hmn : ∀ β : Fin (0 + 1) → H,
          (Rep.Hom.hom (mixedNegIso k H 0 1).inv) (MonoidAlgebra.single β (1 : k))
            = (Rep.Hom.hom (termIso k H (-1 : ℤ)).inv) (MonoidAlgebra.single β (1 : k)) := by
        intro β
        rw [mixedNegIso, Iso.trans_inv]
        simp only [eqToIso.inv, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
        rw [eqToHom_ofMulAction_single_smul (k := k) (H := H)
          (show (0 + 1 : ℕ) = termEntries (-(0:ℤ) - 1) from (termEntries_neg_add 0 1).symm) β 1]
        rfl
      simp only [hmn]
      -- Fold-level tuple simplifications (generic in the front block `cc`), valid for
      -- any `cc`, so no `finCongr`/degree-cast proof term needs to be matched.
      have g1 : ∀ (cc : Fin (termEntries ((0:ℕ):ℤ)) → H) (y : Fin 1 → H),
          faceDrop 0 (plusMinusFront 0 1 cc y) = y := by
        intro cc y; funext j; fin_cases j
        simp only [faceDrop, plusMinusFront, Fin.succAbove, finCongr, Fin.append, Fin.addCases,
          Equiv.coe_fn_mk, termEntries_ofNat, Fin.isValue, Fin.val_cast,
          Fin.lt_def, Fin.val_zero]
        rw [dite_eq_right (by decide)]
        exact congrArg y (Fin.ext (by decide))
      have g2 : ∀ (cc : Fin (termEntries ((0:ℕ):ℤ)) → H) (y : Fin 1 → H),
          faceDrop 1 (plusMinusFront 0 1 cc y) = fun _ : Fin 1 => cc ⟨0, by decide⟩ := by
        intro cc y; funext j; fin_cases j
        simp only [faceDrop, plusMinusFront, Fin.succAbove, finCongr, Fin.append, Fin.addCases,
          Equiv.coe_fn_mk, termEntries_ofNat, Fin.isValue, Fin.val_cast]
        rw [dite_eq_left (by decide)]
        exact congrArg cc (Fin.ext (by decide))
      have g3 : ∀ (y : Fin 1 → H), plusMinusBack 1 (by decide) y = y := by
        intro y; funext j; fin_cases j
        simp only [plusMinusBack, finCongr, Fin.rev]
        exact congrArg y (Fin.ext (by decide))
      have g4 : ∀ (cc : Fin (termEntries ((0:ℕ):ℤ)) → H),
          (phiNonnegBasis (H := H) 0 0 cc).1 = fun _ : Fin 1 => cc ⟨0, by decide⟩ := by
        intro cc; funext j; fin_cases j
        simp only [phiNonnegBasis]
        exact congrArg cc (Fin.ext (by decide))
      simp only [g1, g2, g3, g4, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, Int.negOnePow_zero, Int.negOnePow_one, Units.val_one, Units.val_neg,
        Int.cast_one, Int.cast_neg, one_smul, neg_smul, map_add, map_neg,
        TensorProduct.add_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_sum, map_sum]
      have a1 : ∀ x : Fin 1 → H, Fin.cons (x 0) (default : Fin 0 → H) = x := by
        intro x; funext i; fin_cases i; rfl
      have a2 : ∀ x : Fin 1 → H,
          Fin.append (fun j : Fin 0 => (default : Fin 0 → H) j.rev) x = x := by
        intro x; funext i; fin_cases i; rfl
      simp only [a1, a2]
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) H), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have t7 : (fun _ : Fin 1 => (Equiv.funUnique (Fin 1) H) x) = x := by
        funext x_1; fin_cases x_1; simp [Equiv.funUnique]
      simp only [t7, Function.comp_apply]
      push_cast
      -- The two constant front blocks (term1's `faceDrop 1`, term2's `phiNonneg`) are already
      -- syntactically equal; their `∓1` copies cancel.
      rw [add_assoc, neg_add_cancel, add_zero]

-- blueprint.tex `cup:tate` (case B: p+q=-1 interior q≤-2); performance-extracted branch of
-- `diagonalφ_chain_posNeg` (hygiene-heartbeats-6-2).
-- Long proof (77 lines, was 85), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: basis reduction then `diagonalφ_chain_posNeg_AW_match`.
-- * A general lemma to extract, or a construction to fix? General lemma: the shared
--   `termIso`-basis-single ext preamble (`termIso_inv_single_hom_ext`).
-- * Suboptimal or circular? Not circular.
private theorem diagonalφ_chain_posNeg_caseB (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1)
    (hs : p + q < 0) (hc : p + q = -1) (hb : q ≠ -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
      have : NeZero (-(p + q)).toNat := ⟨by omega⟩
      rw [diagonalφ_posNeg k H p q hp hq hs]
      rw [diagonalφ_plusMinus k H (p + 1) q (by omega) (by omega) (by omega)]
      rw [diagonalφ_plusMinus k H p (q + 1) hp (by omega) (by omega)]
      -- Reduce the morphism equality to evaluation on a domain basis single
      -- `(termIso (p+q+1)).inv.hom (single c 1)`, distributing both sides to
      -- `.hom`-of-single form.  (Same reduction step as case D.)  The LHS is the
      -- `phiPosNeg` leg through `reindexDiag`; the two RHS legs are the two
      -- `phiPlusMinus` composites `(∂⊗1)φ_{p+1,q}` and `(-1)^p(1⊗∂)φ_{p,q+1}`,
      -- matched respectively by
      -- `phiPlusMinus_comp_dTensorOne_termIso_inv_single` and
      -- `phiPlusMinus_comp_oneTensorD_termIso_inv_single` (general back arity),
      -- and the LHS by `phiPosNeg_comp_dcomp_negSucc_single` /
      -- `phiPosNeg_comp_dcomp_seam_single`.  What remains after substituting
      -- those composites and reconciling the `reindexDiag`/`eqToHom`/degree-cast
      -- transports is the pure `τ`-sum combinatorial identity.
      refine termIso_inv_single_hom_ext k H fun c => ?_
      simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
        Representation.IntertwiningMap.coe_add, Pi.add_apply]
      have hL := diagonalφ_posNeg_lhs_seam_single k p q hp hc c
      rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hL
      rw [hL, phiPlusMinus_caseB_rhs1_bridge (k := k) (H := H) p q hp hc (by omega) c]
      rw [Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply]
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
      rw [phiPlusMinus_caseB_rhs2_bridge (k := k) (H := H) p q hp hc (by omega) c]
      rw [phiPlusMinus_comp_dTensorOne_termIso_inv_single (k := k) (H := H)
            (p + 1 + q).toNat ((-q).toNat - 1) _,
        phiPlusMinus_comp_oneTensorD_termIso_inv_single (k := k) (H := H)
            (p + (q + 1)).toNat ((-(q + 1)).toNat - 1) _]
      -- **Machine-checked reduction (cup-12-1-2-4-2-1).**  All three case-B legs
      -- have now fired: the LHS seam bridge `diagonalφ_posNeg_lhs_seam_single`
      -- (norm-seam τ-sum), and the two RHS `phiPlusMinus` composites via the
      -- transport bridges `phiPlusMinus_caseB_rhs1_bridge` /
      -- `phiPlusMinus_caseB_rhs2_bridge` followed by
      -- `phiPlusMinus_comp_dTensorOne_termIso_inv_single` /
      -- `phiPlusMinus_comp_oneTensorD_termIso_inv_single`.  The residual is the
      -- pure `(eqToHom ⊗ eqToHom)` transport reconciliation between the
      -- `.toNat`/negSucc goal frame and the clean `R = p.toNat - 1` frame of the
      -- already-stated combinatorial identity `diagonalφ_chain_posNeg_AW_match`
      -- (no `phiPosNeg`/`phiPlusMinus`/`reindexDiag`/bridge reasoning remains).
      -- **Transport strip (cup-12-1-2-4-2-1-4).**  Move to the clean `p = R+1`,
      -- `q = -(R+2)` frame; the LHS seam τ-sum, the RHS term1 `(∂⊗1)` face-drop
      -- τ-sum and the RHS term2 `(1⊗∂)` co-face τ-sum each strip to the clean
      -- `R+1` frame via `diagonalφ_chain_posNeg_lhs_match` / `_term1_bridge` /
      -- `_term2_bridge` (all rewrite in the `.toNat`/negSucc frame, avoiding the
      -- dependent-degree `whnf` blow-up), after which the goal is exactly
      -- `diagonalφ_chain_posNeg_AW_match k H R σ` with `σ = c ∘ finCongr`; the two
      -- RHS legs then differ from the AW-match spelling only in the `finCongr`
      -- reindexing of `c` in the front block, closed by `Fin` proof irrelevance.
      obtain ⟨R, rfl⟩ : ∃ R : ℕ, p = (R : ℤ) + 1 := ⟨(p - 1).toNat, by omega⟩
      obtain ⟨rfl⟩ : q = -((R : ℤ) + 2) := by omega
      rw [diagonalφ_chain_posNeg_lhs_match k H R ((R : ℤ) + 1).toNat
            (-((R : ℤ) + 1 + -((R : ℤ) + 2))).toNat (by omega) (by omega),
        diagonalφ_chain_posNeg_term1_bridge k H R
            ((R : ℤ) + 1 + 1 + -((R : ℤ) + 2)).toNat ((- -((R : ℤ) + 2)).toNat - 1)
            (by omega) (by omega)]
      rw [diagonalφ_chain_posNeg_term2_bridge k H R
          (((R : ℤ) + 1 + (-((R : ℤ) + 2) + 1)).toNat) ((-(-((R : ℤ) + 2) + 1)).toNat - 1)
          (by omega) (by omega) (by congr 1; omega) (by congr 1)]
      refine Eq.trans (diagonalφ_chain_posNeg_AW_match k H R
          (fun l => c (finCongr (show termEntries (0 : ℤ)
              = termEntries (↑R + 1 + -(↑R + 2) + 1) by
            rw [show (↑R + 1 + -(↑R + 2) + 1 : ℤ) = (0 : ℤ) by ring]) l))) ?_
      refine congr_arg₂ (· + ·) ?_ ?_
      · -- term1 (∂⊗1) leg: only the front block function differs (finCongr reindexing)
        refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
        refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        refine congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_)
        refine congrArg (faceDrop i) ?_
        refine congrArg (fun F => plusMinusFront 0 (R + 1 + 1) F τ) ?_
        funext l
        exact congrArg c (Fin.ext rfl)
      · -- term2 (1⊗∂) leg: front blocks differ only by `finCongr` reindexing of `c`
        -- (both at the clean `R+1` frame), so `congr` closes it up to `Fin` proof
        -- irrelevance.
        congr 1

/-- `eqToHom` degree transport of a `termIso` basis single with an arbitrary coefficient. -/
private lemma eqToHom_termIso_inv_single_coeff' (A B : ℤ) (h : A = B)
    (γ : Fin (termEntries A) → H) (r : k) :
    (Rep.Hom.hom (eqToHom (congrArg (completeStandardComplex k H).X h)))
        ((Rep.Hom.hom (termIso k H A).inv) (MonoidAlgebra.single γ r))
      = (Rep.Hom.hom (termIso k H B).inv)
          (MonoidAlgebra.single (fun i => γ (finCongr (congrArg termEntries h).symm i)) r) := by
  subst h; simp [finCongr]

/-- The `k`-power sign `(-1)^m` acts as the `ℤ`-sign `Int.negOnePow m`. -/
private lemma neg_one_pow_smul_eq_negOnePow_zsmul (m : ℕ) {M : Type u} [AddCommGroup M]
    [Module k M] (Y : M) : (-1 : k) ^ m • Y = (↑(Int.negOnePow (↑m : ℤ)) : ℤ) • Y := by
  rw [Int.coe_negOnePow_natCast, ← Int.cast_smul_eq_zsmul k]
  push_cast
  ring_nf

-- blueprint.tex `cup:tate` (case D: interior p+q≤-2, q≤-2); performance-extracted branch of
-- `diagonalφ_chain_posNeg` (hygiene-heartbeats-6-2).
-- Long proof (172 lines, was 180), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: basis reduction, three case-D bridges, then the reindexed
--   `diagonalAW_finsupp_identity`.
-- * A general lemma to extract, or a construction to fix? Extraction done:
--   `eqToHom_termIso_inv_single_coeff'`, `neg_one_pow_smul_eq_negOnePow_zsmul` lifted; the shared
--   `termIso`-basis-single ext preamble (`termIso_inv_single_hom_ext`) remains.
-- * Suboptimal or circular? Not circular.
private theorem diagonalφ_chain_posNeg_caseD (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1)
    (hs : p + q < 0) (hc : p + q ≠ -1) (hb : q ≠ -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  have : NeZero (-(p + q)).toNat := ⟨by omega⟩
  rw [diagonalφ_posNeg k H p q hp hq hs]
  have : NeZero (-((p + 1) + q)).toNat := ⟨by omega⟩
  rw [diagonalφ_posNeg k H (p + 1) q (by omega) hq (by omega)]
  have : NeZero (-(p + (q + 1))).toNat := ⟨by omega⟩
  rw [diagonalφ_posNeg k H p (q + 1) hp (by omega) (by omega)]
  refine termIso_inv_single_hom_ext k H fun c => ?_
  simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply]
  -- Step 1 of cup-12-1-2-4-4-1 done: the case-D morphism equality is now
  -- reduced to evaluation on the basis single `(termIso (p+q+1)).inv.hom
  -- (single c 1)`, with both sides distributed to `.hom`-of-single form.
  -- Substitute the three case-D transport bridge lemmas
  -- (cup-12-1-2-4-4-1-1 / -1-2-1 / -1-2-2):
  --   * LHS  — `diagonalφ_posNeg_lhs_single` (re-associate the distributed
  --     `reindexDiag ∘ X.d` back into a `≫` composite first);
  --   * RHS leg 1 (`d ⊗ 1`, no sign) — `phiPosNeg_caseD_rhs1_bridge`;
  --   * RHS leg 2 (`1 ⊗ d`, `negOnePow` sign) — `phiPosNeg_caseD_rhs2_bridge`.
  -- The degree-bookkeeping side conditions `hE?` come from
  -- `termEntries_add_one_eq`.
  have hE1 : termEntries (p + q + 1) = (-(p + 1 + q)).toNat := by
    have := termEntries_add_one_eq (p + q) (by omega); omega
  have hE2 : termEntries (p + q + 1) = (-(p + (q + 1))).toNat := by
    have := termEntries_add_one_eq (p + q) (by omega); omega
  conv_lhs => rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp]
  rw [diagonalφ_posNeg_lhs_single k p q hp (by omega) c,
    phiPosNeg_caseD_rhs1_bridge k p q hp (by omega) hE1 c,
    phiPosNeg_caseD_rhs2_bridge k p q hp (by omega) hE2 c]
  -- Residual: the pure combinatorial (Alexander–Whitney) τ-sum equality of
  -- the explicit expansions.
  have hNZn : NeZero (termEntries (p + q + 1)) := ⟨by rw [hE1]; omega⟩
  have hnegconv : ∀ (a b : ℕ) [NeZero b] (β : Fin (a + b) → H) (r : k),
      (Rep.Hom.hom (mixedNegIso k H a b).inv) (MonoidAlgebra.single β r)
        = (Rep.Hom.hom (termIso k H (-(a : ℤ) - (b : ℤ))).inv)
            (MonoidAlgebra.single
              (fun i => β (finCongr (termEntries_neg_add a b) i)) r) := by
    intro a b _ β r
    rw [mixedNegIso, Iso.trans_inv]
    simp only [eqToIso.inv, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply]
    rw [eqToHom_ofMulAction_single_smul (k := k) (H := H)
      (termEntries_neg_add a b).symm β r]
  -- Distribute the frames over the finite sums / scalars, then split every
  -- summand's tmul frame into its two legs.
  have split_leg : ∀ {A B C D E F : Rep k H} (e1 : B ⟶ E) (e2 : D ⟶ F)
      (f : A ⟶ B) (g : C ⟶ D) (s1 : A) (s2 : C),
      (Rep.Hom.hom (e1 ⊗ₘ e2)) ((Rep.Hom.hom f) s1 ⊗ₜ[k] (Rep.Hom.hom g) s2)
        = (Rep.Hom.hom e1) ((Rep.Hom.hom f) s1)
            ⊗ₜ[k] (Rep.Hom.hom e2) ((Rep.Hom.hom g) s2) := by
    intro A B C D E F e1 e2 f g s1 s2
    rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    map_sum, map_smul, split_leg]
  -- Every leg is now `eqToHom.hom (iso.inv (single …))`; transport each onto
  -- the pure `termIso p` / `termIso q` frame.
  have hpp : (↑p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
  -- Front transport with the *reduced* tuple type `Fin (p.toNat + 1)`, so
  -- `simp` unifies the `single` argument syntactically (the codomain of
  -- `mixedPosIso` is spelled `Fin (p.toNat + 1)`, not `Fin (termEntries ↑p.toNat)`).
  have htF : ∀ (γ : Fin (p.toNat + 1) → H) (r : k),
      (Rep.Hom.hom (eqToHom (congrArg (completeStandardComplex k H).X hpp)))
          ((Rep.Hom.hom (termIso k H (↑p.toNat : ℤ)).inv) (MonoidAlgebra.single γ r))
        = (Rep.Hom.hom (termIso k H p).inv)
            (MonoidAlgebra.single
              (fun i => γ (finCongr (congrArg termEntries hpp).symm i)) r) :=
    fun γ r => eqToHom_termIso_inv_single_coeff' k H (↑p.toNat : ℤ) p hpp γ r
  have hbL : (-(↑p.toNat : ℤ) - ↑(-(p + q)).toNat) = q := by
    rw [hpp, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -(p + q))]; ring
  have hbR1 : (-(↑(p.toNat + 1) : ℤ) - ↑(-(p + 1 + q)).toNat) = q := by
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -(p + 1 + q))]
    push_cast [hpp]; ring
  have hbR2 : (-(↑p.toNat : ℤ) - ↑((-(p + (q + 1))).toNat + 1)) = q := by
    rw [hpp]
    push_cast [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -(p + (q + 1)))]; ring
  -- Front collapse: `mixedPosIso p.toNat = termIso ↑p.toNat` definitionally,
  -- with an outer `eqToHom : X ↑p.toNat ⟶ X p`.  We collapse the *whole*
  -- `eqToHom.hom (mixedPosIso.inv (single …))` frame in one step
  -- (via `eqToHom_termIso_inv_single_coeff'`),
  -- rather than first unfolding `mixedPosIso` — the latter changes the stored
  -- `single` domain module to the `termEntries`-opaque `Fin (termEntries ↑p.toNat)`
  -- spelling, which then blocks `htF` from matching.
  have hmixFront : ∀ (γ : Fin (p.toNat + 1) → H) (r : k),
      (Rep.Hom.hom (eqToHom (congrArg (completeStandardComplex k H).X hpp)))
          ((Rep.Hom.hom (mixedPosIso k H p.toNat).inv) (MonoidAlgebra.single γ r))
        = (Rep.Hom.hom (termIso k H p).inv)
            (MonoidAlgebra.single
              (fun i => γ (finCongr (congrArg termEntries hpp).symm i)) r) := by
    intro γ r
    rw [mixedPosIso]
    exact eqToHom_termIso_inv_single_coeff' k H (↑p.toNat) p hpp γ r
  simp only [hnegconv, hmixFront, htF, eqToHom_termIso_inv_single_coeff' k H _ q hbL,
    eqToHom_termIso_inv_single_coeff' k H _ q hbR1,
    eqToHom_termIso_inv_single_coeff' k H _ q hbR2]
  -- Factor the common frame `Ω0 := (termIso p).inv ⊗ₘ (termIso q).inv` back out.
  have merge_leg : ∀ (s1 : (Rep.ofMulAction k H (Fin (termEntries p) → H)))
      (s2 : (Rep.ofMulAction k H (Fin (termEntries q) → H))),
      (Rep.Hom.hom ((termIso k H p).inv ⊗ₘ (termIso k H q).inv)) (s1 ⊗ₜ[k] s2)
        = (Rep.Hom.hom (termIso k H p).inv) s1
            ⊗ₜ[k] (Rep.Hom.hom (termIso k H q).inv) s2 := by
    intro s1 s2
    rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  simp only [← merge_leg, ← map_smul, ← map_zsmul, ← map_sum, ← map_add]
  -- The Rep/tensor-coercion layer is now fully removed: `merge_leg` re-factors
  -- the common frame `Ω0 := (termIso p).inv ⊗ₘ (termIso q).inv`, and `congrArg`
  -- peels it off, leaving a *pure* `Finsupp`/`TensorProduct` combinatorial
  -- identity — exactly `diagonalAW_finsupp_identity` (cup-12-1-2-4-4-2-2),
  -- modulo the finCongr/back-arity reindexing of the three summand families.
  -- That residual reindexing is the remaining obligation.
  refine congrArg (Rep.Hom.hom ((termIso k H p).inv ⊗ₘ (termIso k H q).inv)) ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = (m : ℤ) := ⟨p.toNat, hpp.symm⟩
  -- The residual identity is `diagonalAW_finsupp_identity` reindexed on the
  -- back factor: the front index type `Fin (termEntries ↑m)` is defeq to
  -- `Fin (m+1)`, while the back type `Fin (termEntries q)` is only *equal*
  -- (as a nat) to `Fin (m + (n0+1))`, reconciled by the canonical val-
  -- preserving cast `finCongr hq0`.
  have hq0 : termEntries q = m + (termEntries ((m : ℤ) + q + 1) + 1) := by
    have htq : termEntries q = (-q).toNat := by
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = Int.negSucc r := ⟨(-q).toNat - 1, by omega⟩
      simp [termEntries_negSucc]
    rw [htq, hE1]; omega
  have key := diagonalAW_finsupp_identity k m (termEntries ((m : ℤ) + q + 1)) c
  -- BUMP (B.1): `key` is a genuine `Finsupp` identity; cross into the `k[·]` carriers
  -- with `coeffLinearEquiv.symm` on both tensor factors before the back reindex.
  have hmap := congrArg
    (TensorProduct.map ((MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap :
        ((Fin (m + 1) → H) →₀ k) →ₗ[k] MonoidAlgebra k (Fin (m + 1) → H))
      (MonoidAlgebra.mapDomainLinearMap k k
          (fun w : Fin (m + (termEntries ((m : ℤ) + q + 1) + 1)) → H =>
        w ∘ (finCongr hq0 : Fin (termEntries q) → Fin
            (m + (termEntries ((m : ℤ) + q + 1) + 1))))
        ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap))
    key
  simp only [map_sum, map_smul, map_add, TensorProduct.map_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_symm_apply,
        MonoidAlgebra.ofCoeff_single,
    ma_mapDomainLinearMap_apply, MonoidAlgebra.mapDomain_single] at hmap
  refine Eq.trans ?_ (hmap.trans ?_)
  · rfl
  · simp only [TensorProduct.sum_tmul]
    rw [neg_one_pow_smul_eq_negOnePow_zsmul k m]
    refine congr_arg₂ (· + ·) ?_ ?_
    · -- Front `d ⊗ 1` neighbour: only the back tensor factor is reindexed.
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
      refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
      refine congrArg (fun f => MonoidAlgebra.single f (1 : k)) ?_
      funext i
      refine fin_append_congr_right (fun j => x j.rev) c
        (fun j => c ((finCongr (Eq.symm hE1)) j)) _ _ hE1 rfl ?_
      intro u h h'
      exact congrArg c (Fin.ext rfl)
    · -- Back `1 ⊗ d` neighbour (`negOnePow`-signed): the residual insertNth/
      -- Distribute the (constant-front) tmul over the pos/`τ` double sum, then
      -- align the pos-index arity via a val-preserving `finCongr` equivalence.
      congr 1
      simp only [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hE2' : m + termEntries ((m : ℤ) + q + 1) + 1
          = m + (-(↑m + (q + 1))).toNat + 1 := by rw [hE2]
      refine Fintype.sum_equiv (finCongr hE2') _ _ (fun x_1 => ?_)
      refine Finset.sum_congr rfl fun x_2 _ => ?_
      refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
      -- Reconcile the `negOnePow` coefficient (val-preserving pos cast).
      rw [show ((finCongr hE2' x_1 : Fin (m + (-(↑m + (q + 1))).toNat + 1)) : ℕ)
            = (x_1 : ℕ) from finCongr_apply_coe hE2' x_1]
      refine congrArg (fun f => MonoidAlgebra.single f (1 * (-1 : k) ^ (x_1 : ℕ))) ?_
      funext i
      refine fin_insertNth_append_congr_right x_1 (finCongr hE2' x_1) x_2 (fun j => x j.rev)
        c (fun j => c ((finCongr (Eq.symm hE2)) j)) _ _ hE2 ?_ ?_ ?_
      · exact (finCongr_apply_coe hE2' x_1).symm
      · simp only [finCongr_apply_coe]
      · intro u h h'
        exact congrArg c (Fin.ext (by simp only [finCongr_apply_coe]))

/-- **The chain identity, restricted to `p ≥ 0, q ≤ -1, p + q < 0`** (the
`phiPosNeg` branch of `diagonalφ`).

blueprint.tex `cup:tate` (proof, mixed degree formula). -/
theorem diagonalφ_chain_posNeg (p q : ℤ) (hp : 0 ≤ p) (hq : q ≤ -1)
    (hs : p + q < 0) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  by_cases hc : p + q = -1
  · by_cases hb : q = -1
    · exact diagonalφ_chain_posNeg_caseA k H p q hp hq hs hc hb
    · exact diagonalφ_chain_posNeg_caseB k H p q hp hq hs hc hb
  · by_cases hb : q = -1
    · -- Case C: vacuous (`0 ≤ p`, `q = -1`, `p + q < 0` force `p = 0`, so
      -- `p + q = -1`, contradicting the interior hypothesis `hc`).
      subst hb
      exact absurd (by omega : p + -1 = -1) hc
    · exact diagonalφ_chain_posNeg_caseD k H p q hp hq hs hc hb



omit [Group H] [Finite H] [DecidableEq H] in
/-- The leading face-drop of a reversed-`τ` front block appended onto `σ` is `σ`. -/
private lemma faceDrop_zero_append_rev (m : ℕ) (τ : Fin 1 → H) (σ : Fin (m + 1) → H) :
    faceDrop (0 : Fin (m + 1 + 1))
        (fun i => Fin.append (fun j' => τ (Fin.rev j')) σ
          (finCongr (termEntries_add_right_arity m 1) i))
      = σ := by
  funext l
  simp only [faceDrop, Fin.succAbove_zero]
  rw [show (finCongr (termEntries_add_right_arity m 1) l.succ) = Fin.natAdd 1 l from
      Fin.ext (by simp only [finCongr_apply_coe, Fin.val_succ, Fin.val_natAdd]; omega),
    Fin.append_right]

omit [Group H] [Finite H] [DecidableEq H] in
/-- An interior face-drop `j.succ` of a reversed-`τ` front block appended onto `σ` is the
face-drop `j` of `σ` behind the same front block. -/
private lemma faceDrop_succ_append_rev (n : ℕ) (τ : Fin 1 → H) (σ : Fin (n + 1 + 1) → H)
    (j : Fin (n + 1 + 1)) :
    faceDrop j.succ
        (fun i => Fin.append (fun j' => τ (Fin.rev j')) σ
          (finCongr (termEntries_add_right_arity (n + 1) 1) i))
      = (fun l : Fin (n + 1 + 1) => Fin.append (fun j' => τ (Fin.rev j'))
          (faceDrop (H := H) j σ)
          (finCongr (termEntries_add_right_arity n 1) l)) := by
  funext l
  simp only [faceDrop]
  refine Fin.cases ?_ (fun m => ?_) l
  · simp only [Fin.succ_succAbove_zero]
    rw [show (finCongr (termEntries_add_right_arity (n + 1) 1) (0 : Fin (n + 1 + 1 + 1)))
          = Fin.castAdd (n + 1 + 1) (0 : Fin 1) from
          Fin.ext (by simp only [finCongr_apply_coe, Fin.val_zero, Fin.val_castAdd]),
      show (finCongr (termEntries_add_right_arity n 1) (0 : Fin (n + 1 + 1)))
          = Fin.castAdd (n + 1) (0 : Fin 1) from
          Fin.ext (by simp only [finCongr_apply_coe, Fin.val_zero, Fin.val_castAdd]),
      Fin.append_left, Fin.append_left]
  · simp only [Fin.succ_succAbove_succ]
    rw [show (finCongr (termEntries_add_right_arity (n + 1) 1) (j.succAbove m).succ)
          = Fin.natAdd 1 (j.succAbove m) from
          Fin.ext (by simp only [finCongr_apply_coe, Fin.val_succ, Fin.val_natAdd]; omega),
      show (finCongr (termEntries_add_right_arity n 1) m.succ)
          = Fin.natAdd 1 m from
          Fin.ext (by simp only [finCongr_apply_coe, Fin.val_succ, Fin.val_natAdd]; omega),
      Fin.append_right, Fin.append_right]
    rfl

/-- Leading-vertex split of the back face-drop sum of `append (τ.rev) σ`: the face `0` is the
seam back block `σ`, each face `j.succ` is the face `j` of `σ` with the opposite sign. -/
private lemma termIso_inv_faceDropSum_append_rev (n : ℕ) (σ : Fin (n + 2) → H) (τ : Fin 1 → H) :
    (termIso k H ((n : ℤ) + 1)).inv.hom
      (∑ i : Fin (n + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
        MonoidAlgebra.single
          (faceDrop (H := H) i
            (fun j => Fin.append (fun j' => τ (Fin.rev j')) σ
              (finCongr (termEntries_add_right_arity (n + 1) 1) j))) (1 : k))
      = ((termIso k H ((n : ℤ) + 1)).inv.hom
          (MonoidAlgebra.single (fun j : Fin (n + 1 + 1) => σ ⟨(0 : ℕ) + j.val, by omega⟩)
            (1 : k)))
        + ∑ j : Fin (n + 1 + 1), (-(Int.negOnePow (j : ℤ) : k)) •
            (termIso k H ((n : ℤ) + 1)).inv.hom
              (MonoidAlgebra.single
                (fun l : Fin (n + 1 + 1) => Fin.append (fun j' => τ (Fin.rev j'))
                    (faceDrop (H := H) j σ)
                  (finCongr (termEntries_add_right_arity n 1) l)) (1 : k)) := by
  -- Leading-vertex face-drop of `append (τ.rev) σ` is the seam back block `σ`.
  have hz : faceDrop (0 : Fin (n + 1 + 1 + 1))
        (fun j => Fin.append (fun j' => τ (Fin.rev j')) σ
          (finCongr (termEntries_add_right_arity (n + 1) 1) j))
      = (fun l : Fin (n + 1 + 1) => σ ⟨(0 : ℕ) + l.val, by omega⟩) :=
    (faceDrop_zero_append_rev H (n + 1) τ σ).trans
      (funext fun l => congrArg σ (Fin.ext (by simp)))
  -- Sign shift `(-1)^{j+1} = -(-1)^j`.
  have hsign : ∀ j : Fin (n + 1 + 1),
      (Int.negOnePow ((j.succ : Fin (n + 1 + 1 + 1)) : ℤ) : k)
        = -(Int.negOnePow ((j : Fin (n + 1 + 1)) : ℤ) : k) := by
    intro j
    have h1 : ((j.succ : Fin (n + 1 + 1 + 1)) : ℤ)
        = ((j : Fin (n + 1 + 1)) : ℤ) + 1 := by simp
    rw [h1, Int.negOnePow_succ]; simp
  -- Split the face-drop `τ`-sum at the leading vertex (in the module `X_{n+1}`).
  rw [map_sum, Fin.sum_univ_succ]
  congr 1
  · -- `i = 0` term collapses to the seam back block `σ`.
    rw [hz]
    congr 1
    simp only [Fin.val_zero, Nat.cast_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul]
  · -- `i = j+1` terms match the LHS face-drop sum with opposite sign.
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hsign j, faceDrop_succ_append_rev H n τ σ j]
    rw [map_smul]

/-- **Alexander–Whitney combinatorial match for the `minusPlus` `p = -1`
boundary of `eq:cup-diag-chain`, on a domain basis single** (`p = -1`,
`q = n + 1`, so `p + q = n`, `p + q + 1 = n + 1`, domain `X_{n+1}`, single
`σ : Fin (n + 2) → H`).

This captures the genuine combinatorial content that remains once the three
composite expansions of the boundary have fired.  The three composites are the
reference templates proved in `CFT/Cup/DiagonalMinusPlusBoundary.lean`
(`phiMinusPlus_dcomp_conj_d_single`, `phiNonneg_comp_seamTensorOne_termIso_inv_single`,
`phiMinusPlus_comp_oneTensorD_termIso_inv_single`); that file imports this one, so
those lemmas cannot be cited here — this helper only *states* the residual
`Finset.sum` tensor identity between their right-hand sides:

* **LHS** — the positive Alexander–Whitney face-drop `τ`-sum over `Fin (n + 2)`
  (the RHS of `phiMinusPlus_dcomp_conj_d_single`);
* **RHS term 1** — the norm-seam front block
  (`∑_{h} single (fun _ => h) 1`) tensored with the `phiNonneg 0 (n+1)`-collapsed
  back block (the RHS of `phiNonneg_comp_seamTensorOne_termIso_inv_single` at
  `q = n + 1`);
* **RHS term 2**, scaled by `Int.negOnePow (-1) = -1` — the `τ`-sum whose back
  factor is a positive face-drop sum on the appended back block (the RHS of
  `phiMinusPlus_comp_oneTensorD_termIso_inv_single` at `q = n + 1`).

The identity is the shared-middle-vertex cancellation together with the seam
collapse of the `phiNonneg 0 q` front truncation.  It is the unit consumed by
the `p = -1` branch of `diagonalφ_chain_minusPlus` (cup-12-1-2-5-2-5-2), after
that branch's `reindexDiag`/`eqToHom` transport strip lines up the three terms.

blueprint.tex `cup:tate` (proof, mixed degree formula, `p = -1` boundary, AW
cancellation). -/
-- Long proof (63 lines, was 196), PORT_STANDARD rule 7.
-- * Is the length necessary? Mostly the three `set` statements: they spell out the LHS, the seam
--   tensor `C` and the common double sum `S` once, so the steps below can name them.
-- * A general lemma to extract, or a construction to fix? Extracted: the generic face-drop facts
--   `faceDrop_zero_append_rev` (also used by `diagonalφ_chain_negPos_corner_AW_match`) and
--   `faceDrop_succ_append_rev`, and the per-`τ` back split `termIso_inv_faceDropSum_append_rev`;
--   the RHS-term-2 expansion is now one `simp only` on the goal instead of restated `hT2`/`hb`.
-- * Suboptimal or circular? Not circular; strategy as blueprint.
theorem diagonalφ_chain_minusPlus_AW_match (n : ℕ) (σ : Fin (n + 2) → H) :
    (∑ i : Fin (n + 2), (Int.negOnePow (i : ℤ) : k) •
        ∑ τ : Fin 1 → H,
          ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
            ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
              (MonoidAlgebra.single
                (fun j => Fin.append (fun j' => τ (Fin.rev j')) (faceDrop (H := H) i σ)
                  (finCongr (termEntries_add_right_arity n 1) j)) (1 : k))))
      = (((termIso k H (-(1 : ℤ))).inv.hom
            (Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))
          ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
            (MonoidAlgebra.single (fun j : Fin (n + 1 + 1) => σ ⟨(0 : ℕ) + j.val, by omega⟩)
              (1 : k))))
        + (-1 : k) •
          (∑ τ : Fin 1 → H,
            ((termIso k H (-(1 : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
                (∑ i : Fin (n + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i
                      (fun j => Fin.append (fun j' => τ (Fin.rev j')) σ
                        (finCongr (termEntries_add_right_arity (n + 1) 1) j))) (1 : k)))) := by
  -- The genuine Alexander–Whitney cancellation reduces to an *exact* algebraic
  -- identity once the back `τ`-face-drop sum (`X_{q+1} = X_{n+2}`, a sum over
  -- `Fin (n+3)`) is split at its leading vertex `i = 0`:
  --   * the `i = 0` face-drop of `append (τ.rev) σ` collapses to the seam back
  --     block `σ` (the `phiNonneg 0 q` front-truncation term, RHS term 1);
  --   * every `i = j+1` face-drop equals `append (τ.rev) (faceDrop j σ)` with the
  --     opposite sign `(-1)^{j+1} = -(-1)^j`, cancelling the LHS positive
  --     face-drop `τ`-sum (shared middle-vertex cancellation).
  -- The `∑_h` seam front block of RHS term1 is the image of the `∑_τ` front block
  -- under `(Fin 1 → H) ≃ H`.
  -- Name the two recurring images (front factor and back factor).
  set L := (∑ i : Fin (n + 2), (Int.negOnePow (i : ℤ) : k) •
        ∑ τ : Fin 1 → H,
          ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
            ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
              (MonoidAlgebra.single
                (fun j => Fin.append (fun j' => τ (Fin.rev j')) (faceDrop (H := H) i σ)
                  (finCongr (termEntries_add_right_arity n 1) j)) (1 : k)))) with hL
  set C := ∑ τ : Fin 1 → H,
      ((termIso k H (-(1 : ℤ))).inv.hom
          (MonoidAlgebra.single
            (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
        ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
          (MonoidAlgebra.single (fun j : Fin (n + 1 + 1) => σ ⟨(0 : ℕ) + j.val, by omega⟩)
            (1 : k))) with hC
  -- The canonical common double sum `S = ∑_τ ∑_i (-1)^i • (front ⊗ back)`.
  set S := ∑ τ : Fin 1 → H, ∑ i : Fin (n + 1 + 1),
      (Int.negOnePow (i : ℤ) : k) •
        (((termIso k H (-(1 : ℤ))).inv.hom
            (MonoidAlgebra.single
              (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
          ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
            (MonoidAlgebra.single
              (fun j => Fin.append (fun j' => τ (Fin.rev j')) (faceDrop (H := H) i σ)
                (finCongr (termEntries_add_right_arity n 1) j)) (1 : k)))) with hS
  -- The per-`τ` back-factor split (leading-vertex Alexander–Whitney identity).
  have key := termIso_inv_faceDropSum_append_rev k H n σ
  -- `L` is the double sum `S` with the `∑_τ`/`∑_i` order swapped.
  have hLS : L = S := by
    rw [hL, hS]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
  -- RHS term 1 equals the common tensor `C` (front `∑_h` reindexes to `∑_τ`).
  have hT1 :
      (((termIso k H (-(1 : ℤ))).inv.hom
            (Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))
          ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
            (MonoidAlgebra.single (fun j : Fin (n + 1 + 1) => σ ⟨(0 : ℕ) + j.val, by omega⟩)
              (1 : k)))) = C := by
    rw [hC, map_sum, TensorProduct.sum_tmul]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) H) _ _ (fun τ => ?_)).symm
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
    refine congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_)
    funext j
    exact congrArg τ (Subsingleton.elim _ _)
  -- RHS term 2 is `-(C - S)`: expand the back sum with `key`, distribute, re-fold `C` and `S`.
  rw [hLS, hT1]
  simp only [key, TensorProduct.tmul_add, TensorProduct.tmul_neg, TensorProduct.tmul_sum,
    TensorProduct.tmul_smul, neg_smul, one_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← hC]
  abel

/-- **RHS term-1 (norm-seam) leg transport for the `minusPlus` `p = -1`
boundary, on a domain basis single** (`p = -1`, `q = n + 1`).

Discharges the `reindexDiag`/`eqToHom` transport strip of the *norm-seam* leg
`(X.d 0 (-1) ⊗ 𝟙) ∘ reindexDiag(phiNonneg 0 (n+1)) ∘ eqToHom` of
`diagonalφ_chain_minusPlus`'s `p = -1` branch, evaluated on the domain single
`termIso (-1+(↑n+1)+1) .inv (single c 1)`, reducing it to the Alexander–Whitney
term-1 form: the `H`-norm seam front block tensored with the `phiNonneg 0 (n+1)`
collapsed back block `fun j => c ⟨0+j, …⟩`.  This is the exact right-hand side of
the (downstream, uncitable) `phiNonneg_comp_seamTensorOne_termIso_inv_single`,
reproduced inline here from `phiNonneg_hom_termIso_inv_single` + `termIso_d_seam`
plus the transport strip (`eqToHom_termIso_inv_single'`,
`reindexDiag_phiNonneg_termIso_inv_single`).

blueprint.tex `cup:tate` (proof, mixed degree formula, `p = -1` boundary, term1 leg). -/
lemma diagonalφ_chain_minusPlus_term1_single (n : ℕ)
    (c : Fin (termEntries (-1 + ((n : ℤ) + 1) + 1)) → H) :
    (MonoidalCategory.tensorHom ((X).d (-1 + 1) (-1)) (𝟙 ((X).X ((n : ℤ) + 1)))).hom
        ((reindexDiag k H
            (show (-1 + 1) + ((n : ℤ) + 1) = ↑(((-1 : ℤ) + 1).toNat + ((n : ℤ) + 1).toNat)
              by push_cast; norm_num)
            (show (↑(((-1 : ℤ) + 1).toNat) : ℤ) = -1 + 1 by norm_num)
            (show (↑(((n : ℤ) + 1).toNat) : ℤ) = (n : ℤ) + 1 by norm_num)
            (phiNonneg k H ((-1 : ℤ) + 1).toNat ((n : ℤ) + 1).toNat)).hom
          ((eqToHom (show (X).X (-1 + ((n : ℤ) + 1) + 1) = (X).X ((-1 + 1) + ((n : ℤ) + 1))
              by rw [show (-1 + ((n : ℤ) + 1) + 1 : ℤ) = (-1 + 1) + ((n : ℤ) + 1)
                by ring])).hom
            ((termIso k H (-1 + ((n : ℤ) + 1) + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = (((termIso k H (-(1 : ℤ))).inv.hom
            (Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))
          ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
            (MonoidAlgebra.single (fun j : Fin (n + 1 + 1) => c ⟨(0 : ℕ) + j.val, by
              have : termEntries (-1 + ((n : ℤ) + 1) + 1) = n + 1 + 1 := by
                rw [show (-1 + ((n : ℤ) + 1) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ)
                  by push_cast; ring, termEntries_ofNat]
              omega⟩) (1 : k)))) := by
  -- The transport strip reduces to the clean norm-seam composite; the two legs
  -- (front `H`-norm seam via `termIso_d_seam`, back `phiNonneg` block) are
  -- discharged by the reusable transport-strip helper
  -- `reindexDiag_phiNonneg_seamTensorOne_termIso_inv_single` (CFT/Cup/Diagonal.lean).
  exact reindexDiag_phiNonneg_seamTensorOne_termIso_inv_single k H ((n : ℤ) + 1).toNat
    ((-1 + 1 : ℤ) + ((n : ℤ) + 1)) (-1 + 1 : ℤ) ((n : ℤ) + 1)
    (-1 + ((n : ℤ) + 1) + 1)
    (by omega) (by omega) (by omega) (by ring) c


/-- **Block-wise `Fin.append` value congruence.**  Two `Fin.append`s with the
same left-block arity and index value agree whenever their left blocks and right
blocks agree on equal-value indices.  Used to reconcile the free-core term2
second-factor key with the collapsed goal key (`c` vs `c ∘ Fin.cast`, arity
`finCongr`s) in `diagonalφ_minusPlus_interior_faceSum`. -/
private lemma cup_append_val_congr {G : Type*} {a b a' b' : ℕ}
    (f : Fin a → G) (g : Fin b → G) (f' : Fin a' → G) (g' : Fin b' → G)
    (haa : a = a') (hbb : b = b')
    (hf : ∀ (i : Fin a) (i' : Fin a'), (i : ℕ) = (i' : ℕ) → f i = f' i')
    (hg : ∀ (i : Fin b) (i' : Fin b'), (i : ℕ) = (i' : ℕ) → g i = g' i')
    (w : Fin (a + b)) (w' : Fin (a' + b')) (hw : (w : ℕ) = (w' : ℕ)) :
    Fin.append f g w = Fin.append f' g' w' := by
  subst haa hbb
  obtain rfl : w = w' := Fin.ext hw
  refine Fin.addCases (fun i => ?_) (fun i => ?_) w
  · rw [Fin.append_left, Fin.append_left]; exact hf _ _ rfl
  · rw [Fin.append_right, Fin.append_right]; exact hg _ _ rfl

/-- **Interior `minusPlus` face-sum tensor identity, `p ≤ -2` branch (transport
layer).**  Mirror of `diagonalφ_chain_pos_faceSum` on the `X`-object bases: the
LHS is the `d ∘ φ` composite output `phiMinusPlus_comp_d_termIso_inv_single`
(with `Q = N + 2`) and the two RHS legs are the neighbour composite outputs
`phiMinusPlus_comp_dTensorOne_termIso_inv_single` (`p = P+1, q = N`) and
`phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single` (`p = P+1, q = N+1`),
both transported into the LHS ambient second-factor degree `↑P + ↑(N+2)` by the
`eqToHom` on the second tensor factor (the two neighbour spellings
`↑(P+1) + ↑(N+1)` are propositionally but not definitionally equal to it).

Proved by transporting through the injective isomorphism
`(tensorIso (termIso (-(N+2))) (termIso (P+N+2)) ≪≫ ofMulActionTensorIso).hom` to
the free permutation modules and closing with the pure combinatorial core
`diagonalφ_minusPlus_interior_faceSum_free`.

blueprint.tex `cup:tate` (proof, mixed degree formula, p ≤ -2 interior AW
residual, transport). -/
-- Long proof (157 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: transport layer over the injective codomain iso, closed by
--   `diagonalφ_minusPlus_interior_faceSum_free`.
-- * A general lemma to extract, or a construction to fix? Extraction already done: the free
--   identity is a separate lemma; what remains is degree abbreviations and the four collapse steps.
-- * Suboptimal or circular? Not circular.
lemma diagonalφ_minusPlus_interior_faceSum (P N : ℕ) (c : Fin (P + 2) → H)
    (ε : k) (hε : ε = (-1 : k) ^ (N + 2)) :
    (∑ i : Fin (P + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
        ∑ τ : Fin (N + 2) → H,
          ((termIso k H (-(((N + 2 : ℕ)) : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity (N + 2) (by omega)) j))
                  (1 : k)))
            ⊗ₜ[k] ((termIso k H ((P : ℤ) + ((N + 2 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single (fun j => Fin.append (fun l => τ (Fin.rev l))
                  (faceDrop (H := H) i c)
                  (finCongr (termEntries_add_right_arity P (N + 2)) j)) (1 : k))))
      = (MonoidalCategory.tensorHom (𝟙 ((X).X (-(((N + 2 : ℕ)) : ℤ))))
            (eqToHom (show (X).X (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))
                = (X).X ((P : ℤ) + ((N + 2 : ℕ) : ℤ)) by congr 1; push_cast; ring))).hom
          (∑ τ : Fin (N + 1) → H,
            ((termIso k H (-(((N + 2 : ℕ)) : ℤ))).inv.hom
                (∑ i : Fin (N + 1 + 1), ∑ t : H,
                  MonoidAlgebra.single
                    (Fin.insertNth i t
                      (fun j => τ (finCongr (termEntries_neg_arity (N + 1) (by omega)) j)))
                    ((1 : k) * (-1 : k) ^ (i : ℕ))))
              ⊗ₜ[k] ((termIso k H (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single (fun i => Fin.append (fun j => τ (Fin.rev j))
                    (fun i => c (Fin.cast (show termEntries ((P + 1 : ℕ) : ℤ) = P + 2
                        by rw [termEntries_ofNat]) i))
                    (finCongr (termEntries_add_right_arity (P + 1) (N + 1)) i)) (1 : k))))
        + ε • (MonoidalCategory.tensorHom (𝟙 ((X).X (-(((N + 2 : ℕ)) : ℤ))))
            (eqToHom (show (X).X (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))
                = (X).X ((P : ℤ) + ((N + 2 : ℕ) : ℤ)) by congr 1; push_cast; ring))).hom
          (∑ τ : Fin (N + 1 + 1) → H,
            ((termIso k H (-(((N + 2 : ℕ)) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity (N + 2) (by omega)) j))
                    (1 : k)))
              ⊗ₜ[k] ((termIso k H (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))).inv.hom
                (∑ i : Fin ((P + 1) + (N + 1) + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (fun l : Fin (termEntries (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))) =>
                      faceDrop (H := H) i
                        (fun j => Fin.append (fun j' => τ (Fin.rev j'))
                          (fun i => c (Fin.cast (show termEntries ((P + 1 : ℕ) : ℤ) = P + 2
                              by rw [termEntries_ofNat]) i))
                          (finCongr (termEntries_add_right_arity (P + 1) (N + 1 + 1)) j))
                        (Fin.cast (show termEntries (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))
                            = (P + 1) + (N + 1) + 1
                            by rw [termEntries_add_right_arity]; omega) l))
                    (1 : k)))) := by
  -- Transport layer: apply the injective iso
  -- `(tensorIso (termIso (-(N+2))) (termIso (P+(N+2))) ≪≫ ofMulActionTensorIso).hom`
  -- to both sides, collapse each `termIso.inv single ⊗ termIso.inv single` to a
  -- product `single`, and close with `diagonalφ_minusPlus_interior_faceSum_free`.
  -- Degree abbreviations matching the statement's spellings.
  have hCB : (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ)) = ((P : ℤ) + ((N + 2 : ℕ) : ℤ)) := by
    push_cast; ring
  have hdegX : (X).X (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))
      = (X).X ((P : ℤ) + ((N + 2 : ℕ) : ℤ)) := by rw [hCB]
  -- Injectivity of the codomain identification.
  have hinj : Function.Injective
      ((tensorIso (termIso k H (-(((N + 2 : ℕ)) : ℤ)))
            (termIso k H ((P : ℤ) + ((N + 2 : ℕ) : ℤ)))
          ≪≫ ofMulActionTensorIso k H (Fin (termEntries (-(((N + 2 : ℕ)) : ℤ))) → H)
              (Fin (termEntries ((P : ℤ) + ((N + 2 : ℕ) : ℤ))) → H)).hom.hom) := by
    intro a b hab
    have := congrArg (tensorIso (termIso k H (-(((N + 2 : ℕ)) : ℤ)))
            (termIso k H ((P : ℤ) + ((N + 2 : ℕ) : ℤ)))
          ≪≫ ofMulActionTensorIso k H (Fin (termEntries (-(((N + 2 : ℕ)) : ℤ))) → H)
              (Fin (termEntries ((P : ℤ) + ((N + 2 : ℕ) : ℤ))) → H)).inv.hom hab
    rwa [Rep.inv_hom_apply, Rep.inv_hom_apply] at this
  -- Collapse helper: iso applied to two `termIso.inv`-singles is a product single.
  have hcol : ∀ (u : Fin (termEntries (-(((N + 2 : ℕ)) : ℤ))) → H)
      (v : Fin (termEntries ((P : ℤ) + ((N + 2 : ℕ) : ℤ))) → H) (r s : k),
      (tensorIso (termIso k H (-(((N + 2 : ℕ)) : ℤ)))
            (termIso k H ((P : ℤ) + ((N + 2 : ℕ) : ℤ)))
          ≪≫ ofMulActionTensorIso k H (Fin (termEntries (-(((N + 2 : ℕ)) : ℤ))) → H)
              (Fin (termEntries ((P : ℤ) + ((N + 2 : ℕ) : ℤ))) → H)).hom.hom
        ((termIso k H (-(((N + 2 : ℕ)) : ℤ))).inv.hom (MonoidAlgebra.single u r) ⊗ₜ[k]
          (termIso k H ((P : ℤ) + ((N + 2 : ℕ) : ℤ))).inv.hom (MonoidAlgebra.single v s))
      = MonoidAlgebra.single (u, v) (r * s) := by
    intro u v r s
    rw [Iso.trans_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      tensorIso_hom, Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
    rw [Rep.hom_inv_apply, Rep.hom_inv_apply, ofMulActionTensorIso_hom_single]
  -- Strip a second-factor `eqToHom` transport into a `Fin.cast` reindex.
  have hstrip : ∀ (d d' : ℤ) (hdd : d = d') (hX : (X).X d = (X).X d')
      (w : Fin (termEntries d) → H) (s : k),
      (eqToHom hX).hom ((termIso k H d).inv.hom (MonoidAlgebra.single w s))
        = (termIso k H d').inv.hom
            (MonoidAlgebra.single (fun i => w (Fin.cast (by rw [hdd]) i)) s) := by
    intro d d' hdd hX w s
    subst hdd
    simp
  -- Combined collapse for the two RHS neighbour legs (with the `eqToHom` transport).
  have hcolR : ∀ (u : Fin (termEntries (-(((N + 2 : ℕ)) : ℤ))) → H)
      (w : Fin (termEntries (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))) → H) (r s : k),
      (tensorIso (termIso k H (-(((N + 2 : ℕ)) : ℤ)))
            (termIso k H ((P : ℤ) + ((N + 2 : ℕ) : ℤ)))
          ≪≫ ofMulActionTensorIso k H (Fin (termEntries (-(((N + 2 : ℕ)) : ℤ))) → H)
              (Fin (termEntries ((P : ℤ) + ((N + 2 : ℕ) : ℤ))) → H)).hom.hom
        ((MonoidalCategory.tensorHom (𝟙 ((X).X (-(((N + 2 : ℕ)) : ℤ)))) (eqToHom hdegX)).hom
          ((termIso k H (-(((N + 2 : ℕ)) : ℤ))).inv.hom (MonoidAlgebra.single u r) ⊗ₜ[k]
            (termIso k H (((P + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single w s)))
      = MonoidAlgebra.single (u, fun i => w (Fin.cast (by rw [hCB]) i)) (r * s) := by
    intro u w r s
    rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
      hstrip _ _ hCB hdegX, Rep.hom_id, Representation.IntertwiningMap.id_apply, hcol]
  apply hinj
  simp only [map_add, map_smul, map_sum, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, hcol, hcolR]
  -- Machine-checked transport is complete: injectivity + distribution + the
  -- `termIso`/`ofMulActionTensorIso` collapse have reduced both sides to explicit
  -- product-`MonoidAlgebra.single` sums.  What remains is the pure index-relabel bridge
  -- to the free-module combinatorial core `diagonalφ_minusPlus_interior_faceSum_free`.
  --
  -- Structural bridge: transport the free-module identity `key` across the product
  -- index equivalence `E` (reindex each of the two tensor factors by the arity
  -- `finCongr`s) via the linear equivalence `Finsupp.domLCongr E`.  Distributing
  -- `domLCongr E` through the sums/smuls (`map_add`/`map_sum`/`map_smul`) and
  -- `MonoidAlgebra.single`s (`domLCongr_single`) turns `key` into `himg`, whose LHS is
  -- (defeq to) the collapsed goal LHS once the `negOnePow` coefficient is rewritten
  -- to `(-1)^·` form.  The two RHS families then reduce to pure `Fin`-relabel
  -- key-congruences (insertNth/append/faceDrop commuting with the arity `finCongr`s),
  -- deferred to the two per-family children.
  have key := diagonalφ_minusPlus_interior_faceSum_free (k := k) (H := H) P N c ε hε
  -- BUMP (B.1): `key` is a genuine `Finsupp` identity; cross into the `k[·]` carrier with
  -- `coeffLinearEquiv.symm` before the product reindex.
  have himg := congrArg
    ((MonoidAlgebra.coeffLinearEquiv k).symm.trans
      (MonoidAlgebra.mapDomainLinearEquiv k k (Equiv.prodCongr
        (Equiv.arrowCongr (finCongr (termEntries_neg_arity (N + 2) (by omega))).symm
          (Equiv.refl H))
        (Equiv.arrowCongr (finCongr (termEntries_add_right_arity P (N + 2))).symm
          (Equiv.refl H)))))
    key
  simp only [map_add, map_smul, map_sum, LinearEquiv.trans_apply,
    MonoidAlgebra.coeffLinearEquiv_symm_apply, MonoidAlgebra.ofCoeff_single,
    MonoidAlgebra.mapDomainLinearEquiv_single, Equiv.prodCongr_apply] at himg
  -- Normalise the `negOnePow` coefficients on both sides to `(-1)^·` form.
  simp only [Int.cast_negOnePow_natCast]
  refine Eq.trans himg ?_
  refine congr_arg₂ (· + ·) ?_ (congr_arg (ε • ·) ?_)
  · -- term1 family: reduce summand-wise to two pure `Fin`-relabel key-congruences,
    -- one per tensor factor.  The coefficient normalisation `1 * (-1)^P' = (-1)^P'`
    -- (`one_mul`) and the `Prod`/`MonoidAlgebra.single` splitting are machine-checked here;
    -- the two remaining `Fin`-index identities are deferred to the two children.
    refine Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun P' _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    rw [one_mul]
    simp only [Prod.map_apply]
    refine congr_arg₂ MonoidAlgebra.single (Prod.ext ?_ ?_) rfl
    · -- first tensor factor: `insertNth` commuting with the arity `finCongr` reindex
      -- `(P'.insertNth σ τ') ∘ finCongr = P'.insertNth σ (τ' ∘ finCongr)`.
      -- Both the outer arity relabel `Fin.cast (termEntries_neg_arity (N+2))` and the
      -- inner one for `(N+1)` are `Fin.cast`s between definitionally-equal arities, so
      -- `Fin.insertNth` commutes with them up to `rfl` (values are preserved and the
      -- domains coincide at default transparency).
      funext b
      simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, finCongr_apply]
      rfl
    · -- second tensor factor: `Fin.append`/`finCongr`/`Fin.cast` reconciliation
      -- (with `c` vs `c ∘ Fin.cast`) on the `(P+N+2)`-degree factor.
      funext i
      simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp,
        id_eq, finCongr_apply]
      refine cup_append_val_congr _ _ _ _ rfl rfl (fun a a' haa => ?_) (fun a a' haa => ?_)
        _ _ ?_
      · -- Left block `τ'.rev`: same value.
        have : a = a' := Fin.ext haa
        rw [this]
      · -- Right block: `c` vs `c ∘ Fin.cast`, equal on equal-value indices.
        congr 1
        exact Fin.ext (by simpa using haa)
      · -- Index values agree (arity `finCongr`s/`Fin.cast` preserve `Fin.val`).
        simp only [Fin.val_cast]
  · -- term2 family: `faceDrop`/`succAbove` commuting with the arity `finCongr`s.
    -- Outer `τ`-sum is unchanged; reindex the inner face-position sum across the
    -- arity equivalence `(N+1+1)+(P+1)+1 = (P+1)+(N+1)+1+1`, then match the
    -- product `MonoidAlgebra.single`s factor by factor.
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv
      (finCongr (show (N + 1 + 1) + (P + 1) + 1 = (P + 1) + (N + 1) + 1 + 1 by omega)) _ _
      fun i' => ?_
    refine congr_arg₂ MonoidAlgebra.single (Prod.ext ?_ ?_) ?_
    · -- First (negative-degree) factor: identical `x ∘ finCongr` reindex.
      funext j
      simp only [Prod.map_fst, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl,
        Function.comp, id_eq]
    · -- Second factor: `append`/`faceDrop`/`succAbove` reindex bridge.
      funext a
      simp only [Prod.map_snd, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl,
        Function.comp, id_eq, faceDrop, finCongr_apply]
      refine cup_append_val_congr _ _ _ _ rfl rfl (fun i i' hii => ?_) (fun i i' hii => ?_)
        _ _ ?_
      · -- Left block `τ.rev`: same value.
        have : i = i' := Fin.ext hii
        rw [this]
      · -- Right block: `c` vs `c ∘ Fin.cast`, equal on equal-value indices.
        congr 1
        exact Fin.ext (by simpa using hii)
      · -- Index values agree: the two `succAbove` face maps have equal position
        -- and argument values (arity `finCongr`s/`Fin.cast` preserve `Fin.val`).
        simp only [Fin.val_cast, val_succAbove_eq]
    · -- Coefficient normalisation `(-1)^i' = 1 * (-1)^i'`.
      simp only [finCongr_apply, Fin.val_cast, one_mul]

/-- **Sign sub-step of the interior AW term2 reconciliation.**  In the post-triple-
`subst` goal of `diagonalφ_minusPlus_interior_awSum_afterLHS` (`p = -(↑m+2)`,
`q = ↑(P+(m+2))`), the RHS term2 (`1⊗∂`) leg carries the coefficient
`Int.negOnePow (-(↑m+2))` (cast to `k`), while the target `faceSum` term carries
the sign `ε = (-1 : k)^(m+2)`.  This bridges the two: it is piece (b) of the
term2 frame-push+sign helper requested by task
`cup-12-1-2-5-3-3-1-2-2-1-3-1-3`, factored out as a standalone reusable identity
for the assembler `cup-…-3-1-4`.  Proved via `Int.negOnePow_neg` +
`Int.cast_negOnePow_natCast` (the pattern used inline at
`termIso_conj_d_negSucc_single`, DiagonalChain.lean:529).

blueprint.tex `cup:tate` (proof, mixed degree formula, p ≤ -2 interior AW
residual, RHS 1⊗∂ leg sign). -/
lemma cast_negOnePow_neg_natCast_add_two (m : ℕ) :
    (Int.negOnePow (-((m : ℤ) + 2)) : k) = (-1 : k) ^ (m + 2) := by
  rw [Int.negOnePow_neg, show ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
    Int.cast_negOnePow_natCast]

/-- **General codomain-transport for a `termIso.inv` applied to an arbitrary
finsupp.**  For ℤ-degrees `a = b`, the `eqToHom : X_a ≅ X_b` codomain relabel is
absorbed into `termIso b`, relabelling every basis tuple by `Fin.cast`.  This is
the arbitrary-finsupp generalisation of `eqToHom_termIso_inv_single'` (single,
coeff `1`); used in the RHS term1 frame push where the first tensor factor is a
τ/face double sum rather than a single basis element.  Proved by `subst`.

blueprint.tex `cup:tate` (proof, mixed degree formula, transport bookkeeping). -/
lemma eqToHom_termIso_inv_apply (a b : ℤ) (h : a = b)
    (y : MonoidAlgebra k (Fin (termEntries a) → H)) :
    (eqToHom (show (X).X a = (X).X b by rw [h])).hom ((termIso k H a).inv.hom y)
      = (termIso k H b).inv.hom
          (MonoidAlgebra.mapDomain
            (fun c => c ∘ Fin.cast (by rw [h] : termEntries b = termEntries a)) y) := by
  subst h
  simp only [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply, Fin.cast_refl,
      Function.comp_id]
  exact congrArg (Rep.Hom.hom (termIso k H a).inv) (ma_mapDomain_id _).symm

omit [Finite H] [DecidableEq H] in
/-- **Frame-combination for the RHS term1 leg.**  Collapses the composite of the
outer codomain frame `eqToHom ⊗ eqToHom` and the inner transport frame
`eqToHom ⊗ 𝟙` (produced by `phiMinusPlus_comp_dTensorOne_termIso_inv_single_subQ`)
into a single `eqToHom ⊗ eqToHom` frame: on the first factor the two `eqToHom`s
compose to one, and on the second `𝟙 ≫ eqToHom = eqToHom`.  Proved by `subst`
(mirrors `dTensorOne_eqToHom_tensor_comp`); reduces the nested-frame RHS term1
leg to the single-frame shape handled like `..._lhsFramePush`.

blueprint.tex `cup:tate` (proof, mixed degree formula, transport bookkeeping). -/
lemma eqToHom_frame_combine_apply (a0 a1 b1 a2 b2 : ℤ)
    (h01 : a0 = a1) (h1b : a1 = b1) (h2 : a2 = b2)
    (z : ((X).X a0 ⊗ (X).X a2 : Rep k H)) :
    (MonoidalCategory.tensorHom (eqToHom (show (X).X a1 = (X).X b1 by rw [h1b]))
          (eqToHom (show (X).X a2 = (X).X b2 by rw [h2]))).hom
        ((MonoidalCategory.tensorHom (eqToHom (show (X).X a0 = (X).X a1 by rw [h01]))
          (𝟙 ((X).X a2))).hom z)
      = (MonoidalCategory.tensorHom (eqToHom (show (X).X a0 = (X).X b1 by rw [h01, h1b]))
          (eqToHom (show (X).X a2 = (X).X b2 by rw [h2]))).hom z := by
  subst h01 h1b h2
  simp

omit [Finite H] [DecidableEq H] in
/-- **Frame-combination for the RHS term2 leg (mirror of
`eqToHom_frame_combine_apply`).**  Collapses the composite of the outer codomain
frame `eqToHom ⊗ eqToHom` and the inner transport frame `𝟙 ⊗ eqToHom` (produced
by `phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single_subQ`) into a single
`eqToHom ⊗ eqToHom` frame: on the first factor `𝟙 ≫ eqToHom = eqToHom`, on the
second the two `eqToHom`s compose to one.  Proved by `subst`.

blueprint.tex `cup:tate` (proof, mixed degree formula, transport bookkeeping). -/
lemma eqToHom_frame_combine_apply' (a1 b1 a0 a2 b2 : ℤ)
    (h1b : a1 = b1) (h02 : a0 = a2) (h2 : a2 = b2)
    (z : ((X).X a1 ⊗ (X).X a0 : Rep k H)) :
    (MonoidalCategory.tensorHom (eqToHom (show (X).X a1 = (X).X b1 by rw [h1b]))
          (eqToHom (show (X).X a2 = (X).X b2 by rw [h2]))).hom
        ((MonoidalCategory.tensorHom (𝟙 ((X).X a1))
          (eqToHom (show (X).X a0 = (X).X a2 by rw [h02]))).hom z)
      = (MonoidalCategory.tensorHom (eqToHom (show (X).X a1 = (X).X b1 by rw [h1b]))
          (eqToHom (show (X).X a0 = (X).X b2 by rw [h02, h2]))).hom z := by
  subst h1b h02 h2
  simp

/-- **`mapDomain` of a scaled basis element.**  `mapDomain g (c • single a 1)
= single (g a) c`.  Stated over an abstract domain point `a` so that it is
type-correct at every transparency level; consumed in term position
(`Eq.trans`/`refine`) inside `..._term2LegFramePush` to relabel the LHS face
tuple, whose `Fin.append` spelling is only type-correct at `default`
transparency (so an ordinary `rw [MonoidAlgebra.mapDomain_smul, …]` trips rw's
`instances` type-correctness gate).

blueprint.tex `cup:tate` (proof, mixed degree formula, transport bookkeeping). -/
lemma mapDomain_smul_single_one {α β : Type*} (g : α → β) (a : α) (c : k) :
    MonoidAlgebra.mapDomain g (c • MonoidAlgebra.single a (1 : k)) = MonoidAlgebra.single
        (g a) c := by
  rw [MonoidAlgebra.mapDomain_smul, MonoidAlgebra.mapDomain_single, MonoidAlgebra.smul_single,
      smul_eq_mul,
    mul_one]

/-- **LHS-leg frame push for the `p ≤ -2` interior AW step-4 reconciliation.**
After the triple `subst` preamble of `diagonalφ_minusPlus_interior_awSum_afterLHS`
(`p = -(↑m+2)`, `q = ↑Q`, `Q = P + (m+2)`, all bare `ℕ`), the LHS `d∘φ` face/τ
double sum sits inside the outer `(eqToHom ⊗ₘ eqToHom)` codomain frame
`X_{-↑(- -(↑m+2)).toNat} ⊗ X_{↑(…).toNat + ↑(…).toNat} → X_p ⊗ X_q`.  This lemma
pushes that frame leg-by-leg through each `termIso.inv (single …)` (via
`eqToHom_termIso_inv_single'`, after distributing over `∑`/`•`/`⊗ₜ` with
`map_sum`/`map_smul`/`Rep.hom_tensorHom`/`IntertwiningMap.tensor_apply`) and
collapses the buried `.toNat` type-index arities to the clean `P`/`(N+2)`
spellings, landing exactly on the LHS sum of
`diagonalφ_minusPlus_interior_faceSum k H P m (fun i => c (Fin.cast _ i))`.

The two summation-index reindexings (outer face index `Fin ((…).toNat+1+1) ≃
Fin (P+1+1)` and inner `τ`-tuple `Fin ((…).toNat) → H ≃ Fin (m+2) → H`) are
discharged by `Fintype.sum_equiv`; the two per-tensor-factor `Fin`-relabel
identities mirror the `faceSum` transport (`cup_append_val_congr`).

blueprint.tex `cup:tate` (proof, mixed degree formula, p ≤ -2 interior AW
residual, LHS leg). -/
lemma diagonalφ_minusPlus_interior_awSum_afterLHS_lhsFramePush (P m : ℕ)
    (c : Fin (termEntries (-((m : ℤ) + 2) + ↑(P + (m + 2)) + 1)) → H) :
    (MonoidalCategory.tensorHom
          (eqToHom (by congr 1 :
            (X).X (-(((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ)) = (X).X (-((m : ℤ) + 2))))
          (eqToHom (by congr 1; omega :
            (X).X ((((-((m : ℤ) + 2) + ↑(P + (m + 2))).toNat : ℕ) : ℤ)
                + (((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ)) = (X).X (↑(P + (m + 2)))))).hom
        (∑ i : Fin ((-((m : ℤ) + 2) + ↑(P + (m + 2))).toNat + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
          ∑ τ : Fin (-(-((m : ℤ) + 2))).toNat → H,
            ((termIso k H (-(((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity (-(-((m : ℤ) + 2))).toNat
                    (by omega)) j)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((((-((m : ℤ) + 2) + ↑(P + (m + 2))).toNat : ℕ) : ℤ)
                    + (((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single (fun j => Fin.append (fun l => τ (Fin.rev l))
                    (faceDrop (H := H) i
                      (fun i : Fin (termEntries
                          (((-((m : ℤ) + 2) + ↑(P + (m + 2))).toNat + 1 : ℕ) : ℤ)) =>
                        c (Fin.cast (by congr 1; omega) i)))
                    (finCongr (termEntries_add_right_arity (-((m : ℤ) + 2) + ↑(P + (m + 2))).toNat
                      (-(-((m : ℤ) + 2))).toNat) j))
                  (1 : k))))
      = (∑ i : Fin (P + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
          ∑ τ : Fin (m + 2) → H,
            ((termIso k H (-(((m + 2 : ℕ)) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity (m + 2) (by omega)) j)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((P : ℤ) + ((m + 2 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single (fun j => Fin.append (fun l => τ (Fin.rev l))
                    (faceDrop (H := H) i
                      (fun i : Fin (P + 2) => c (Fin.cast (by rw [show
                        (-((m : ℤ) + 2) + ↑(P + (m + 2)) + 1) = ((P + 1 : ℕ) : ℤ) by
                          push_cast; ring,
                        termEntries_ofNat]) i)))
                    (finCongr (termEntries_add_right_arity P (m + 2)) j))
                  (1 : k)))) := by
  have ha : (-(-((m : ℤ) + 2))).toNat = m + 2 := by omega
  have hAB : (-((m : ℤ) + 2) + ↑(P + (m + 2))).toNat + 1 + 1 = P + 1 + 1 := by omega
  rw [map_sum]
  refine Fintype.sum_equiv (finCongr hAB) _ _ (fun i => ?_)
  rw [map_smul, map_sum]
  refine congrArg₂ (· • ·) ?_ ?_
  · congr 1
  · refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr ha) (Equiv.refl H)) _ _ (fun τ => ?_)
    rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
      eqToHom_termIso_inv_single', eqToHom_termIso_inv_single']
    · refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
      · congr 1
      · -- Name the codomain at the goal's own `↑(P + (m + 2))` degree and the `single`
        -- explicitly: the RHS `↑P + ↑(m + 2)` spelling then unifies at once, where
        -- `congrArg` at that spelling followed by `congr 1` spent ~38 s in `isDefEq`.
        refine congrArg (⇑(Rep.Hom.hom (termIso k H (↑(P + (m + 2)))).inv)) ?_
        refine congrArg (fun f => MonoidAlgebra.single f (1 : k)) ?_
        funext x
        refine cup_append_val_congr _ _ _ _ ha (by omega)
          (fun a a' haa => ?_) (fun a a' haa => ?_) _ _ ?_
        · simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp,
            id_eq]
          refine congrArg τ (Fin.ext ?_)
          simp only [finCongr_symm, finCongr_apply, Fin.val_rev, Fin.val_cast]
          omega
        · simp only [faceDrop]
          refine congrArg c (Fin.ext ?_)
          simp only [Fin.val_cast, val_succAbove_eq, finCongr_apply]
          split_ifs <;> omega
        · simp only [Fin.val_cast, finCongr_apply]
    · omega
    · omega

/-- **RHS term2-leg (`1⊗∂`) frame push + sign for the `p ≤ -2` interior AW
step-4 reconciliation.**  Sibling of
`diagonalφ_minusPlus_interior_awSum_afterLHS_lhsFramePush` for the second RHS
summand.  After the triple `subst` preamble and the two `_subQ` RHS-leg
expansions inside `diagonalφ_minusPlus_interior_awSum_afterLHS`, the term2 (`1⊗∂`)
leg is the `Int.negOnePow (-(↑m+2))`-scaled τ/face double sum wrapped in the
nested frames `(eqToHom ⊗ₘ eqToHom) ∘ (𝟙 ⊗ₘ eqToHom)` (the inner `𝟙 ⊗ eqToHom`
transport frame is produced by
`phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single_subQ`).  This lemma
pushes those frames through each `termIso.inv` (via `eqToHom_termIso_inv_single'`
on the neg-degree first factor and `eqToHom_termIso_inv_apply` on the face-sum
second factor), collapses the buried `.toNat` arities to the clean `P`/`(m+2)`
spellings, and applies the sign bridge
`cast_negOnePow_neg_natCast_add_two : (Int.negOnePow (-(↑m+2)) : k) = (-1)^(m+2)`,
landing exactly on the second RHS term of
`diagonalφ_minusPlus_interior_faceSum k H P m (fun i => c (Fin.cast _ i))
((-1)^(m+2)) rfl`.

blueprint.tex `cup:tate` (proof, mixed degree formula, p ≤ -2 interior AW
residual, RHS 1⊗∂ leg + sign). -/
-- Long proof (86 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: one RHS leg pushed through its `eqToHom` frame with the
--   sign.
-- * A general lemma to extract, or a construction to fix? Already an extracted child of
--   `diagonalφ_minusPlus_interior_awSum_afterLHS`.
-- * Suboptimal or circular? Not circular.
lemma diagonalφ_minusPlus_interior_awSum_afterLHS_term2LegFramePush (P m : ℕ)
    (c : Fin (termEntries (-((m : ℤ) + 2) + ↑(P + (m + 2)) + 1)) → H) :
    (Int.negOnePow (-((m : ℤ) + 2)) : k) •
      (MonoidalCategory.tensorHom
          (eqToHom (by congr 1 :
            (X).X (-(((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ)) = (X).X (-((m : ℤ) + 2))))
          (eqToHom (by congr 1; omega :
            (X).X ((((-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat : ℕ) : ℤ)
                + (((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ) - 1) = (X).X (↑(P + (m + 2)))))).hom
        ((MonoidalCategory.tensorHom
            (𝟙 ((X).X (-(((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ))))
            (eqToHom (by congr 1; omega :
              (X).X ((((-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat : ℕ) : ℤ)
                  + (((-(-((m : ℤ) + 2))).toNat - 1 : ℕ) : ℤ))
                = (X).X ((((-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat : ℕ) : ℤ)
                    + (((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ) - 1)))).hom
          (∑ τ : Fin (-(-((m : ℤ) + 2))).toNat → H,
            ((termIso k H (-(((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity (-(-((m : ℤ) + 2))).toNat
                    (by omega)) j)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((((-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat : ℕ) : ℤ)
                    + (((-(-((m : ℤ) + 2))).toNat - 1 : ℕ) : ℤ))).inv.hom
                (∑ i : Fin ((-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat
                      + ((-(-((m : ℤ) + 2))).toNat - 1) + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i
                      (fun j => Fin.append (fun j' => τ (Fin.rev j'))
                        (fun i : Fin (termEntries
                            (((-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat : ℕ) : ℤ)) =>
                          c (Fin.cast (by congr 1; omega) i))
                        (finCongr (show (-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat
                            + ((-(-((m : ℤ) + 2))).toNat - 1) + 1 + 1
                            = (-(-((m : ℤ) + 2))).toNat
                              + ((-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat + 1) by omega) j)))
                    (1 : k)))))
      = (-1 : k) ^ (m + 2) • (MonoidalCategory.tensorHom (𝟙 ((X).X (-(((m + 2 : ℕ)) : ℤ))))
            (eqToHom (show (X).X (((P + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ))
                = (X).X ((P : ℤ) + ((m + 2 : ℕ) : ℤ)) by congr 1; push_cast; ring))).hom
          (∑ τ : Fin (m + 1 + 1) → H,
            ((termIso k H (-(((m + 2 : ℕ)) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity (m + 2) (by omega)) j))
                    (1 : k)))
              ⊗ₜ[k] ((termIso k H (((P + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ))).inv.hom
                (∑ i : Fin ((P + 1) + (m + 1) + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (fun l : Fin (termEntries (((P + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ))) =>
                      faceDrop (H := H) i
                        (fun j => Fin.append (fun j' => τ (Fin.rev j'))
                          (fun i => c (Fin.cast (by rw [show
                              (-((m : ℤ) + 2) + ↑(P + (m + 2)) + 1) = ((P + 1 : ℕ) : ℤ)
                                by push_cast; ring, termEntries_ofNat])
                            (Fin.cast (show termEntries ((P + 1 : ℕ) : ℤ) = P + 2
                              by rw [termEntries_ofNat]) i)))
                          (finCongr (termEntries_add_right_arity (P + 1) (m + 1 + 1)) j))
                        (Fin.cast (show termEntries (((P + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ))
                            = (P + 1) + (m + 1) + 1
                            by rw [termEntries_add_right_arity]; omega) l))
                    (1 : k)))) := by
  -- Reduces to a leg-by-leg frame push mirroring
  -- `diagonalφ_minusPlus_interior_awSum_afterLHS_lhsFramePush`: distribute the
  -- outer `(eqToHom ⊗ eqToHom)` and inner `(𝟙 ⊗ eqToHom)` frames over the τ/face
  -- sums, push each through `termIso.inv` (`eqToHom_termIso_inv_single'` on the
  -- neg factor, `eqToHom_termIso_inv_apply` on the face-sum factor), reindex the
  -- two arity `finCongr`s, and close with `cup_append_val_congr` + omega.  The
  -- sign coefficient is converted here by
  -- `cast_negOnePow_neg_natCast_add_two`, leaving only the frame push.
  rw [cast_negOnePow_neg_natCast_add_two]
  congr 1
  -- Combine the outer `(eqToHom ⊗ eqToHom)` and inner `(𝟙 ⊗ eqToHom)` frames on the
  -- LHS into a single `(eqToHom ⊗ eqToHom)` frame.
  rw [eqToHom_frame_combine_apply' k H
      (-(((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ))
      (-((m : ℤ) + 2))
      ((((-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat : ℕ) : ℤ)
        + (((-(-((m : ℤ) + 2))).toNat - 1 : ℕ) : ℤ))
      ((((-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat : ℕ) : ℤ)
        + (((-(-((m : ℤ) + 2))).toNat : ℕ) : ℤ) - 1)
      (↑(P + (m + 2)))
      (by omega) (by omega) (by omega)]
  rw [map_sum]
  conv_rhs => rw [map_sum]
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (show (-(-((m : ℤ) + 2))).toNat = m + 1 + 1 by omega))
      (Equiv.refl H)) _ _ (fun τ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
      Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
      Rep.hom_id, Representation.IntertwiningMap.id_apply]
  refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
  · -- FACTOR 1: neg-degree single, push the codomain `eqToHom` through `termIso.inv`
    -- (`eqToHom_termIso_inv_single'`) and match the reindexed τ-tuple.
    rw [eqToHom_termIso_inv_single' (k := k) (H := H) _ _ (by omega)]
    refine congrArg (fun z => (termIso k H (-(((m + 2 : ℕ)) : ℤ))).inv.hom z) ?_
    refine congrArg₂ MonoidAlgebra.single ?_ rfl
    funext j
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp,
      id_eq, finCongr_symm, finCongr_apply]
  · -- FACTOR 2: pos-degree face sum.  Distribute both `eqToHom`s and the outer
    -- `termIso.inv` over the face `∑`/`•` (`map_sum`/`map_smul`), reindex the
    -- face-position sum, push each per-summand `eqToHom` through `termIso.inv`
    -- (`eqToHom_termIso_inv_single'`), and match the `faceDrop`/`Fin.append`
    -- tuples via `cup_append_val_congr`.  (The two termIso indices `↑(P+(m+2))`
    -- and `↑P+↑(m+2)` are definitionally equal, so no reconciliation is needed.)
    -- `map_sum` (whole-term rewrites, robust to the buried `termEntries ↑(…)`
    -- typing) pulls both homs over the face `∑` before reindexing.
    rw [map_sum, map_sum]
    conv_rhs => rw [map_sum, map_sum]
    refine Fintype.sum_equiv
      (finCongr (show (-((m : ℤ) + 2) + (↑(P + (m + 2)) + 1)).toNat
          + ((-(-((m : ℤ) + 2))).toNat - 1) + 1 + 1 = (P + 1) + (m + 1) + 1 + 1 by omega))
      _ _ (fun i => ?_)
    -- Both legs are now `eqToHom.hom (termIso.inv (negOnePow • single _ 1))`; absorb
    -- each `eqToHom` into `termIso.inv` (whole-term `rw`, robust to the buried typing).
    rw [eqToHom_termIso_inv_apply k H _ _ (by omega),
        eqToHom_termIso_inv_apply k H _ _ (by omega)]
    refine congrArg (fun z => (termIso k H ((P : ℤ) + ((m + 2 : ℕ) : ℤ))).inv.hom z) ?_
    -- Relabel both scaled basis elements with `mapDomain_smul_single_one` in TERM
    -- position (unification at `default` transparency), sidestepping the LHS face
    -- tuple's `instances`-transparency ill-typedness.
    refine (mapDomain_smul_single_one _ _ _ _).trans
      (Eq.trans ?_ (mapDomain_smul_single_one _ _ _ _).symm)
    refine congrArg₂ MonoidAlgebra.single ?_ ?_
    · -- Domain tuple: `(faceDrop i (append …)) ∘ Fin.cast` vs the reindexed version.
      funext y
      simp only [Function.comp_apply]
      refine cup_append_val_congr _ _ _ _ ?_ ?_
        (fun a a' haa => ?_) (fun a a' haa => ?_) _ _ ?_
      · -- Left-block arities agree.
        omega
      · -- Right-block arities agree.
        simp only [termEntries_ofNat]; omega
      · -- Left block `τ.rev`: `τ` vs reindexed `τ`, equal on equal-value indices.
        simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp,
          id_eq, finCongr_symm, finCongr_apply]
        refine congrArg τ (Fin.ext ?_)
        simp only [Fin.val_rev, Fin.val_cast]
        omega
      · -- Right block: `c` vs `c ∘ Fin.cast`, equal on equal-value indices.
        refine congrArg c (Fin.ext ?_)
        simp only [Fin.val_cast]
        omega
      · -- Face position: `i.succAbove` vs `(reindex i).succAbove` at equal-value index.
        simp only [val_succAbove_eq, Fin.val_cast, finCongr_apply]
    · -- Coefficient: `(-1)^↑i` unchanged under the val-preserving reindex.
      simp only [finCongr_apply, Fin.val_cast]

/-- **RHS term1 (`∂⊗1`)-leg frame push for the `p ≤ -2` interior AW step-4
reconciliation.**  The RHS `∂⊗1` leg of `..._awSum_afterLHS` (after the triple
`subst` preamble `p = -(↑m+2)`, `q = ↑(P+(m+2))`) sits under the OUTER codomain
frame `(eqToHom ⊗ₘ eqToHom)` composed with the INNER transport frame
`(eqToHom ⊗ₘ 𝟙)` produced by
`phiMinusPlus_comp_dTensorOne_termIso_inv_single_subQ`.  This lemma collapses the
nested frame (via `eqToHom_frame_combine_apply`), pushes the resulting single
`eqToHom ⊗ eqToHom` frame leg-by-leg through each `termIso.inv` (first factor via
`eqToHom_termIso_inv_apply` on the τ/face double sum; second via
`eqToHom_termIso_inv_single'`), and lands exactly on the FIRST RHS term of
`diagonalφ_minusPlus_interior_faceSum k H P m (fun i => c (Fin.cast _ i))`.

The first-factor composite `eqToHom` reaches faceSum's identity-degree `𝟙`
(codomain `-↑(m+2)`, up to a `Fin.cast` relabel of the `insertNth` double sum);
the second-factor composite reaches faceSum's `eqToHom`.

blueprint.tex `cup:tate` (proof, mixed degree formula, p ≤ -2 interior AW
residual, RHS ∂⊗1 leg). -/
-- Long proof (85 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: one RHS leg pushed through its `eqToHom` frame.
-- * A general lemma to extract, or a construction to fix? Already an extracted child of
--   `diagonalφ_minusPlus_interior_awSum_afterLHS`.
-- * Suboptimal or circular? Not circular.
lemma diagonalφ_minusPlus_interior_awSum_afterLHS_rhsTerm1FramePush (P m : ℕ)
    (c : Fin (termEntries (-((m : ℤ) + 2) + ↑(P + (m + 2)) + 1)) → H) :
    (MonoidalCategory.tensorHom
          (eqToHom (by congr 1 :
            (X).X (-(((-(-((m : ℤ) + 2) + 1)).toNat : ℕ) : ℤ) - 1) = (X).X (-((m : ℤ) + 2))))
          (eqToHom (by congr 1; omega :
            (X).X ((((-((m : ℤ) + 2) + 1 + ↑(P + (m + 2))).toNat : ℕ) : ℤ)
                + (((-(-((m : ℤ) + 2) + 1)).toNat : ℕ) : ℤ)) = (X).X (↑(P + (m + 2)))))).hom
        ((MonoidalCategory.tensorHom
            (eqToHom (by congr 1 :
              (X).X (-(((-(-((m : ℤ) + 2) + 1)).toNat + 1 : ℕ) : ℤ))
                = (X).X (-(((-(-((m : ℤ) + 2) + 1)).toNat : ℕ) : ℤ) - 1)))
            (𝟙 ((X).X ((((-((m : ℤ) + 2) + 1 + ↑(P + (m + 2))).toNat : ℕ) : ℤ)
                + (((-(-((m : ℤ) + 2) + 1)).toNat : ℕ) : ℤ))))).hom
          (∑ τ : Fin (-(-((m : ℤ) + 2) + 1)).toNat → H,
            ((termIso k H (-(((-(-((m : ℤ) + 2) + 1)).toNat + 1 : ℕ) : ℤ))).inv.hom
                (∑ i : Fin ((-(-((m : ℤ) + 2) + 1)).toNat + 1), ∑ t : H,
                  MonoidAlgebra.single (Fin.insertNth i t τ) ((1 : k) * (-1 : k) ^ (i : ℕ))))
              ⊗ₜ[k] ((termIso k H ((((-((m : ℤ) + 2) + 1 + ↑(P + (m + 2))).toNat : ℕ) : ℤ)
                    + (((-(-((m : ℤ) + 2) + 1)).toNat : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single (fun i => Fin.append (fun j => τ (Fin.rev j))
                    (fun i => c (Fin.cast (by
                      rw [show (-((m : ℤ) + 2) + ↑(P + (m + 2)) + 1) = ((P + 1 : ℕ) : ℤ)
                          by push_cast; ring, termEntries_ofNat]; omega) i))
                    (finCongr (termEntries_add_right_arity
                      (-((m : ℤ) + 2) + 1 + ↑(P + (m + 2))).toNat
                      (-(-((m : ℤ) + 2) + 1)).toNat) i)) (1 : k)))))
      = (MonoidalCategory.tensorHom (𝟙 ((X).X (-(((m + 2 : ℕ)) : ℤ))))
            (eqToHom (show (X).X (((P + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ))
                = (X).X ((P : ℤ) + ((m + 2 : ℕ) : ℤ)) by congr 1; push_cast; ring))).hom
          (∑ τ : Fin (m + 1) → H,
            ((termIso k H (-(((m + 2 : ℕ)) : ℤ))).inv.hom
                (∑ i : Fin (m + 1 + 1), ∑ t : H,
                  MonoidAlgebra.single
                    (Fin.insertNth i t
                      (fun j => τ (finCongr (termEntries_neg_arity (m + 1) (by omega)) j)))
                    ((1 : k) * (-1 : k) ^ (i : ℕ))))
              ⊗ₜ[k] ((termIso k H (((P + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single (fun i => Fin.append (fun j => τ (Fin.rev j))
                    (fun i => (fun i : Fin (P + 2) => c (Fin.cast (by
                        rw [show (-((m : ℤ) + 2) + ↑(P + (m + 2)) + 1) = ((P + 1 : ℕ) : ℤ)
                          by push_cast; ring, termEntries_ofNat]) i))
                      (Fin.cast (show termEntries ((P + 1 : ℕ) : ℤ) = P + 2
                          by rw [termEntries_ofNat]) i))
                    (finCongr (termEntries_add_right_arity (P + 1) (m + 1)) i)) (1 : k)))) := by
  rw [eqToHom_frame_combine_apply k H
      (-(((-(-((m : ℤ) + 2) + 1)).toNat + 1 : ℕ) : ℤ))
      (-(((-(-((m : ℤ) + 2) + 1)).toNat : ℕ) : ℤ) - 1)
      (-((m : ℤ) + 2))
      ((((-((m : ℤ) + 2) + 1 + ↑(P + (m + 2))).toNat : ℕ) : ℤ)
        + (((-(-((m : ℤ) + 2) + 1)).toNat : ℕ) : ℤ))
      (↑(P + (m + 2)))
      (by omega) (by omega) (by omega)]
  rw [map_sum]
  conv_rhs => rw [map_sum]
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (show (-(-((m : ℤ) + 2) + 1)).toNat = m + 1 by omega))
      (Equiv.refl H)) _ _ (fun τ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
      Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
      Rep.hom_id, Representation.IntertwiningMap.id_apply]
  refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
  · -- FACTOR 1: first (negative-degree) tensor factor, `eqToHom` push + `insertNth`
    -- double-sum `Fin.cast`/`finCongr` relabel.  Push the codomain frame through
    -- `termIso.inv` (`eqToHom_termIso_inv_apply`), distribute `mapDomain` over the
    -- τ/face double sum, reindex the face-position sum across the omega-equal
    -- arities, and match the per-`(i,t)` `insertNth` tuples by `Fin.succAboveCases`.
    have hL := eqToHom_termIso_inv_apply k H
      (-(((-(-((m : ℤ) + 2) + 1)).toNat + 1 : ℕ) : ℤ)) (-(((m + 2 : ℕ)) : ℤ)) (by omega)
      (∑ i : Fin ((-(-((m : ℤ) + 2) + 1)).toNat + 1), ∑ t : H,
        MonoidAlgebra.single (Fin.insertNth i t τ) ((1 : k) * (-1 : k) ^ (i : ℕ)))
    refine hL.trans ?_
    refine congrArg (Rep.Hom.hom (termIso k H (-(((m + 2 : ℕ)) : ℤ))).inv) ?_
    rw [ma_mapDomain_finsetSum]
    refine Fintype.sum_equiv
      (finCongr (show (-(-((m : ℤ) + 2) + 1)).toNat + 1 = m + 1 + 1 by omega)) _ _ fun i => ?_
    rw [ma_mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MonoidAlgebra.mapDomain_single]
    refine congr_arg₂ MonoidAlgebra.single ?_ ?_
    · -- Domain-tuple relabel: `(i.insertNth t τ) ∘ Fin.cast` vs the reindexed
      -- `(finCongr i).insertNth t (τ ∘ finCongr)`.
      funext j
      refine Fin.succAboveCases
        (finCongr (show (-(-((m : ℤ) + 2) + 1)).toNat + 1 = m + 1 + 1 by omega) i) ?_
        (fun s => ?_) j
      · -- Inserted position: both sides evaluate to `t`.
        rw [Function.comp_apply,
          show Fin.cast (by congr 1 : termEntries (-(((m + 2 : ℕ)) : ℤ))
                = termEntries (-↑((-(-((m : ℤ) + 2) + 1)).toNat + 1)))
              (finCongr (show (-(-((m : ℤ) + 2) + 1)).toNat + 1 = m + 1 + 1 by omega) i)
            = i from Fin.ext (by simp []),
          Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      · -- Non-inserted position: both sides evaluate to `τ` at val-equal indices.
        have hpos : Fin.cast (by congr 1 : termEntries (-(((m + 2 : ℕ)) : ℤ))
                = termEntries (-↑((-(-((m : ℤ) + 2) + 1)).toNat + 1)))
              ((finCongr
                  (show (-(-((m : ℤ) + 2) + 1)).toNat + 1 = m + 1 + 1 by omega) i).succAbove s)
            = i.succAbove (Fin.cast (by omega : m + 1 = (-(-((m : ℤ) + 2) + 1)).toNat) s) := by
          apply Fin.ext
          simp only [Fin.succAbove, finCongr_apply, Fin.val_cast, Fin.lt_def, Fin.val_castSucc,
            Fin.val_succ, apply_ite Fin.val]
        rw [Function.comp_apply, hpos, Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_succAbove]
        congr 1
    · -- Coefficient: `(-1)^↑i` unchanged under the val-preserving `finCongr`.
      simp []
  · -- FACTOR 2: second (positive-degree) tensor factor, `eqToHom` push through
    -- `termIso.inv single` + `Fin.append` relabel.  Deferred to child
    -- `cup-12-1-2-5-3-3-1-2-2-1-3-1-2-2`.
    rw [eqToHom_termIso_inv_single' (k := k) (H := H) _ _ (by omega),
        eqToHom_termIso_inv_single' (k := k) (H := H) _ _ (by omega)]
    refine congrArg (fun z => (termIso k H (((P : ℤ)) + ((m + 2 : ℕ) : ℤ))).inv.hom z) ?_
    refine congrArg₂ MonoidAlgebra.single ?_ rfl
    funext i
    refine cup_append_val_congr _ _ _ _ (by omega)
      (by simp only [termEntries_ofNat]; omega)
      (fun a a' haa => ?_) (fun a a' haa => ?_) _ _ ?_
    · -- Left block `τ.rev`: `τ` vs `arrowCongr τ`, equal on equal-value indices.
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp,
        id_eq, finCongr_symm, finCongr_apply]
      congr 1
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_cast]
      omega
    · -- Right block: `c` vs `c ∘ Fin.cast`, equal on equal-value indices.
      congr 1
      exact Fin.ext (by simpa using haa)
    · -- Index values agree (arity `finCongr`s/`Fin.cast` preserve `Fin.val`).
      simp only [Fin.val_cast, finCongr_apply]

/-- **Post-LHS-expansion residual for the `p ≤ -2` interior AW glue.**  This is
`diagonalφ_minusPlus_interior_awSum` after its LHS `d∘φ` composite leg has been
expanded (via `phiMinusPlus_comp_d_termIso_inv_single`) into the explicit
Alexander–Whitney face-drop double sum, wrapped in the codomain
`(eqToHom ⊗ₘ eqToHom)` frame.  The remaining obligation is the RHS-leg expansion
(`phiMinusPlus_comp_{dTensorOne,oneTensorD_interior}_termIso_inv_single`), the
eqToHom-frame push-through, and the final match onto
`diagonalφ_minusPlus_interior_faceSum`.

blueprint.tex `cup:tate` (proof, mixed degree formula, p ≤ -2 interior residual,
post-LHS-expansion). -/
-- Long proof (71 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: assembles the two frame-push children with the LHS
--   expansion.
-- * A general lemma to extract, or a construction to fix? Children already extracted.
-- * Suboptimal or circular? Not circular.
lemma diagonalφ_minusPlus_interior_awSum_afterLHS (p q : ℤ) (hp : p ≤ -2) (hq : 0 ≤ q)
    (hs : 0 ≤ p + q) (c : Fin (termEntries (p + q + 1)) → H) :
    (MonoidalCategory.tensorHom
          (eqToHom (by congr 1; omega : (X).X (-(((-p).toNat : ℕ) : ℤ)) = (X).X p))
          (eqToHom (by congr 1; omega :
            (X).X ((((p + q).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ)) = (X).X q))).hom
        (∑ i : Fin ((p + q).toNat + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
          ∑ τ : Fin (-p).toNat → H,
            ((termIso k H (-(((-p).toNat : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity (-p).toNat (by omega)) j))
                    (1 : k)))
              ⊗ₜ[k] ((termIso k H ((((p + q).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single (fun j => Fin.append (fun l => τ (Fin.rev l))
                    (faceDrop (H := H) i
                      (fun i : Fin (termEntries (((p + q).toNat + 1 : ℕ) : ℤ)) =>
                        c (Fin.cast (by congr 1; omega) i)))
                    (finCongr (termEntries_add_right_arity (p + q).toNat (-p).toNat) j))
                  (1 : k))))
      = (MonoidalCategory.tensorHom
            (eqToHom (by congr 1; omega :
              (X).X (-(((-(p + 1)).toNat : ℕ) : ℤ) - 1) = (X).X p))
            (eqToHom (by congr 1; omega :
              (X).X ((((p + 1 + q).toNat : ℕ) : ℤ) + (((-(p + 1)).toNat : ℕ) : ℤ))
                = (X).X q))).hom
          ((MonoidalCategory.tensorHom
              ((X).d (-(((-(p + 1)).toNat : ℕ) : ℤ)) (-(((-(p + 1)).toNat : ℕ) : ℤ) - 1))
              (𝟙 ((X).X ((((p + 1 + q).toNat : ℕ) : ℤ)
                + (((-(p + 1)).toNat : ℕ) : ℤ))))).hom
            ((phiMinusPlus k H (p + 1 + q).toNat (-(p + 1)).toNat (by omega)).hom
              ((termIso k H (((p + 1 + q).toNat : ℕ) : ℤ)).inv.hom
                (MonoidAlgebra.single (fun i => c (Fin.cast (by congr 1; omega) i)) (1 : k)))))
        + (Int.negOnePow p : ℤ) •
          (MonoidalCategory.tensorHom
              (eqToHom (by congr 1; omega : (X).X (-(((-p).toNat : ℕ) : ℤ)) = (X).X p))
              (eqToHom (by congr 1; omega :
                (X).X ((((p + (q + 1)).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ) - 1)
                  = (X).X q))).hom
            ((MonoidalCategory.tensorHom
                (𝟙 ((X).X (-(((-p).toNat : ℕ) : ℤ))))
                ((X).d ((((p + (q + 1)).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ))
                  ((((p + (q + 1)).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ) - 1))).hom
              ((phiMinusPlus k H (p + (q + 1)).toNat (-p).toNat (by omega)).hom
                ((termIso k H (((p + (q + 1)).toNat : ℕ) : ℤ)).inv.hom
                  (MonoidAlgebra.single (fun i => c (Fin.cast (by congr 1; omega) i))
                      (1 : k))))) := by
  obtain ⟨m, hm⟩ : ∃ m, (-(p+1)).toNat = m + 1 := ⟨(-(p+1)).toNat - 1, by omega⟩
  have e2 : (p+1+q).toNat = (p+q).toNat + 1 := by omega
  have e3 : (p+(q+1)).toNat = (p+q).toNat + 1 := by omega
  have e4 : (-p).toNat = m + 2 := by omega
  conv_rhs =>
    rw [phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single_subQ k H (p+(q+1)).toNat
        (-p).toNat (by omega) (fun i : Fin (termEntries (((p+(q+1)).toNat : ℕ) : ℤ)) =>
          c (Fin.cast (by congr 1; omega) i))]
  conv_rhs =>
    rw [phiMinusPlus_comp_dTensorOne_termIso_inv_single_subQ k H (p+1+q).toNat
        (-(p+1)).toNat (by omega) (fun i => c (Fin.cast (by congr 1; omega) i))]
  -- Both RHS composite legs are now expanded (machine-checked) via the
  -- single-variable-`Q` `_subQ` lemmas: RHS term1 (`∂⊗1`) and RHS term2 (`1⊗∂`)
  -- are explicit `termIso`-single τ/face sums, each wrapped in an inner
  -- transport frame (`eqToHom ⊗ 𝟙` / `𝟙 ⊗ eqToHom`) beneath the shared outer
  -- codomain frame `eqToHom ⊗ eqToHom : X_{-↑(-p).toNat} ⊗ X_{…} → X_p ⊗ X_q`.
  -- REMAINING (see task notes, step 4): reconcile the per-leg transport frames
  -- and the `(-p).toNat`/`(-(p+1)).toNat`/`(p±·).toNat` arity spellings against
  -- `diagonalφ_minusPlus_interior_faceSum` (P := (p+q).toNat, N := m), then close
  -- with the `Int.negOnePow p = (-1)^(m+2)` sign.  `simp only [hm,e2,e3,e4]` is a
  -- confirmed no-op here (the toNat spellings sit under binders/motives the
  -- rewrite cannot reach), so the reconciliation must be done leg-by-leg.
  -- REMAINING (step 4): the leg-by-leg eqToHom-frame push-through, the
  -- `Int.negOnePow p = (-1)^(m+2)` sign, and the match onto
  -- `diagonalφ_minusPlus_interior_faceSum`.  Deferred to the open child that owns
  -- the genuine reconciliation argument (no arity-abstracted wrapper interposed).
  -- Reduce the ambient degrees to bare `ℕ` spellings so the buried `.toNat`
  -- arities (which sit inside `termIso`/`eqToHom`/`X.X` TYPE INDICES and are
  -- unreachable by `simp`/`rw`) collapse to the clean shape of
  -- `diagonalφ_minusPlus_interior_faceSum` (with `N := m`, `P := Q - (m+2)`).
  -- `subst` reaches into the type indices where a rewrite cannot; the two
  -- committed `_subQ` RHS-leg expansions above still fire and their inline
  -- `by omega` arity side-conditions still elaborate after both substitutions.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = -((m:ℤ)+2) := ⟨(-p).toNat - 2, by omega⟩
  obtain ⟨Q, rfl⟩ : ∃ Q : ℕ, q = (Q:ℤ) := ⟨q.toNat, by omega⟩
  -- Third subst: expose `faceSum`'s `P` directly.  `hs` forces `Q ≥ m + 2`, so
  -- write `Q = P + (m + 2)`; then every buried `.toNat` arity collapses (as an
  -- omega-fact) to the clean `faceSum` spelling with `P := P`, `N := m`:
  --   `(- -(↑m+2)).toNat        = m + 2`   (neg-degree left factor, `N+2`)
  --   `(-(-(↑m+2)+1)).toNat     = m + 1`   (`N+1`)
  --   `(-(↑m+2)+↑(P+(m+2))).toNat = P`       (`P`)
  --   `(-(↑m+2)+1+↑(P+(m+2))).toNat, (-(↑m+2)+(↑(P+(m+2))+1)).toNat = P + 1`
  -- and the second-factor arity `↑(…).toNat + ↑(…).toNat = P + (m+2) = (P:ℤ)+(N+2)`.
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, Q = P + (m + 2) := ⟨Q - (m + 2), by omega⟩
  -- REMAINING (step 4 reconciliation, deferred): the goal is now `faceSum k H P m
  -- (fun i => c (Fin.cast … i)) ((-1)^(m+2)) rfl` modulo (a) collapsing the bare-ℕ
  -- `.toNat` type-index spellings to the `P`/`(N+2)` spellings, (b) pushing the
  -- outer `eqToHom ⊗ eqToHom` frame and the inner per-leg `eqToHom ⊗ 𝟙` (term1) /
  -- `𝟙 ⊗ eqToHom` (term2) frames through each `termIso.inv (single …)` via
  -- `eqToHom_termIso_inv_single'`, `dTensorOne_eqToHom_tensor_apply`,
  -- `oneTensorD_eqToHom_tensorHom_apply` (CFT/Cup/Diagonal.lean), reconciling the
  -- composite `eqToHom`s leg-by-leg against `faceSum`'s `𝟙`/`eqToHom` frames, and
  -- (c) the sign `(-(↑m+2)).negOnePow = (-1)^(m+2)` via `Int.negOnePow_neg` +
  -- `Int.cast_negOnePow_natCast`.  All arities share a common bare-ℕ `N=m, P` shape.
  -- Assemble from the three leg-push helpers.  The `rw`-based rewrite of the RHS
  -- legs fails because the post-`_subQ` goal is not type-correct at `instances`
  -- transparency (see the helper comments); instead close in term mode via
  -- transitivity through `diagonalφ_minusPlus_interior_faceSum` and a
  -- `congrArg₂ (· + ·)` on the two RHS-leg equalities, which elaborates at
  -- default transparency.
  have hL := diagonalφ_minusPlus_interior_awSum_afterLHS_lhsFramePush k H P m c
  have hR1 := diagonalφ_minusPlus_interior_awSum_afterLHS_rhsTerm1FramePush k H P m c
  have hR2 := diagonalφ_minusPlus_interior_awSum_afterLHS_term2LegFramePush k H P m c
  refine hL.trans ((diagonalφ_minusPlus_interior_faceSum k H P m
    (fun i : Fin (P + 2) => c (Fin.cast (by rw [show
        (-((m : ℤ) + 2) + ↑(P + (m + 2)) + 1) = ((P + 1 : ℕ) : ℤ) by push_cast; ring,
        termEntries_ofNat]) i)) ((-1 : k) ^ (m + 2)) rfl).trans ?_)
  -- The goal's second RHS term uses ℤ-smul `(Int.negOnePow p : ℤ) • x`, while
  -- `hR2` states it with k-smul `(Int.negOnePow _ : k) • x`; bridge with
  -- `Int.cast_smul_eq_zsmul`.
  refine (congrArg₂ (· + ·) hR1 ((Int.cast_smul_eq_zsmul k _ _).symm.trans hR2)).symm

/-- **Interior Alexander–Whitney combinatorial residual for the `p ≤ -2` branch of
`diagonalφ_chain_minusPlus`.**  This is the pure `Finset`-sum tensor identity that
remains after the three transport/frame reconciliations (LHS `d ∘ φ`, RHS term1
`φ ∘ (∂⊗1)`, RHS term2 `φ ∘ (1⊗∂)`) have all been applied via the interior
`phiMinusPlus` composite leg lemmas: every `reindexDiag`/`eqToHom`/`toNat`-cast
transport has been stripped, so both sides are now native `phiMinusPlus`
composites on `termIso`-basis singles, and what is asserted is exactly the
Alexander–Whitney face/τ-sum cancellation carrying the `Int.negOnePow p` sign.

blueprint.tex `cup:tate` (proof, mixed degree formula, p ≤ -2 interior residual). -/
lemma diagonalφ_minusPlus_interior_awSum (p q : ℤ) (hp : p ≤ -2) (hq : 0 ≤ q)
    (hs : 0 ≤ p + q) (c : Fin (termEntries (p + q + 1)) → H) :
    (MonoidalCategory.tensorHom
          (eqToHom (by congr 1; omega : (X).X (-(((-p).toNat : ℕ) : ℤ)) = (X).X p))
          (eqToHom (by congr 1; omega :
            (X).X ((((p + q).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ)) = (X).X q))).hom
        ((phiMinusPlus k H (p + q).toNat (-p).toNat (by omega)).hom
          (((X).d (((p + q).toNat + 1 : ℕ) : ℤ) (((p + q).toNat : ℕ) : ℤ)).hom
            ((termIso k H (((p + q).toNat + 1 : ℕ) : ℤ)).inv.hom
              (MonoidAlgebra.single
                (fun i => c (Fin.cast (by congr 1; omega) i)) (1 : k)))))
      = (MonoidalCategory.tensorHom
            (eqToHom (by congr 1; omega :
              (X).X (-(((-(p + 1)).toNat : ℕ) : ℤ) - 1) = (X).X p))
            (eqToHom (by congr 1; omega :
              (X).X ((((p + 1 + q).toNat : ℕ) : ℤ) + (((-(p + 1)).toNat : ℕ) : ℤ))
                = (X).X q))).hom
          ((MonoidalCategory.tensorHom
              ((X).d (-(((-(p + 1)).toNat : ℕ) : ℤ)) (-(((-(p + 1)).toNat : ℕ) : ℤ) - 1))
              (𝟙 ((X).X ((((p + 1 + q).toNat : ℕ) : ℤ)
                + (((-(p + 1)).toNat : ℕ) : ℤ))))).hom
            ((phiMinusPlus k H (p + 1 + q).toNat (-(p + 1)).toNat (by omega)).hom
              ((termIso k H (((p + 1 + q).toNat : ℕ) : ℤ)).inv.hom
                (MonoidAlgebra.single (fun i => c (Fin.cast (by congr 1; omega) i)) (1 : k)))))
        + (Int.negOnePow p : ℤ) •
          (MonoidalCategory.tensorHom
              (eqToHom (by congr 1; omega : (X).X (-(((-p).toNat : ℕ) : ℤ)) = (X).X p))
              (eqToHom (by congr 1; omega :
                (X).X ((((p + (q + 1)).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ) - 1)
                  = (X).X q))).hom
            ((MonoidalCategory.tensorHom
                (𝟙 ((X).X (-(((-p).toNat : ℕ) : ℤ))))
                ((X).d ((((p + (q + 1)).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ))
                  ((((p + (q + 1)).toNat : ℕ) : ℤ) + (((-p).toNat : ℕ) : ℤ) - 1))).hom
              ((phiMinusPlus k H (p + (q + 1)).toNat (-p).toNat (by omega)).hom
                ((termIso k H (((p + (q + 1)).toNat : ℕ) : ℤ)).inv.hom
                  (MonoidAlgebra.single (fun i => c (Fin.cast (by congr 1; omega) i))
                      (1 : k))))) := by
  -- Expand the LHS `d∘φ` composite leg into the explicit Alexander–Whitney
  -- face-drop double sum, then reduce to the post-LHS-expansion helper.
  rw [phiMinusPlus_comp_d_termIso_inv_single k H (p + q).toNat (-p).toNat (by omega)
      (fun i : Fin (termEntries (((p + q).toNat + 1 : ℕ) : ℤ)) =>
        c (Fin.cast (by congr 1; omega) i))]
  exact diagonalφ_minusPlus_interior_awSum_afterLHS k H p q hp hq hs c

/-- **Abstract-degree variant of the term2 `Nat.cast` bridge.**  This is the
`subst`-based helper that discharges the dependent-degree obstruction of
`diagonalφ_chain_minusPlus_term2_bridge`: the `phiMinusPlus` degrees `P, Q` are
kept as genuine `ℕ` parameters (with `hP : P = n + 1`, `hQ : Q = 1`) so that
`subst hP hQ` collapses them to the clean `n + 1`, `1` normal form *without* the
`motive is not type correct` failure that blocks rewriting the goal's
`(-1 + (↑n + 1 + 1)).toNat` / `(- -1).toNat` degrees in place.  The reindexing
equalities feeding `reindexDiag` are likewise passed as hypotheses.  After the
`subst`, the `p.negOnePow = -1` sign is pulled through the morphism-level `zsmul`
and the whole composite is discharged by the DONE
`diagonalφ_chain_minusPlus_term2_transport` modulo `push_cast`
(`((n+1:ℕ):ℤ) ↦ ↑n + 1`).

blueprint.tex `cup:tate` (proof, mixed degree formula, `p = -1` boundary, term2
bridge). -/
theorem diagonalφ_chain_minusPlus_term2_bridge_gen (n : ℕ)
    (P Q : ℕ) (hP : P = n + 1) (hQ : Q = 1) (hpq : 1 ≤ Q)
    (hA : -1 + ((n : ℤ) + 1 + 1) = (P : ℤ))
    (hB : -(Q : ℤ) = (-1 : ℤ))
    (hC : (P : ℤ) + (Q : ℤ) = (n : ℤ) + 1 + 1)
    (c : Fin (termEntries (-1 + ((n : ℤ) + 1) + 1)) → H) :
    (Rep.Hom.hom
      ((Int.negOnePow (-1 : ℤ) : ℤ) •
        ((eqToHom (show (X).X (-1 + ((n : ℤ) + 1) + 1) = (X).X (-1 + ((n : ℤ) + 1 + 1)) by
            rw [show (-1 + ((n : ℤ) + 1) + 1 : ℤ) = -1 + ((n : ℤ) + 1 + 1) by ring])
          ≫ reindexDiag k H hA hB hC (phiMinusPlus k H P Q hpq)) ≫
            MonoidalCategory.tensorHom (𝟙 ((X).X (-1)))
              ((X).d ((n : ℤ) + 1 + 1) ((n : ℤ) + 1))))
      ((Rep.Hom.hom (termIso k H (-1 + ((n : ℤ) + 1) + 1)).inv)
        (MonoidAlgebra.single c (1 : k))))
      = (-1 : k) •
        (∑ τ : Fin 1 → H,
          ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
            ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
              (∑ i : Fin (n + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (faceDrop (H := H) i
                    (fun j => Fin.append (fun j' => τ (Fin.rev j'))
                      (fun j' : Fin (n + 2) =>
                        c (finCongr (show n + 2 = termEntries (-1 + ((n : ℤ) + 1) + 1) by
                          rw [show (-1 + ((n : ℤ) + 1) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by
                            push_cast; ring, termEntries_ofNat]) j'))
                      (finCongr (termEntries_add_right_arity (n + 1) 1) j))) (1 : k)))) := by
  subst hP hQ
  have key := diagonalφ_chain_minusPlus_term2_transport k H n
      (-1 + ((n : ℤ) + 1) + 1) (-1 + ((n : ℤ) + 1 + 1)) (by push_cast; ring)
      (by push_cast; ring) c
  push_cast at key
  rw [Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply,
      ← Int.cast_smul_eq_zsmul (R := k), Category.assoc]
  push_cast
  exact key

/-- **term2 `Nat.cast` degree bridge for the `p = -1` boundary** (piece (B) of
`cup-12-1-2-5-2-5-2-4`).  Identifies the goal's RHS second summand — the signed
`(eqToHom ≫ reindexDiag (phiMinusPlus (n+1) 1) ≫ (𝟙 ⊗ X.d))` composite applied to
the domain basis single, with its outer differential/`termIso` degrees carried in
the `ℤ`-literal `↑n + 1` normal form — with the RHS term2 of
`diagonalφ_chain_minusPlus_AW_match k H n σ` (`σ` the `Fin.cast`-reindexed domain
tuple).  The obstruction bridged here is that `((n+1 : ℕ) : ℤ) ≠ ↑n + 1`
definitionally, so the DONE `diagonalφ_chain_minusPlus_term2_transport` (stated at
the `((n+1:ℕ):ℤ)` normal form) does not fire directly; a `Nat.cast` degree
rewrite (`subst`-style, absorbing the differential/`termIso` degree cast) is
required first.

blueprint.tex `cup:tate` (proof, mixed degree formula, `p = -1` boundary, term2
bridge). -/
theorem diagonalφ_chain_minusPlus_term2_bridge (n : ℕ)
    (c : Fin (termEntries (-1 + ((n : ℤ) + 1) + 1)) → H) :
    (Rep.Hom.hom
      ((Int.negOnePow (-1 : ℤ) : ℤ) •
        ((eqToHom (show (X).X (-1 + ((n : ℤ) + 1) + 1) = (X).X (-1 + ((n : ℤ) + 1 + 1)) by
            rw [show (-1 + ((n : ℤ) + 1) + 1 : ℤ) = -1 + ((n : ℤ) + 1 + 1) by ring])
          ≫ reindexDiag k H (by omega) (by omega) (by omega)
              (phiMinusPlus k H (-1 + ((n : ℤ) + 1 + 1)).toNat (- -1 : ℤ).toNat (by omega))) ≫
            MonoidalCategory.tensorHom (𝟙 ((X).X (-1)))
              ((X).d ((n : ℤ) + 1 + 1) ((n : ℤ) + 1))))
      ((Rep.Hom.hom (termIso k H (-1 + ((n : ℤ) + 1) + 1)).inv)
        (MonoidAlgebra.single c (1 : k))))
      = (-1 : k) •
        (∑ τ : Fin 1 → H,
          ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
            ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
              (∑ i : Fin (n + 1 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (faceDrop (H := H) i
                    (fun j => Fin.append (fun j' => τ (Fin.rev j'))
                      (fun j' : Fin (n + 2) =>
                        c (finCongr (show n + 2 = termEntries (-1 + ((n : ℤ) + 1) + 1) by
                          rw [show (-1 + ((n : ℤ) + 1) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by
                            push_cast; ring, termEntries_ofNat]) j'))
                      (finCongr (termEntries_add_right_arity (n + 1) 1) j))) (1 : k)))) := by
  -- Reduction (mathematically complete; verified up to a dependent degree
  -- normalization — see task notes).  Pull the ℤ-zsmul sign out through
  -- `Rep.zsmul_hom`/`coe_zsmul`/`Pi.smul_apply` and recast it to the `k`-smul
  -- (`← Int.cast_smul_eq_zsmul`); reassociate `≫` (`Category.assoc`); then the
  -- DONE `diagonalφ_chain_minusPlus_term2_transport` at `D0 := -1+(↑n+1)+1`,
  -- `A1 := -1+(↑n+1+1)` supplies precisely the RHS AW term2, modulo `push_cast`
  -- (its `((n+1:ℕ):ℤ)` ↦ `↑n+1`).  The following `key` elaborates and states
  -- exactly that:
  --   have key := diagonalφ_chain_minusPlus_term2_transport k H n
  --       (-1 + ((n:ℤ)+1) + 1) (-1 + ((n:ℤ)+1+1)) (by push_cast; ring)
  --       (by push_cast; ring) c
  -- The dependent normalization `(-1+(↑n+1+1)).toNat → n+1`, `(- -1).toNat → 1`
  -- inside `phiMinusPlus`/`reindexDiag` is handled by abstracting those degrees
  -- as `ℕ` parameters `P, Q` in `diagonalφ_chain_minusPlus_term2_bridge_gen`,
  -- where `subst` (not `rw`) collapses them, sidestepping the `motive is not
  -- type correct` obstruction.
  exact diagonalφ_chain_minusPlus_term2_bridge_gen k H n
    (-1 + ((n : ℤ) + 1 + 1)).toNat (- -1 : ℤ).toNat (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c

/-- **LHS `eqToHom`/`toNat`-cast strip for the `p = -1` boundary combine.**

Piece (A) of the `p = -1`, `q = n + 1` boundary of `diagonalφ_chain_minusPlus`
(cup-12-1-2-5-2-5-2-4).  After that branch fires
`reindexDiag_phiMinusPlus_dcomp_conj_d_single` (LHS leg) and distributes the
resulting `eqToHom`-conjugated tensor over the double sum (`map_sum`,
`Rep.hom_tensorHom`), the goal's LHS is the sum below indexed by the *`.toNat`
degree* `P = (-1 + (↑n + 1)).toNat` (which is only propositionally, not
definitionally, equal to `n`), carrying two outer `eqToHom`s coming from the
transport lemma's output tensor.  This helper identifies that expression with the
LHS of `diagonalφ_chain_minusPlus_AW_match k H n σ` at the clean degree `n`,
absorbing both `eqToHom`s and transporting the outer index and `faceDrop`/back
tuple along `P = n`.  Stated over an abstract `P` with `hP : P = n` so that a
single `subst` collapses every transport to `𝟙`/`Fin.cast rfl`.

blueprint.tex `cup:tate` (proof, mixed degree formula, `p = -1` boundary, LHS
strip). -/
lemma diagonalφ_chain_minusPlus_lhs_match (P n : ℕ) (hP : P = n)
    (d : Fin (P + 2) → H) :
    (∑ x : Fin (P + 2), (Int.negOnePow (x : ℤ) : k) •
        ∑ x_1 : Fin 1 → H,
          ((Rep.Hom.hom (eqToHom (congrArg (completeStandardComplex k H).X
                (show -(1 : ℤ) = -1 from rfl)))).tensor
            (Rep.Hom.hom (eqToHom (congrArg (completeStandardComplex k H).X
                (show (P : ℤ) + 1 = (n : ℤ) + 1 by rw [hP])))))
            ((Rep.Hom.hom (termIso k H (-(1 : ℤ))).inv)
                (MonoidAlgebra.single
                  (fun j => x_1 (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k))
              ⊗ₜ[k] (Rep.Hom.hom (termIso k H ((P : ℤ) + 1)).inv)
                (MonoidAlgebra.single
                  (fun j => Fin.append (fun j' => x_1 (Fin.rev j'))
                      (faceDrop (H := H) x d)
                      (finCongr (termEntries_add_right_arity P 1) j)) (1 : k))))
      = (∑ i : Fin (n + 2), (Int.negOnePow (i : ℤ) : k) •
          ∑ τ : Fin 1 → H,
            ((termIso k H (-(1 : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((n : ℤ) + 1)).inv.hom
                (MonoidAlgebra.single
                  (fun j => Fin.append (fun j' => τ (Fin.rev j'))
                      (faceDrop (H := H) i
                        (fun l : Fin (n + 2) => d (Fin.cast (by rw [hP]) l)))
                      (finCongr (termEntries_add_right_arity n 1) j)) (1 : k)))) := by
  subst hP
  simp only [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.tensor_apply,
    Representation.IntertwiningMap.id_apply, Fin.cast_refl, id_eq]

/-- `reindexDiag_phiMinusPlus_dcomp_conj_d_single` with the `phiMinusPlus` arity left as a
variable `Q` (and `Q = 1` as a hypothesis), so that its left-hand side matches the
`p = -1` branch of `diagonalφ_chain_minusPlus` syntactically, where `diagonalφ` supplies the
arity as `(- -1).toNat` rather than the literal `1`.  `subst hQ` reduces it to the original
lemma; the right-hand side is the original one. -/
lemma reindexDiag_phiMinusPlus_dcomp_conj_d_single' (P Q : ℕ) (hQ1 : 1 ≤ Q) (hQ : Q = 1)
    (A' B' C' : ℤ) (hA : A' = (P : ℤ)) (hB : -((Q : ℕ) : ℤ) = B') (hC : (P : ℤ) + Q = C')
    (c : Fin (termEntries (A' + 1)) → H) :
    (reindexDiag k H hA hB hC (phiMinusPlus k H P Q hQ1)).hom
        (((X).d (A' + 1) A').hom ((termIso k H (A' + 1)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = (MonoidalCategory.tensorHom
            (eqToHom (congrArg (completeStandardComplex k H).X
              (show -(1 : ℤ) = B' by rw [← hB, hQ, Nat.cast_one])))
            (eqToHom (congrArg (completeStandardComplex k H).X
              (show (P : ℤ) + 1 = C' by rw [← hC, hQ, Nat.cast_one])))).hom
          (∑ i : Fin (P + 2), (Int.negOnePow (i : ℤ) : k) •
            ∑ τ : Fin 1 → H,
              ((termIso k H (-(1 : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
                ⊗ₜ[k] ((termIso k H ((P : ℤ) + 1)).inv.hom
                  (MonoidAlgebra.single
                    (fun j => Fin.append (fun j' => τ (Fin.rev j'))
                        (faceDrop (H := H) i
                          (fun j' : Fin (P + 2) =>
                            c (Fin.cast (show P + 2 = termEntries (A' + 1) by rw [hA]; rfl) j')))
                      (finCongr (termEntries_add_right_arity P 1) j)) (1 : k)))) := by
  subst hQ
  exact reindexDiag_phiMinusPlus_dcomp_conj_d_single k H P A' B' C' hA hB hC c

/-- **The chain identity, restricted to `p ≤ -1, q ≥ 0, p + q ≥ 0`** (the
`phiMinusPlus` branch of `diagonalφ`).

blueprint.tex `cup:tate` (proof, mixed degree formula). -/
-- Long proof (89 lines, was 105), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: case split `p = -1` / `p ≤ -2`, each with a basis
--   reduction and transport strip.
-- * A general lemma to extract, or a construction to fix? General lemma: the shared
--   `termIso`-basis-single ext preamble (`termIso_inv_single_hom_ext`); the AW content is
--   already in `diagonalφ_chain_minusPlus_AW_match` and the `interior_*` lemmas.
-- * Suboptimal or circular? Not circular.
theorem diagonalφ_chain_minusPlus (p q : ℤ) (hp : p ≤ -1) (hq : 0 ≤ q)
    (hs : 0 ≤ p + q) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  -- Reduce the `(p,q)` occurrence to its `phiMinusPlus` branch; then case on the
  -- boundary `p = -1` (where the `(p+1,q) = (0,q)` neighbour crosses to the
  -- positive `phiNonneg` branch) vs the interior `p ≤ -2` (where both neighbours
  -- stay `phiMinusPlus`).  In both cases `(p,q+1)` stays `phiMinusPlus`, since
  -- `p+q+1 ≥ 1 ≥ 0` and `q+1 ≥ 1 > 0`.
  rw [diagonalφ_minusPlus k H p q hp hq hs]
  by_cases hpb : p = -1
  · -- `p = -1` (so `q = p+q+1 ≥ 1`): `(p+1,q) = (0,q)` is `phiNonneg`,
    -- `(p,q+1) = (-1,q+1)` is `phiMinusPlus`.
    rw [diagonalφ_pos k H (p + 1) q (by omega) hq,
        diagonalφ_minusPlus k H p (q + 1) hp (by omega) (by omega)]
    refine termIso_inv_single_hom_ext k H fun c => ?_
    simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.coe_add, Pi.add_apply]
    -- Reduced to the basis-single morphism identity on `c : Fin (termEntries (p+q+1)) → H`.
    -- With `hpb : p = -1` (so `q ≥ 1`, write `q = n+1`, `p+q = n`, `p+q+1 = n+1`):
    --   * LHS  `reindexDiag (phiMinusPlus n 1) (X.d (n+1) n (termIso.inv single c))`
    --     → strip `reindexDiag`/`eqToHom` transports, then
    --       `phiMinusPlus_dcomp_conj_d_single` (DiagonalMinusPlusBoundary): positive
    --       face-drop sum `∑ i, (-1)^i • ∑ τ, (…)⊗(…)`.
    --   * RHS term1 `(X.d 0 (-1) ⊗ 𝟙) (reindexDiag (phiNonneg 0 q) (eqToHom (termIso.inv single
    --   c)))`
    --     → `phiNonneg_comp_seamTensorOne_termIso_inv_single`: `H`-norm seam sum on front block.
    --   * RHS term2 `(-1)^p • (𝟙 ⊗ X.d (q+1) q) (reindexDiag (phiMinusPlus q 1) (eqToHom
    --   (termIso.inv single c)))`
    --     → `phiMinusPlus_comp_oneTensorD_termIso_inv_single`: positive face-drop sum on back
    --   block;
    --       `↑p.negOnePow = (-1)^(-1) = -1`.
    -- Remaining: strip the `reindexDiag`/`eqToHom` transports (transparency obstacle,
    -- cf. `reindexDiag_rfl`), apply the three composite lemmas, then match the
    -- Alexander–Whitney `Finset.sum` face/τ-sum tensor expressions incl. the `-1` sign
    -- (shared-middle-vertex cancellation + seam collapse of `phiNonneg 0 q`).
    subst hpb
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = (n : ℤ) + 1 := ⟨(q - 1).toNat, by omega⟩
    rw [diagonalφ_chain_minusPlus_term1_single k H n c]
    -- `diagonalφ` spells the `phiMinusPlus` arity `(- -1).toNat`; the primed helper takes it
    -- as a variable, so plain `rw` fires.
    rw [reindexDiag_phiMinusPlus_dcomp_conj_d_single' k H ((-1 + ((n : ℤ) + 1)).toNat)
        (- -1 : ℤ).toNat _ (by omega) (-1 + ((n : ℤ) + 1)) (-1) ((n : ℤ) + 1) (by omega) (by omega)
        (by omega) c]
    rw [map_sum]
    simp only [map_sum, map_smul, Rep.hom_tensorHom]
    -- Piece (A): identify the LHS τ-sum with the AW_match LHS at clean degree `n`;
    -- Piece (B): identify the RHS term2 composite with the AW_match term2 at `n`.
    rw [diagonalφ_chain_minusPlus_lhs_match k H ((-1 + ((n : ℤ) + 1)).toNat) n (by omega) _,
      diagonalφ_chain_minusPlus_term2_bridge k H n c]
    -- Collapse the seam front block `∑_x termIso.inv (single …)` into `termIso.inv (∑ …)`.
    rw [← map_sum]
    -- Both sides are now the Alexander–Whitney tensor identity at `n`, `σ`.
    exact diagonalφ_chain_minusPlus_AW_match k H n
      (fun l : Fin (n + 2) => c (Fin.cast (by
        rw [show (-1 + ((n : ℤ) + 1) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
          termEntries_ofNat]) l))
  · -- `p ≤ -2`, `p+q ≥ 0`: both neighbours are `phiMinusPlus`
    -- (`(p+1) ≤ -1` and `(p+1)+q = p+q+1 ≥ 1 ≥ 0`).
    rw [diagonalφ_minusPlus k H (p + 1) q (by omega) hq (by omega),
        diagonalφ_minusPlus k H p (q + 1) hp (by omega) (by omega)]
    -- Cancel the leading `termIso (p+q+1)` and reduce the morphism equality to
    -- evaluation on a permutation-basis single `(termIso (p+q+1)).inv (single c 1)`,
    -- distributing both sides to `.hom`-of-single form.  The three legs then match
    -- the interior `phiMinusPlus` composite lemmas
    -- (`phiMinusPlus_comp_d_termIso_inv_single` for LHS `d ∘ φ`,
    -- `phiMinusPlus_comp_dTensorOne_termIso_inv_single` for RHS term1 `φ ∘ (∂⊗1)`,
    -- `phiMinusPlus_comp_oneTensorD_interior_termIso_inv_single` for RHS term2
    -- `φ ∘ (1⊗∂)`), in `phiMinusPlus` params `P = (p+q).toNat`, `Q = (-p).toNat`;
    -- what remains after substituting those and reconciling the
    -- `reindexDiag`/`eqToHom`/`toNat`-cast transports is the pure Alexander–Whitney
    -- τ/face `Finset.sum` combinatorial identity incl. the `Int.negOnePow p` sign.
    refine termIso_inv_single_hom_ext k H fun c => ?_
    simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.coe_add, Pi.add_apply]
    rw [reindexDiag_phiMinusPlus_comp_d_termIso_inv_single k H p q (by omega) hq hs c,
      eqToHom_termIso_inv_single' k H (p + q + 1) ((p + 1) + q) (by ring) c]
    conv_rhs =>
      lhs
      rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
        reindexDiag_phiMinusPlus_comp_dTensorOne_termIso_inv_single k H
          (p + 1 + q).toNat (-(p + 1)).toNat (by omega)
          (p + 1 + q) (p + 1) q p (by omega) (by omega) (by omega) (by omega)
          (fun i => c (Fin.cast (by rw [show (p + 1 + q : ℤ) = p + q + 1 by ring]) i))]
    conv_rhs =>
      rhs
      rw [Category.assoc, Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul,
        Pi.smul_apply, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
        eqToHom_termIso_inv_single' k H (p + q + 1) (p + (q + 1)) (by ring) c,
        reindexDiag_phiMinusPlus_comp_oneTensorD_termIso_inv_single k H
          (p + (q + 1)).toNat (-p).toNat (by omega)
          (p + (q + 1)) p (q + 1) q (by omega) (by omega) (by omega) (by omega)
          (fun i => c (Fin.cast (by rw [show (p + (q + 1) : ℤ) = p + q + 1 by ring]) i))]
    exact diagonalφ_minusPlus_interior_awSum k H p q (by omega) hq hs c

omit [DecidableEq H] in
/-- **Front insertNth co-face block-boundary split for the general-`q` negPos
seam Alexander–Whitney match (term 1 front factor).**

Standalone, purely combinatorial helper isolating the FRONT (negative factor)
half of `diagonalφ_chain_negPos_AW_match`.  It rewrites the term-1 front
insertNth co-face double sum — the RHS front factor of
`phiMinusPlus_comp_dTensorOne_termIso_inv_zero_single`, an `(n+2)`-vertex
insertion sum over positions `pos : Fin (n+2)` and inserted labels `ν : H` with
Alexander–Whitney sign `(1 : k) * (-1)^{pos}` — by splitting the position sum at
the seam/back block boundary (block sizes `1 + (n+1) = n+2`).

The leading block (`pos = 0`, sign `+1`) is the *seam* co-face `Fin.cons ν σ`
(the seam vertex prepended before the front `τ`-block); the remaining
`Fin (n+1)`-indexed block is the *shifted* block `Fin.insertNth pos.succ ν σ`
with sign `(-1)^{pos+1}`, which telescopes against the back face-drop block in
the parent glue.  This mirrors the block split
`rw [← Fin.sum_congr' _ hAB, Fin.sum_univ_add]` of the two-sided template
`diagonalφ_chain_neg_interior_AW_match`, specialised to a leading singleton
block (`Fin.sum_univ_succ`).

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos seam, AW front
factor). -/
theorem negPos_AW_front_insertNth_split (n : ℕ) (σ : Fin (n + 1) → H) :
    (∑ pos : Fin (n + 1 + 1), ∑ ν : H,
        MonoidAlgebra.single (Fin.insertNth pos ν σ) ((1 : k) * (-1 : k) ^ (pos : ℕ)) :
        MonoidAlgebra k (Fin (n + 1 + 1) → H))
      = (∑ ν : H, MonoidAlgebra.single (Fin.cons ν σ : Fin (n + 1 + 1) → H) (1 : k))
        + ∑ pos : Fin (n + 1), ∑ ν : H,
            MonoidAlgebra.single (Fin.insertNth pos.succ ν σ)
              ((1 : k) * (-1 : k) ^ ((pos : ℕ) + 1)) := by
  rw [Fin.sum_univ_succ]
  refine congr_arg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl (fun ν _ => ?_)
    rw [Fin.insertNth_zero']
    norm_num
  · refine Finset.sum_congr rfl (fun pos _ => ?_)
    refine Finset.sum_congr rfl (fun ν _ => ?_)
    rw [Fin.val_succ]

omit [Finite H] [DecidableEq H] in
/-- **Back faceDrop block-boundary split for the general-`q` negPos seam
Alexander–Whitney match (term 2 back factor).**

Standalone, purely combinatorial helper isolating the BACK (positive factor)
half of `diagonalφ_chain_negPos_AW_match`.  It rewrites the term-2 back
face-drop sum — the RHS back factor of
`phiMinusPlus_comp_oneTensorD_termIso_inv_zero_single k H (n+1) c` (here
`m := n + 1`) — on the appended back block
`Fin.append (τ.rev : Fin (m+1)) (c : Fin 1)`.

Unlike the corner/`minusPlus` templates (where the reversed block is the SHORT
block in front, so the LEADING-vertex drop collapses cleanly), here the reversed
front block `τ.rev` is the LONG one and the single seam block `c` sits behind it,
so the clean telescoping split is at the *trailing* vertex
(`Fin.sum_univ_castSucc`): the last face-drop (`i = Fin.last (m+1)`, sign
`(-1)^{m+1}`) removes the seam vertex `c` and returns the whole reversed block
`τ.rev`; each `castSucc`-indexed face (`i = p.castSucc`, `p : Fin (m+1)`, sign
`(-1)^{p}`) drops an interior `τ.rev` vertex leaving the block
`Fin.append (faceDrop p τ.rev) c`, which telescopes against term 1's front
insertNth co-face double sum in the parent glue.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos seam, AW back
factor). -/
-- Long proof (43 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: face-drop split of the back factor on explicit tuples.
-- * A general lemma to extract, or a construction to fix? No reusable middle.
-- * Suboptimal or circular? Not circular.
theorem negPos_AW_back_faceDrop_split (m : ℕ)
    (τ : Fin (m + 1) → H) (c : Fin 1 → H) :
    (∑ i : Fin (m + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
        MonoidAlgebra.single (faceDrop (H := H) i
          (Fin.append (fun j' : Fin (m + 1) => τ (Fin.rev j')) c :
            Fin (m + 1 + 1) → H)) (1 : k))
      = (Int.negOnePow ((m : ℤ) + 1) : k) •
          MonoidAlgebra.single (fun j : Fin (m + 1) => τ (Fin.rev j)) (1 : k)
        + ∑ p : Fin (m + 1), (Int.negOnePow (p : ℤ) : k) •
            MonoidAlgebra.single
              (Fin.append (faceDrop (H := H) p (fun j' : Fin (m + 1) => τ (Fin.rev j'))) c :
                Fin (m + 1) → H) (1 : k) := by
  -- Trailing-vertex drop removes the seam block `c`, returning the reversed
  -- front block `τ.rev`.
  have hlast :
      faceDrop (H := H) (Fin.last (m + 1))
          (Fin.append (fun j' : Fin (m + 1) => τ (Fin.rev j')) c : Fin (m + 1 + 1) → H)
        = fun j : Fin (m + 1) => τ (Fin.rev j) := by
    funext j
    simp only [faceDrop, Fin.succAbove_last]
    rw [show (j.castSucc : Fin (m + 1 + 1)) = Fin.castAdd 1 j from Fin.ext rfl, Fin.append_left]
  -- Each interior `castSucc`-indexed drop removes an interior `τ.rev` vertex,
  -- leaving the `c`-tail untouched.
  have hint : ∀ p : Fin (m + 1),
      faceDrop (H := H) p.castSucc
          (Fin.append (fun j' : Fin (m + 1) => τ (Fin.rev j')) c : Fin (m + 1 + 1) → H)
        = (Fin.append (faceDrop (H := H) p (fun j' : Fin (m + 1) => τ (Fin.rev j'))) c :
            Fin (m + 1) → H) := by
    intro p
    funext l
    simp only [faceDrop]
    refine Fin.lastCases ?_ (fun m' => ?_) l
    · -- seam vertex `l = last m`: both sides are the `c`-tail.
      rw [Fin.succAbove_castSucc_of_le p (Fin.last m) (Fin.le_last p),
        show ((Fin.last m).succ : Fin (m + 1 + 1)) = Fin.natAdd (m + 1) (0 : Fin 1) from
          Fin.ext (by simp [Fin.val_last]),
        Fin.append_right,
        show (Fin.last m : Fin (m + 1)) = Fin.natAdd m (0 : Fin 1) from
          Fin.ext (by simp [Fin.val_last]),
        Fin.append_right]
    · -- interior vertex `l = castSucc m'`: shift the drop through `p.succAbove`.
      rw [Fin.castSucc_succAbove_castSucc,
        show ((p.succAbove m').castSucc : Fin (m + 1 + 1))
            = Fin.castAdd 1 (p.succAbove m') from Fin.ext rfl,
        Fin.append_left,
        show (m'.castSucc : Fin (m + 1)) = Fin.castAdd 1 m' from Fin.ext rfl,
        Fin.append_left]
      rfl
  rw [Fin.sum_univ_castSucc]
  refine (add_comm _ _).trans ?_
  refine congr_arg₂ (· + ·) ?_ ?_
  · rw [hlast, show ((Fin.last (m + 1) : Fin (m + 1 + 1)) : ℤ) = (m : ℤ) + 1 by
      simp [Fin.val_last]]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hint p, show ((p.castSucc : Fin (m + 1 + 1)) : ℤ) = (p : ℤ) by simp]

/-- **`mixedNegIso` arity reconciliation (KEY sublemma for `-6-1`).**  The two
negative codomain factors `mixedNegIso P (Q+1)` and `mixedNegIso (P+1) Q` have the
SAME total ℤ-degree `-(P+Q+1)` (so `X_{-P-(Q+1)}` and `X_{-(P+1)-Q}` are the same
object up to the `eqToHom` reindex `hX`) but a DIFFERENT `(a,b)` split of the
permutation arity `P+(Q+1) = (P+1)+Q`.  Both unfold (via
`mixedNegIso_inv_single_termIso`) to `termIso` of the shared ℤ-degree composed with
the `termEntries_neg_add` `finCongr`; the only difference is the codomain
`finCongr` reindex, which the `eqToHom_termIso_inv_single'` transport absorbs.
This lemma identifies `mixedNegIso P (Q+1)`'s inverse on `single g 1` (transported
by `hX`) with `mixedNegIso (P+1) Q`'s inverse on the `finCongr`-reindexed tuple, so
the interior `negPos` reversal cancellation (`term1_tRegion` wraps with `P,(Q+1)`,
`term2_rest` wraps with `(P+1),Q`) can be phrased with a single front map `fN`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam,
arity reconciliation). -/
lemma mixedNegIso_arity_reconcile (P Q : ℕ) [NeZero Q]
    (g : Fin (P + (Q + 1)) → H) :
    (eqToHom (show (X).X (-(↑P : ℤ) - ((Q + 1 : ℕ) : ℤ))
          = (X).X (-(↑(P + 1) : ℤ) - (↑Q : ℤ)) by
            rw [show (-(↑P : ℤ) - ((Q + 1 : ℕ) : ℤ))
              = -(↑(P + 1) : ℤ) - (↑Q : ℤ) by push_cast; ring])).hom
        ((mixedNegIso k H P (Q + 1)).inv.hom (MonoidAlgebra.single g (1 : k)))
      = (mixedNegIso k H (P + 1) Q).inv.hom
          (MonoidAlgebra.single
            (fun i => g (finCongr (show (P + 1) + Q = P + (Q + 1) by omega) i))
            (1 : k)) := by
  rw [mixedNegIso_inv_single_termIso, mixedNegIso_inv_single_termIso,
    eqToHom_termIso_inv_single' k H (-(↑P : ℤ) - ((Q + 1 : ℕ) : ℤ))
      (-(↑(P + 1) : ℤ) - (↑Q : ℤ)) (by push_cast; ring)]
  refine congrArg _ (congrArg (fun s => MonoidAlgebra.single s (1 : k)) (funext fun i => ?_))
  congr 1

/-- **Mixed-frame front-insertion c/t-region split of the negPos interior
`term1`** (deliverable (i) of `cup-12-1-2-6-1-3-2-1-2-2-1-3-4`).

The RHS negative `(p+1,q)` neighbour leg (`term1`) of the negPos interior
Alexander–Whitney identity — i.e. the differential
`∂ ⊗ 𝟙` post-composed with `phiNegPos k H P Q` on a domain basis single
`single σ 1` (see `phiNegPos_comp_dTensorOne_mixedDomainIso_inv_single`) — splits,
over the whole insertion double sum inside the front `mixedNegIso P (Q+1)` factor,
into the two neighbour contributions:

* the **c-region** (`LHS_rest`): the AW co-face insertion lands strictly inside
  the negative `σ`-block, matching the parent glue's expanded LHS remainder;
* the **t-region** (`term1_tRegion`): the insertion lands at the seam vertex or
  in the positive `t`-block, in exactly the shape fed to the generic reversal
  cancellation `negPos_AW_hB_reversal_cancel` (the sign `(-1)^{Q+pos}` carried by
  `Fin.natAdd Q pos` supplies the global `(-1)^Q` its `hsign` must absorb).

This is the mixed-frame wrapper of the pure combinatorial split
`groupCohomology.negPos_AW_front_ct_split_pq` (stated in the `P+Q` `mixedNegIso`-domain
frame): `map_add` (linearity of `mixedNegIso.inv`) + `TensorProduct.add_tmul`
distributed over the outer `∑ t`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam, AW
front-insertion c/t split, mixed frame). -/
theorem phiNegPos_dTensorOne_mixedDomainIso_ct_split
    (P Q : ℕ) [NeZero Q] (σ : Fin Q → H) :
    (MonoidalCategory.tensorHom
          ((X).d (-(↑P : ℤ) - (↑Q : ℤ)) (-(↑P : ℤ) - ((Q + 1 : ℕ) : ℤ)))
          (𝟙 ((X).X (↑P : ℤ)))).hom
        ((phiNegPos k H P Q).hom
          ((mixedDomainIso k H Q).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = (∑ t : Fin P → H,
          ((mixedNegIso k H P (Q + 1)).inv.hom
              (∑ pos : Fin Q, ∑ τ : H,
                MonoidAlgebra.single (fun x : Fin (P + Q + 1) =>
                    Fin.append (Fin.insertNth pos.castSucc τ σ) t
                      (finCongr (show P + Q + 1 = (Q + 1) + P by omega) x))
                  ((1 : k) * (-1 : k) ^ ((pos.castSucc : Fin (Q + 1)) : ℕ))))
            ⊗ₜ[k] ((mixedPosIso k H P).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ)) (1 : k))))
        + (∑ t : Fin P → H,
          ((mixedNegIso k H P (Q + 1)).inv.hom
              (∑ pos : Fin (P + 1), ∑ τ : H,
                MonoidAlgebra.single (fun x : Fin (P + Q + 1) =>
                    Fin.append σ (Fin.insertNth pos τ t)
                      (finCongr (show P + Q + 1 = Q + (P + 1) by omega) x))
                  ((1 : k) * (-1 : k) ^ ((Fin.natAdd Q pos : Fin (Q + (P + 1))) : ℕ))))
            ⊗ₜ[k] ((mixedPosIso k H P).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ)) (1 : k)))) := by
  rw [phiNegPos_comp_dTensorOne_mixedDomainIso_inv_single, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  -- Split the front `mixedNegIso` insertion double sum via the pure `P+Q`-frame
  -- combinatorial lemma; `congrArg`/`exact` absorbs the defeq `Fin (P+Q+1) =
  -- Fin (P+(Q+1))` reindex of the `mixedNegIso P (Q+1)` domain.
  rw [← TensorProduct.add_tmul]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  rw [← map_add]
  -- BUMP (B.1): the split lemma is a genuine `Finsupp` identity; cross into `k[·]` first.
  have hsplit := congrArg (MonoidAlgebra.coeffLinearEquiv k).symm
    (negPos_AW_front_ct_split_pq k P Q σ t)
  simp only [map_add, map_sum, MonoidAlgebra.coeffLinearEquiv_symm_apply,
    MonoidAlgebra.ofCoeff_single] at hsplit
  exact congrArg (mixedNegIso k H P (Q + 1)).inv.hom hsplit

omit [Finite H] [DecidableEq H] in
/-- **Interior back faceDrop block-boundary split for the negPos seam
Alexander–Whitney match (multi-vertex generalization of
`negPos_AW_back_faceDrop_split`).**

Interior (`p ≤ -1`, `0 ≤ q`, `p + q ≤ -2`) analog of the corner helper
`negPos_AW_back_faceDrop_split`.  Where the corner helper appends the single
seam block `c : Fin 1` (`Fin.append (τ.rev) c`, i.e. `sigmaLast 1`), the interior
term-2 BACK face-drop sum acts on `Fin.snoc (τ.rev) v` whose trailing vertex
`v : H` is the multi-vertex seam block's last entry `sigmaLast (-(p+q)).toNat d`
(with `(-(p+q)).toNat ≥ 1`, since `p + q ≤ -2`).  This is exactly the back factor
produced by `phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single'` (there
`v = sigmaLast Q σ`), so the parent glue can consume this split directly in the
`Fin.snoc` frame without an `append`/`snoc` reconciliation step.

As in the corner helper the reversed front block `τ.rev` is the LONG block and
the single seam vertex `v` sits behind it, so the clean telescoping split is at
the *trailing* vertex (`Fin.sum_univ_castSucc`): the last face-drop
(`i = Fin.last (m+1)`, sign `(-1)^{m+1}`) removes the seam vertex `v` and returns
the whole reversed block `τ.rev`; each `castSucc`-indexed face (`i = p.castSucc`,
`p : Fin (m+1)`, sign `(-1)^{p}`) drops an interior `τ.rev` vertex leaving the
block `Fin.snoc (faceDrop p τ.rev) v`, which telescopes against term 1's front
insertNth co-face double sum in the parent glue.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam, AW
back factor). -/
theorem negPos_AW_back_faceDrop_split_interior (m : ℕ)
    (τ : Fin (m + 1) → H) (v : H) :
    (∑ i : Fin (m + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
        MonoidAlgebra.single (faceDrop (H := H) i
          (Fin.snoc (fun j' : Fin (m + 1) => τ (Fin.rev j')) v :
            Fin (m + 1 + 1) → H)) (1 : k))
      = (Int.negOnePow ((m : ℤ) + 1) : k) •
          MonoidAlgebra.single (fun j : Fin (m + 1) => τ (Fin.rev j)) (1 : k)
        + ∑ p : Fin (m + 1), (Int.negOnePow (p : ℤ) : k) •
            MonoidAlgebra.single
              (Fin.snoc (faceDrop (H := H) p (fun j' : Fin (m + 1) => τ (Fin.rev j'))) v :
                Fin (m + 1) → H) (1 : k) := by
  -- Trailing-vertex drop removes the seam vertex `v`, returning the reversed
  -- front block `τ.rev`.
  have hlast :
      faceDrop (H := H) (Fin.last (m + 1))
          (Fin.snoc (fun j' : Fin (m + 1) => τ (Fin.rev j')) v : Fin (m + 1 + 1) → H)
        = fun j : Fin (m + 1) => τ (Fin.rev j) := by
    funext j
    simp only [faceDrop, Fin.succAbove_last, Fin.snoc_castSucc]
  -- Each interior `castSucc`-indexed drop removes an interior `τ.rev` vertex,
  -- leaving the seam vertex `v` untouched.
  have hint : ∀ p : Fin (m + 1),
      faceDrop (H := H) p.castSucc
          (Fin.snoc (fun j' : Fin (m + 1) => τ (Fin.rev j')) v : Fin (m + 1 + 1) → H)
        = (Fin.snoc (faceDrop (H := H) p (fun j' : Fin (m + 1) => τ (Fin.rev j'))) v :
            Fin (m + 1) → H) := by
    intro p
    funext l
    simp only [faceDrop]
    refine Fin.lastCases ?_ (fun m' => ?_) l
    · -- seam vertex `l = last m`: both sides are the trailing vertex `v`.
      rw [Fin.snoc_last,
        Fin.succAbove_castSucc_of_le p (Fin.last m) (Fin.le_last p),
        Fin.succ_last, Fin.snoc_last]
    · -- interior vertex `l = castSucc m'`: shift the drop through `p.succAbove`.
      rw [Fin.snoc_castSucc, Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc]
      rfl
  rw [Fin.sum_univ_castSucc]
  refine (add_comm _ _).trans ?_
  refine congr_arg₂ (· + ·) ?_ ?_
  · rw [hlast, show ((Fin.last (m + 1) : Fin (m + 1 + 1)) : ℤ) = (m : ℤ) + 1 by
      simp [Fin.val_last]]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hint p, show ((p.castSucc : Fin (m + 1 + 1)) : ℤ) = (p : ℤ) by simp]

omit [Finite H] [DecidableEq H] in
/-- **Domain-reindexed (`finCongr`) form of `negPos_AW_back_faceDrop_split_interior`.**

The interior positive `(p, q+1)` leg's back face-drop sum arrives — via
`phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single'` — inside the
`termIso (↑(q+1).toNat - 1)` frame, i.e. with each `single`'s point tuple
recomposed with a `finCongr`/`Fin.cast` on the OUTPUT index
(`fun j => faceDrop i (snoc (τ.rev) v) (e j)`), the cast trading the clean
`Fin ((q+1).toNat)` face-drop domain for `Fin (termEntries (↑(q+1).toNat - 1))`.
Those two are propositionally — but not syntactically — equal, so
`negPos_AW_back_faceDrop_split_interior` does not `rw` on that sum directly (the
RUN-8 blocker recorded on `cup-12-1-2-6-1-3-2-1-2-2-1-3`).

This variant carries an arbitrary reindex `e : Fin D → Fin (m + 1)` on every
tuple's output index and follows from the clean split by transporting the whole
identity through the k-linear `Finsupp.lmapDomain` of `g ↦ g ∘ e`
(`mapDomain_single` sends each basis `single g 1` to `single (g ∘ e) 1`).  With
`e := finCongr …` it fires verbatim on the goal's `termIso`-frame back sum.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam, AW
back factor, domain-reindex bridge). -/
theorem negPos_AW_back_faceDrop_split_interior_congr (m : ℕ)
    (τ : Fin (m + 1) → H) (v : H) {D : ℕ} (e : Fin D → Fin (m + 1)) :
    (∑ i : Fin (m + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
        MonoidAlgebra.single (fun j : Fin D => faceDrop (H := H) i
          (Fin.snoc (fun j' : Fin (m + 1) => τ (Fin.rev j')) v :
            Fin (m + 1 + 1) → H) (e j)) (1 : k))
      = (Int.negOnePow ((m : ℤ) + 1) : k) •
          MonoidAlgebra.single (fun j : Fin D => τ (Fin.rev (e j))) (1 : k)
        + ∑ p : Fin (m + 1), (Int.negOnePow (p : ℤ) : k) •
            MonoidAlgebra.single
              (fun j : Fin D =>
                (Fin.snoc (faceDrop (H := H) p (fun j' : Fin (m + 1) => τ (Fin.rev j'))) v :
                  Fin (m + 1) → H) (e j)) (1 : k) := by
  classical
  have h := negPos_AW_back_faceDrop_split_interior (k := k) (H := H) m τ v
  have hmap := congrArg
    (MonoidAlgebra.mapDomainLinearMap k k (fun g : Fin (m + 1) → H => fun j : Fin D => g (e j))) h
  simpa only [map_add, map_sum, map_smul, ma_mapDomainLinearMap_apply,
    MonoidAlgebra.mapDomain_single] using hmap

omit [Finite H] [DecidableEq H] in
/-- **Opaque-block (`Fin.snoc ?w v`) form of `negPos_AW_back_faceDrop_split_interior_congr`.**

Identical content to `negPos_AW_back_faceDrop_split_interior_congr`, but the
reversed front block is carried as an *opaque* function `w : Fin (m + 1) → H`
instead of the concrete `fun j' => τ (Fin.rev j')`.  This is what lets the parent
glue `simp only [·]` the split under the outer `∑ t` binder: matching the goal's
back face-drop sum requires unifying the snoc argument `Fin.snoc ?w v`, and with
`w` a bare metavar (not `?τ (Fin.rev ·)`, a non-Miller pattern) that unification
is first-order and fires.  Derived from the `τ`-form in one move by taking
`τ := fun i => w (Fin.rev i)` and collapsing `Fin.rev (Fin.rev ·)` via
`Fin.rev_rev`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam, AW
back factor, opaque-block domain-reindex bridge). -/
theorem negPos_AW_back_faceDrop_split_interior_congr' (m : ℕ)
    (w : Fin (m + 1) → H) (v : H) {D : ℕ} (e : Fin D → Fin (m + 1)) :
    (∑ i : Fin (m + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
        MonoidAlgebra.single (fun j : Fin D => faceDrop (H := H) i
          (Fin.snoc w v : Fin (m + 1 + 1) → H) (e j)) (1 : k))
      = (Int.negOnePow ((m : ℤ) + 1) : k) •
          MonoidAlgebra.single (fun j : Fin D => w (e j)) (1 : k)
        + ∑ p : Fin (m + 1), (Int.negOnePow (p : ℤ) : k) •
            MonoidAlgebra.single
              (fun j : Fin D =>
                (Fin.snoc (faceDrop (H := H) p w) v :
                  Fin (m + 1) → H) (e j)) (1 : k) := by
  classical
  have h := negPos_AW_back_faceDrop_split_interior_congr (k := k) (H := H) m
    (fun i => w (Fin.rev i)) v e
  simpa only [Fin.rev_rev] using h

/-- **Pre-split form of the interior positive-leg producer
`phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single'`.**

States the identical composite head as `_single'` (with `P := P₀ + 1` in
succ-normal form, as the parent emits it after the seam-arity normalization
`reindexDiag_phiNegPos_arity_congr`), but its RHS has the back face-drop sum
`∑ i : Fin (P₀ + 1 + 1)` ALREADY split — via
`negPos_AW_back_faceDrop_split_interior_congr'` — into its leading trailing-vertex
drop plus the interior rest.  RUN-11 finding on `cup-12-1-2-6-1-3-2-1-2-2-1-3`:
the split cannot fire in the residual goal (the `∑ i` binder-type barrier defeats
`simp`/`rw`/`Finset.sum_congr`), but HERE `σ : Fin Q → H` is a clean variable so
the under-`∑ t` split has writable casts and fires verbatim.  The caller swaps
`_single'` for this `_split` variant in the parent rw chain so `term2` arrives
pre-split, matching `hA`'s (`negPos_AW_lhs_term2_leading_match_interior`) leading
term for the `↑p.negOnePow • term2_leading` cancellation.

blueprint.tex `cup:tate` (proof, negPos interior positive leg, pre-split back
face-drop sum). -/
lemma phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single'_split (P₀ Q : ℕ)
    [NeZero Q] (Cd' : ℤ)
    (hCd : ((↑(P₀ + 1) : ℤ) - 1) = Cd') (he : termEntries Cd' = P₀ + 1)
    (σ : Fin Q → H) :
    (MonoidalCategory.tensorHom
          (𝟙 ((X).X (-(↑(P₀ + 1) : ℤ) - (↑Q : ℤ))))
          ((X).d (↑(P₀ + 1) : ℤ) Cd')).hom
        ((phiNegPos k H (P₀ + 1) Q).hom
          ((mixedDomainIso k H Q).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin (P₀ + 1) → H,
          ((mixedNegIso k H (P₀ + 1) Q).inv.hom (MonoidAlgebra.single
              (fun i => Fin.append σ t (finCongr (Nat.add_comm (P₀ + 1) Q) i)) (1 : k)))
            ⊗ₜ[k] ((termIso k H Cd').inv.hom
              ((Int.negOnePow ((P₀ : ℤ) + 1) : k) •
                  MonoidAlgebra.single
                    (fun j : Fin (termEntries Cd') =>
                      (fun j' : Fin (P₀ + 1) => t (Fin.rev j')) (finCongr he j)) (1 : k)
                + ∑ p : Fin (P₀ + 1), (Int.negOnePow (p : ℤ) : k) •
                    MonoidAlgebra.single
                      (fun j : Fin (termEntries Cd') =>
                        (Fin.snoc (faceDrop (H := H) p (fun j' : Fin (P₀ + 1) => t (Fin.rev j')))
                            (sigmaLast Q σ) : Fin (P₀ + 1) → H) (finCongr he j)) (1 : k))) := by
  rw [phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single' k H (P₀ + 1) Q Cd' hCd σ]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  congr 1
  rw [negPos_AW_back_faceDrop_split_interior_congr' (k := k) (H := H) P₀
    (fun j' : Fin (P₀ + 1) => t (Fin.rev j')) (sigmaLast Q σ) (finCongr he)]

/-- **negPos seam: LHS = `(-1)^n • term2_leading` (Child-A).**

Standalone helper isolating the FIRST of the two genuinely-lossy pieces the
seam Alexander–Whitney match `diagonalφ_chain_negPos_AW_match` reduces to.  It
identifies the mixed-frame seam double sum (front block `Fin.append d t`, back
block `Fin.snoc (t.rev) (sigmaLast 1 d)`) with the scaled *leading* face-drop
piece of term 2 (the `i = Fin.last` summand of
`negPos_AW_back_faceDrop_split`), after the two frame bridges
(`mixedNegIso_inv_single_termIso`, `mixedPosIso_inv_single_termIso`), the RHS
`eqToHom` degree-transport collapses, and the `τ = Fin.cons a t` reindex
(`Fin.consEquiv` on the front block, `d 0 =: a` by `Equiv.funUnique`).  The sign
scaling collapses to `(-1)^n · (-1)^{n+2} = 1`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos seam, AW leading
identification). -/
-- Long proof (41 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: leading-slice identification, explicit tuple matching.
-- * A general lemma to extract, or a construction to fix? Interior case already extracted
--   (`…_interior`).
-- * Suboptimal or circular? Not circular.
theorem negPos_AW_lhs_term2_leading_match (n : ℕ) :
    (∑ d : Fin 1 → H, ∑ t : Fin (n + 1) → H,
        (((mixedNegIso k H (n + 1) 1).inv.hom
            (MonoidAlgebra.single
              (fun i => Fin.append d t (finCongr (Nat.add_comm (n + 1) 1) i)) (1 : k)))
          ⊗ₜ[k] ((mixedPosIso k H (n + 1)).inv.hom
            (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 d)) (1 : k)))))
      = (Int.negOnePow (-((n : ℤ) + 2)) : k) •
          (MonoidalCategory.tensorHom
              (eqToHom (show (X).X (-((n + 2 : ℕ) : ℤ))
                  = (X).X (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) by congr 1; try omega))
              (eqToHom (show (X).X (((n + 1 : ℕ) : ℤ)) = (X).X (((n + 1 : ℕ) : ℤ)) by
                rfl))).hom
            (∑ τ : Fin (n + 2) → H,
              ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i))
                    (1 : k)))
                ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
                  ((Int.negOnePow (((n + 1 : ℕ) : ℤ) + 1) : k) •
                    MonoidAlgebra.single (fun j : Fin (n + 1 + 1) => τ (Fin.rev j)) (1 : k)))) := by
  classical
  -- Sign collapse: `(-1)^{-(n+2)} · (-1)^{(n+1)+1} = (-1)^{n+2} · (-1)^{n+2} = 1`.
  have hsign : (Int.negOnePow (-((n : ℤ) + 2)) : k)
      * (Int.negOnePow (((n + 1 : ℕ) : ℤ) + 1) : k) = 1 := by
    rw [show (-((n : ℤ) + 2)) = -((n + 2 : ℕ) : ℤ) by push_cast; ring, Int.negOnePow_neg,
      show (((n + 1 : ℕ) : ℤ) + 1) = ((n + 2 : ℕ) : ℤ) by push_cast; ring,
      Int.cast_negOnePow_natCast, ← pow_add]
    exact Even.neg_one_pow ⟨n + 2, by ring⟩
  -- Reduce the RHS codomain τ-sum to a plain `termIso`-frame sum.
  conv_rhs => rw [map_sum, Finset.smul_sum,
    ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1 + 1) => H), Fintype.sum_prod_type]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) H).symm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.consEquiv_apply, Equiv.funUnique_symm_apply]
  -- Per-summand (`d = fun _ => a`): bridge the mixed LHS factors, collapse the RHS
  -- transports/signs, then match the two singles.
  rw [mixedNegIso_inv_single_termIso k H (n + 1) 1]
  rw [mixedPosIso_inv_single_termIso k H (n + 1)]
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  rw [eqToHom_termIso_inv_single' k H (-((n + 2 : ℕ) : ℤ)) (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))
      (by push_cast; ring) _]
  simp only [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply]
  rw [map_smul]
  rw [TensorProduct.tmul_smul, smul_smul, hsign, one_smul]
  refine congr_arg₂ (· ⊗ₜ[k] ·)
    (congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_))
    (congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_))
  · -- Front block: `append (fun _ => a) t` reindexes to `cons a t`.
    funext i
    have h1 : Fin.append (uniqueElim a) t
        = (Fin.cons a t : Fin (n + 1 + 1) → H) ∘ Fin.cast (Nat.add_comm 1 (n + 1)) := by
      rw [Fin.append_left_eq_cons]; rfl
    rw [h1]
    simp only [Function.comp_apply]
    congr 1
  · -- Back block: `snoc (t.rev) (sigmaLast 1 (fun _ => a))` = `fun j => (cons a t) (rev j)`.
    funext l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · rw [Fin.snoc_last, Fin.rev_last, Fin.cons_zero]
      rfl
    · rw [Fin.snoc_castSucc, Fin.rev_castSucc, Fin.cons_succ]

/-- **negPos INTERIOR seam: `pos = Fin.last` slice of LHS = `(-1)^p • term2_leading`
(Child-A, multi-vertex).**

Multi-vertex generalization of the corner helper `negPos_AW_lhs_term2_leading_match`
(which handles only the degree-`-1` single-seam-vertex corner, `∑ d : Fin 1`).  For
the interior branch (`p ≤ -1`, `0 ≤ q`, `p + q ≤ -2`) the negative block
`c : Fin (termEntries (p+q+1)) → H` is a genuine multi-vertex tuple, so the LHS
mixed-frame seam double sum is summed over an insertion position
`pos : Fin (termEntries (p+q+1) + 1)`.  Only the LEADING-position slice
(`pos = Fin.last`, which pins the seam vertex `τ` at the top of the negative
block, `sigmaLast (snoc c τ) = τ`) matches `Int.negOnePow p • term2_leading`,
where `term2_leading` is the `i = Fin.last` face-drop piece of term 2 (positive
`(p, q+1)` leg), namely `termIso.inv ((-1)^{q+1} • single (fun j => t j.rev))`.

Proof mirrors the corner helper: frame bridges
(`mixedNegIso_inv_single_termIso`/`mixedPosIso_inv_single_termIso`), the outer
`eqToHom` degree-transport collapses (`eqToHom_termIso_inv_single'`), the sign
collapse `(-1)^{termEntries(p+q+1)} = (-1)^p · (-1)^{q+1}`, and the reindex
`t' = Fin.cons τ t` (`Fin.consEquiv`) combining the seam vertex with `t`; the two
singles then match by `funext` on the front (append/snoc reassociation across the
seam, `Fin.append_left_snoc`) and back (`snoc t.rev τ = (cons τ t).rev`) blocks.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam, AW
leading identification).

Maxheartbeats note: the mixed-frame seam double sum carries deeply-nested
`Fin.append`/`Fin.snoc` reindex bookkeeping (three stacked `finCongr`/`Fin.cast`
transports per factor); the transport API does not fold these into a single
normal form, so the frame bridge + `funext` reassociation needs elaboration
headroom above the default. -/
-- Long proof (87 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: the interior leading-slice tuple match (heartbeat headroom
--   documented above).
-- * A general lemma to extract, or a construction to fix? Single chain, no reusable middle.
-- * Suboptimal or circular? Not circular.
theorem negPos_AW_lhs_term2_leading_match_interior (p q : ℤ) (hq : 0 ≤ q)
    (hs2 : p + q ≤ -2) [NeZero (-(p + q)).toNat] [NeZero (-(p + (q + 1))).toNat]
    [NeZero (q + 1).toNat]
    (c : Fin (termEntries (p + q + 1)) → H) :
    (∑ τ : H,
        (MonoidalCategory.tensorHom
            (eqToHom (congrArg (completeStandardComplex k H).X
              (show -(q.toNat : ℤ) - ((-(p + q)).toNat : ℤ) = p by omega)))
            (eqToHom (congrArg (completeStandardComplex k H).X
              (show (q.toNat : ℤ) = q by omega)))).hom
          ((1 * (-1 : k) ^ ((Fin.last (termEntries (p + q + 1)) :
              Fin (termEntries (p + q + 1) + 1)) : ℕ)) •
            ∑ t : Fin q.toNat → H,
              ((mixedNegIso k H q.toNat (-(p + q)).toNat).inv.hom
                  (MonoidAlgebra.single
                    (fun i => Fin.append
                      (fun i : Fin (-(p + q)).toNat =>
                        (fun j : Fin (termEntries (p + q)) =>
                          (Fin.insertNth (Fin.last (termEntries (p + q + 1))) τ c :
                            Fin (termEntries (p + q + 1) + 1) → H)
                            (finCongr (termEntries_pred_of_le (p + q) hs2) j))
                          (finCongr
                            ((termEntries_neg (-(p + q)).toNat).symm.trans
                              (congrArg termEntries
                                (show (-((-(p + q)).toNat : ℤ)) = p + q by omega))) i))
                      t (finCongr (Nat.add_comm q.toNat (-(p + q)).toNat) i))
                    (1 : k)))
                ⊗ₜ[k] ((mixedPosIso k H q.toNat).inv.hom
                  (MonoidAlgebra.single
                    (Fin.snoc (fun j => t j.rev)
                      (sigmaLast (-(p + q)).toNat
                        (fun i : Fin (-(p + q)).toNat =>
                          (fun j : Fin (termEntries (p + q)) =>
                            (Fin.insertNth (Fin.last (termEntries (p + q + 1))) τ c :
                              Fin (termEntries (p + q + 1) + 1) → H)
                              (finCongr (termEntries_pred_of_le (p + q) hs2) j))
                            (finCongr
                              ((termEntries_neg (-(p + q)).toNat).symm.trans
                                (congrArg termEntries
                                  (show (-((-(p + q)).toNat : ℤ)) = p + q by omega))) i))))
                    (1 : k))))
      = (Int.negOnePow p : k) •
          (MonoidalCategory.tensorHom
              (eqToHom (congrArg (completeStandardComplex k H).X
                (show -((q + 1).toNat : ℤ) - ((-(p + (q + 1))).toNat : ℤ) = p by omega)))
              (eqToHom (congrArg (completeStandardComplex k H).X
                (show ((q + 1).toNat : ℤ) - 1 = q by omega)))).hom
            (∑ t : Fin (q + 1).toNat → H,
              ((mixedNegIso k H (q + 1).toNat (-(p + (q + 1))).toNat).inv.hom
                  (MonoidAlgebra.single
                    (fun i => Fin.append
                      (fun i : Fin (-(p + (q + 1))).toNat =>
                        c (finCongr
                          ((termEntries_neg (-(p + (q + 1))).toNat).symm.trans
                            (congrArg termEntries
                              (show (-((-(p + (q + 1))).toNat : ℤ)) = p + q + 1 by omega))) i))
                      t (finCongr (Nat.add_comm (q + 1).toNat (-(p + (q + 1))).toNat) i))
                    (1 : k)))
                ⊗ₜ[k] ((termIso k H (((q + 1).toNat : ℤ) - 1)).inv.hom
                  ((Int.negOnePow ((q.toNat : ℤ) + 1) : k) •
                    MonoidAlgebra.single
                      (fun j : Fin (termEntries (((q + 1).toNat : ℤ) - 1)) =>
                        t (Fin.rev (finCongr
                          (show termEntries (((q + 1).toNat : ℤ) - 1) = (q + 1).toNat by
                            rw [show (((q + 1).toNat : ℤ) - 1)
                                  = (((q + 1).toNat - 1 : ℕ) : ℤ) by omega,
                              termEntries_ofNat]; omega)
                          j))) (1 : k))))) := by
  classical
  have hq1 : (q + 1).toNat = q.toNat + 1 := by omega
  set e : H × (Fin q.toNat → H) ≃ (Fin (q + 1).toNat → H) :=
    (Fin.consEquiv (fun _ : Fin (q.toNat + 1) => H)).trans
      (Equiv.arrowCongr (finCongr hq1.symm) (Equiv.refl H)) with he
  simp only [map_smul, map_sum, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
    Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  rw [mixedNegIso_inv_single_termIso, mixedNegIso_inv_single_termIso,
    mixedPosIso_inv_single_termIso]
  simp only [map_smul]
  rw [eqToHom_termIso_inv_single' k H (-(q.toNat : ℤ) - ((-(p + q)).toNat : ℤ)) p (by omega),
    eqToHom_termIso_inv_single' k H (q.toNat : ℤ) q (by omega),
    eqToHom_termIso_inv_single' k H
      (-((q + 1).toNat : ℤ) - ((-(p + (q + 1))).toNat : ℤ)) p (by omega),
    eqToHom_termIso_inv_single' k H (((q + 1).toNat : ℤ) - 1) q (by omega)]
  have hte : ((termEntries (p + q + 1) : ℕ) : ℤ) = -(p + q + 1) := by
    rw [show (p + q + 1 : ℤ) = -(((-(p + q + 1)).toNat : ℕ) : ℤ) by omega,
      termEntries_neg_arity _ (by omega)]
    omega
  have hsign : (1 : k) * (-1 : k) ^ ((Fin.last (termEntries (p + q + 1)) :
        Fin (termEntries (p + q + 1) + 1)) : ℕ)
      = (Int.negOnePow p : k) * (Int.negOnePow ((q.toNat : ℤ) + 1) : k) := by
    rw [one_mul, Fin.val_last, ← Int.cast_negOnePow_natCast (R := k), hte, Int.negOnePow_neg,
      show (p + q + 1 : ℤ) = p + ((q.toNat : ℤ) + 1) by omega, Int.negOnePow_add,
      Units.val_mul, Int.cast_mul]
  rw [TensorProduct.tmul_smul, smul_smul, ← hsign]
  refine congr_arg₂ (· • ·) rfl ?_
  refine congr_arg₂ (· ⊗ₜ[k] ·)
    (congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_))
    (congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_))
  · funext i
    rw [he]
    simp only [Fin.insertNth_last', Equiv.trans_apply, finCongr_apply]
    simp only [Fin.append, Fin.addCases, Fin.val_cast, eq_rec_constant, Fin.snoc,
      Fin.castLT, Fin.subNat, Fin.natAdd, Fin.castSucc, Fin.castAdd, Fin.castLE,
      Equiv.arrowCongr_apply, Equiv.coe_refl, finCongr_symm]
    have htep : ((termEntries p : ℕ) : ℤ) = -p := by
      rw [show (p : ℤ) = -(((-p).toNat : ℕ) : ℤ) by omega, termEntries_neg_arity _ (by omega)]
      omega
    have hi : (i : ℕ) < termEntries p := i.isLt
    have hTE : termEntries (p + q + 1) = (-(p + q)).toNat - 1 := by omega
    have hD1 : (-(p + (q + 1))).toNat = (-(p + q)).toNat - 1 := by omega
    split_ifs with h1 h2 h3 h4 h5 <;> (try (exfalso; omega)) <;> (try rfl)
    · rw [cast_eq]
      simp only [Fin.consEquiv_apply, Function.comp_apply, id_eq, finCongr_apply, Fin.cast_mk]
      rw [show (⟨↑i - (-(p + (q + 1))).toNat, by omega⟩ : Fin (q.toNat + 1)) = 0 from
        Fin.ext (by simp only [Fin.val_zero]; omega), Fin.cons_zero]
    · simp only [Fin.consEquiv_apply, Function.comp_apply, id_eq, finCongr_apply, Fin.cast_mk]
      rw [show (⟨↑i - (-(p + (q + 1))).toNat, by omega⟩ : Fin (q.toNat + 1))
            = (⟨↑i - (-(p + q)).toNat, by omega⟩ : Fin q.toNat).succ from
          Fin.ext (by simp only [Fin.val_succ]; omega), Fin.cons_succ]
  · have hrev : (Fin.snoc (fun j : Fin q.toNat => t j.rev) τ : Fin (q.toNat + 1) → H)
        = fun l : Fin (q.toNat + 1) => (Fin.cons τ t : Fin (q.toNat + 1) → H) (Fin.rev l) := by
      funext l
      refine Fin.lastCases ?_ (fun j => ?_) l
      · rw [Fin.snoc_last, Fin.rev_last, Fin.cons_zero]
      · rw [Fin.snoc_castSucc, Fin.rev_castSucc, Fin.cons_succ]
    funext i
    rw [he]
    simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq,
        Function.comp_apply, Fin.consEquiv_apply]
    have hv : sigmaLast (-(p + q)).toNat
        (fun i => (Fin.insertNth (Fin.last (termEntries (p + q + 1))) τ c :
              Fin (termEntries (p + q + 1) + 1) → H)
          ((finCongr (termEntries_pred_of_le (p + q) hs2))
            ((finCongr ((termEntries_neg (-(p + q)).toNat).symm.trans
              (congrArg termEntries (show (-((-(p + q)).toNat : ℤ)) = p + q by omega)))) i)))
        = τ := by
      rw [sigmaLast, Fin.insertNth_last']
      rw [show ((finCongr (termEntries_pred_of_le (p + q) hs2))
            ((finCongr ((termEntries_neg (-(p + q)).toNat).symm.trans
                (congrArg termEntries (show (-((-(p + q)).toNat : ℤ)) = p + q by omega))))
              ⟨(-(p + q)).toNat - 1, by
                have := Nat.pos_of_ne_zero (NeZero.ne (-(p + q)).toNat); omega⟩)
            : Fin (termEntries (p + q + 1) + 1))
          = Fin.last (termEntries (p + q + 1)) from
        Fin.ext (by simp only [finCongr_apply, Fin.val_cast, Fin.val_last]; omega)]
      simp only [Fin.snoc_last]
    rw [hv, hrev]
    dsimp only
    congr 1
    apply Fin.ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_rev, Fin.val_cast]
    omega

/-- **Seam-arity normalization of the interior `term2_leading` frame.**

The leading identification `negPos_AW_lhs_term2_leading_match_interior` emits its
`term2_leading` (the `pos = Fin.last` slice matched against the RHS positive
`(p, q+1)` leg) over the seam arity `P := (q + 1).toNat` — as the `Finset.sum`
binder `∑ t : Fin (q + 1).toNat`, `mixedNegIso (q + 1).toNat`, and
`termIso (↑(q + 1).toNat - 1)`.  The RHS positive leg, once normalized upstream by
`reindexDiag_phiNegPos_arity_congr` (cup-12-1-2-6-1-3-2-1-2-2-1-3-5) and split by
`negPos_AW_back_faceDrop_split_interior`, produces its leading piece over the
succ-normal arity `q.toNat + 1`.  For the shared `↑p.negOnePow • term2_leading` to
cancel between the two sides the arities must agree syntactically.

Since the whole `term2_leading` frame
`(eqToHom ⊗ eqToHom).hom (∑ t : Fin P, mixedNegIso P Qd ⊗ termIso (↑P - 1))` lands
in the *fixed* target `X_p ⊗ X_q` (the outer `eqToHom`s absorb the arity into
proof-irrelevant frames), the arity `P` occurs only in binders/sub-objects whose
contributions collapse under `subst`.  This bridge rewrites the frame from any
arity `P` to an equal arity `P'` (`hPP' : P = P'`), taking the `P`-dependent
degree/`termEntries` witnesses as hypotheses; the caller applies it with
`P := (q + 1).toNat`, `P' := q.toNat + 1` to land `term2_leading` in `+1`-normal
form.  Proved by `subst hPP'` (proof-irrelevant `eqToHom`/`finCongr` frames).

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam, AW
leading identification, seam arity succ-normalization). -/
theorem negPos_AW_term2_leading_arity_congr (p q : ℤ) (Qd : ℕ) [NeZero Qd]
    (P P' : ℕ) (hPP' : P = P')
    (hA : -(↑P : ℤ) - (↑Qd : ℤ) = p) (hB : (↑P : ℤ) - 1 = q)
    (hteP : termEntries ((↑P : ℤ) - 1) = P)
    (hA' : -(↑P' : ℤ) - (↑Qd : ℤ) = p) (hB' : (↑P' : ℤ) - 1 = q)
    (hteP' : termEntries ((↑P' : ℤ) - 1) = P')
    (cBlock : Fin Qd → H) :
    (MonoidalCategory.tensorHom
        (eqToHom (congrArg (completeStandardComplex k H).X hA))
        (eqToHom (congrArg (completeStandardComplex k H).X hB))).hom
      (∑ t : Fin P → H,
        ((mixedNegIso k H P Qd).inv.hom
            (MonoidAlgebra.single
              (fun i => Fin.append cBlock t (finCongr (Nat.add_comm P Qd) i)) (1 : k)))
          ⊗ₜ[k] ((termIso k H ((↑P : ℤ) - 1)).inv.hom
            ((Int.negOnePow ((q.toNat : ℤ) + 1) : k) •
              MonoidAlgebra.single
                (fun j : Fin (termEntries ((↑P : ℤ) - 1)) =>
                  t (Fin.rev (finCongr hteP j))) (1 : k))))
      = (MonoidalCategory.tensorHom
          (eqToHom (congrArg (completeStandardComplex k H).X hA'))
          (eqToHom (congrArg (completeStandardComplex k H).X hB'))).hom
        (∑ t : Fin P' → H,
          ((mixedNegIso k H P' Qd).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append cBlock t (finCongr (Nat.add_comm P' Qd) i)) (1 : k)))
            ⊗ₜ[k] ((termIso k H ((↑P' : ℤ) - 1)).inv.hom
              ((Int.negOnePow ((q.toNat : ℤ) + 1) : k) •
                MonoidAlgebra.single
                  (fun j : Fin (termEntries ((↑P' : ℤ) - 1)) =>
                    t (Fin.rev (finCongr hteP' j))) (1 : k)))) := by
  subst hPP'
  rfl

omit [Group H] [Finite H] [DecidableEq H] in
/-- **Reversal-bijection geometric identity (Child-B crux).**  Under
`p = Fin.rev pos`, the back face-drop of the reversed `insertNth` block returns
the reversed original block: `faceDrop (rev pos) ((insertNth pos ν τ) ∘ rev) =
τ ∘ rev`.  Proved via `Fin.rev_succAbove` + `insertNth_apply_succAbove`.

blueprint.tex `cup:tate` (proof, negPos seam, AW reversal cancellation). -/
private lemma faceDrop_rev_insertNth (n : ℕ) (pos : Fin (n + 1 + 1)) (ν : H)
    (τ : Fin (n + 1) → H) :
    faceDrop (H := H) (Fin.rev pos)
        (fun j' : Fin (n + 1 + 1) =>
          (Fin.insertNth pos ν τ : Fin (n + 1 + 1) → H) (Fin.rev j'))
      = fun j : Fin (n + 1) => τ (Fin.rev j) := by
  funext j
  simp only [faceDrop]
  rw [Fin.rev_succAbove, Fin.rev_rev, Fin.insertNth_apply_succAbove]

/-- **Sign cancellation for the reversal bijection (Child-B crux).**  The
front Alexander–Whitney sign `(1)*(-1)^{pos}` is the negative of the product of
the global `(-1)^n = negOnePow (-(n+2))` factor with the back face-drop sign
`negOnePow (rev pos)`, because `pos + rev pos = n + 1` and `(-1)^{2m} = 1`.

blueprint.tex `cup:tate` (proof, negPos seam, AW reversal sign parity). -/
private lemma negPos_AW_sign (n : ℕ) (pos : Fin (n + 1 + 1)) :
    ((1 : k) * (-1 : k) ^ (pos : ℕ))
      = -((Int.negOnePow (-((n : ℤ) + 2)) : k)
          * (Int.negOnePow ((Fin.rev pos : Fin (n + 1 + 1)) : ℤ) : k)) := by
  have hp : (pos : ℕ) ≤ n + 1 := by have := pos.isLt; omega
  have hrev : ((Fin.rev pos : Fin (n + 1 + 1)) : ℕ) = n + 1 - (pos : ℕ) := by
    rw [Fin.val_rev]; omega
  rw [one_mul,
    show (-((n : ℤ) + 2)) = -(((n + 2 : ℕ) : ℤ)) by push_cast; ring,
    Int.negOnePow_neg,
    show (((Fin.rev pos : Fin (n + 1 + 1)) : ℤ)) = ((n + 1 - (pos : ℕ) : ℕ) : ℤ) by
      rw [hrev],
    Int.cast_negOnePow_natCast, Int.cast_negOnePow_natCast, ← pow_add,
    show (n + 2) + (n + 1 - (pos : ℕ)) = ((pos : ℕ) + 1) + 2 * (n + 1 - (pos : ℕ)) by omega,
    pow_add, pow_mul]
  rw [neg_one_sq, one_pow, mul_one, pow_succ]
  ring

/-- **Reversal bijection for the Child-B Alexander–Whitney cancellation.**
The index bijection underlying the `pos ↦ Fin.rev pos` insertNth/faceDrop
match between term 1 (a `∑ τ : Fin (n+1) ∑ pos : Fin (n+2) ∑ ν : H`) and the
scaled rest of term 2 (a `∑ τ' : Fin (n+2) ∑ p : Fin (n+2)`):
`(τ, pos, ν) ↦ (Fin.insertNth pos ν τ, Fin.rev pos)`, with inverse
`(τ', p) ↦ (Fin.removeNth (Fin.rev p) τ', Fin.rev p, τ' (Fin.rev p))`.

Bijectivity is the standard `insertNth`/`removeNth` round trip
(`Fin.removeNth_insertNth`, `Fin.insertNth_apply_same`,
`Fin.insertNth_self_removeNth`) composed with the involution `Fin.rev_rev`.

blueprint.tex `cup:tate` (proof, negPos seam, AW reversal cancellation). -/
def negPosAWRevEquiv (n : ℕ) :
    ((Fin (n + 1) → H) × Fin (n + 1 + 1) × H) ≃ ((Fin (n + 1 + 1) → H) × Fin (n + 1 + 1)) where
  toFun := fun p => (Fin.insertNth p.2.1 p.2.2 p.1, Fin.rev p.2.1)
  invFun := fun q => (Fin.removeNth (Fin.rev q.2) q.1, Fin.rev q.2, q.1 (Fin.rev q.2))
  left_inv := by
    rintro ⟨τ, pos, ν⟩
    simp only [Fin.rev_rev, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  right_inv := by
    rintro ⟨τ', p⟩
    simp only [Fin.rev_rev, Prod.mk.injEq, and_true]
    exact Fin.insertNth_self_removeNth (Fin.rev p) τ'

omit [DecidableEq H] [Group H] [Finite H] in
/-- Action of the reversal bijection `negPosAWRevEquiv`: insert `ν` at `pos` into `τ`, and
reverse `pos`. -/
theorem negPosAWRevEquiv_apply (n : ℕ) (p : (Fin (n + 1) → H) × Fin (n + 1 + 1) × H) :
    negPosAWRevEquiv (H := H) n p = (Fin.insertNth p.2.1 p.2.2 p.1, Fin.rev p.2.1) :=
  rfl

omit [DecidableEq H] [Group H] in
/-- **Pure reversal-bijection Alexander–Whitney cancellation core (the `hB`
half), abstracted over the two `termIso` codomain frames and the back-block
constructor.**

This is the multi-vertex generalization of the `hB` step inside
`diagonalφ_chain_negPos_AW_match` (the corner two-sided seam match).  It states
and proves — sorry-free — the identity

  `term1 + s • term2_rest = 0`

where `term1` is the neg-leg FRONT insertNth co-face double sum and `term2_rest`
is the non-leading BACK face-drop piece (as produced by
`negPos_AW_back_faceDrop_split`/`negPos_AW_back_faceDrop_split_interior`), matched
term-by-term under the reversal bijection `negPosAWRevEquiv`
`(τ, pos, ν) ↦ (insertNth pos ν τ, rev pos)`.

The genuinely NEW content over the corner `hB` is the *decoupling* from the
specific seam frame: the two codomain factors are abstract `k`-linear maps
`fN`/`fP` out of the vertex-basis free modules, and the shared back block is an
arbitrary constructor `bk : (Fin (N+1) → H) → (Fin (N+1+1) → H)` — so the corner
case instantiates `bk := Fin.append · c` while the negPos INTERIOR case
instantiates the *multi-vertex* `bk := Fin.snoc · v` (the trailing seam vertex
`v = sigmaLast (-(p+q)).toNat d`), reusing the same three sub-tools
(`negPosAWRevEquiv`, `faceDrop_rev_insertNth`, and — via the `hsign` hypothesis —
`negPos_AW_sign`).  The sign hypothesis `hsign` is exactly what `negPos_AW_sign`
proves for `s = Int.negOnePow (-(N+2))`; taking it as a hypothesis frees the
lemma from the exact seam degree so the interior glue can supply it after the
`Int.negOnePow p` degree bookkeeping.

The reversal-bijection matching is frame-agnostic: `faceDrop_rev_insertNth`
collapses the reversed `insertNth` back block to `τ.rev` regardless of `bk`, and
the front `insertNth pos ν τ` block matches on the nose.

blueprint.tex `cup:tate` (proof, negPos interior seam, AW reversal cancellation). -/
-- Long proof (53 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: reversal-bijection cancellation on explicit tuples.
-- * A general lemma to extract, or a construction to fix? No reusable middle.
-- * Suboptimal or circular? Not circular.
theorem negPos_AW_hB_reversal_cancel {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
    (N : ℕ)
    (fN : (MonoidAlgebra k (Fin (N + 1 + 1) → H)) →ₗ[k] M₁)
    (fP : (MonoidAlgebra k (Fin (N + 1 + 1) → H)) →ₗ[k] M₂)
    (bk : (Fin (N + 1) → H) → (Fin (N + 1 + 1) → H))
    (s : k)
    (hsign : ∀ pos : Fin (N + 1 + 1),
      ((1 : k) * (-1 : k) ^ (pos : ℕ))
        = -(s * (Int.negOnePow ((Fin.rev pos : Fin (N + 1 + 1)) : ℤ) : k))) :
    (∑ τ : Fin (N + 1) → H,
        (fN (∑ pos : Fin (N + 1 + 1), ∑ ν : H,
              MonoidAlgebra.single (Fin.insertNth pos ν τ)
                ((1 : k) * (-1 : k) ^ (pos : ℕ)))
          ⊗ₜ[k] fP (MonoidAlgebra.single (bk (fun j => τ (Fin.rev j))) (1 : k))
          : TensorProduct k M₁ M₂))
      + s • (∑ τ' : Fin (N + 1 + 1) → H,
          (fN (MonoidAlgebra.single τ' (1 : k))
            ⊗ₜ[k] fP (∑ p : Fin (N + 1 + 1),
              MonoidAlgebra.single (bk (faceDrop (H := H) p (fun j => τ' (Fin.rev j))))
                (Int.negOnePow (p : ℤ) : k))))
      = 0 := by
  classical
  -- Distribute `term1` into a product-indexed sum in the clean frame.
  have hT1 :
      (∑ τ : Fin (N + 1) → H,
          (fN (∑ pos : Fin (N + 1 + 1), ∑ ν : H,
                MonoidAlgebra.single (Fin.insertNth pos ν τ)
                  ((1 : k) * (-1 : k) ^ (pos : ℕ)))
            ⊗ₜ[k] fP (MonoidAlgebra.single (bk (fun j => τ (Fin.rev j))) (1 : k))
            : TensorProduct k M₁ M₂))
        = ∑ z : (Fin (N + 1) → H) × Fin (N + 1 + 1) × H,
            (fN (MonoidAlgebra.single (Fin.insertNth z.2.1 z.2.2 z.1)
                  ((1 : k) * (-1 : k) ^ ((z.2.1 : Fin (N + 1 + 1)) : ℕ)))
              ⊗ₜ[k] fP (MonoidAlgebra.single (bk (fun j => z.1 (Fin.rev j))) (1 : k))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fintype.sum_prod_type, map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun pos _ => ?_
    rw [map_sum, TensorProduct.sum_tmul]
  -- Distribute `term2_rest` into a product-indexed sum in the clean frame.
  have hT2 :
      (∑ τ' : Fin (N + 1 + 1) → H,
          (fN (MonoidAlgebra.single τ' (1 : k))
            ⊗ₜ[k] fP (∑ p : Fin (N + 1 + 1),
              MonoidAlgebra.single (bk (faceDrop (H := H) p (fun j => τ' (Fin.rev j))))
                (Int.negOnePow (p : ℤ) : k))
            : TensorProduct k M₁ M₂))
        = ∑ w : (Fin (N + 1 + 1) → H) × Fin (N + 1 + 1),
            (fN (MonoidAlgebra.single w.1 (1 : k))
              ⊗ₜ[k] fP (MonoidAlgebra.single
                (bk (faceDrop (H := H) w.2 (fun j => w.1 (Fin.rev j))))
                (Int.negOnePow ((w.2 : Fin (N + 1 + 1)) : ℤ) : k))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [map_sum, TensorProduct.tmul_sum]
  -- Reindex `term2_rest` by the reversal bijection and match term-by-term.
  rw [add_eq_zero_iff_eq_neg, hT1, hT2, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_bijective (negPosAWRevEquiv (H := H) N)
    (negPosAWRevEquiv (H := H) N).bijective _ _ (fun z => ?_)
  -- Per-pair cancellation: pull the front sign of `term1` and the back sign of
  -- `term2_rest` out as scalars, identify the opposite signs via `hsign`, and
  -- collapse the reversed `insertNth` back block via `faceDrop_rev_insertNth`.
  rw [negPosAWRevEquiv_apply]
  rw [← ma_smul_single_one _ ((1 : k) * (-1 : k) ^ (z.2.1 : ℕ)),
    map_smul, ← TensorProduct.smul_tmul', hsign z.2.1,
    ← ma_smul_single_one _
      (Int.negOnePow ((Fin.rev z.2.1 : Fin (N + 1 + 1)) : ℤ) : k),
    map_smul, TensorProduct.tmul_smul, smul_smul, ← neg_smul]
  congr 1
  refine congr_arg₂ (· ⊗ₜ[k] ·)
    (congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) rfl))
    (congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_))
  -- BACK factors: the reversed `insertNth` face-drop returns `τ.rev`.
  rw [faceDrop_rev_insertNth]

/-- The main case `P = N + 1` of `negPos_AW_interior_term1_tRegion_cancel`. -/
-- Long proof (119 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Already extracted from `negPos_AW_interior_term1_tRegion_cancel` (the
--   `P = N + 1` case).
-- * A general lemma to extract, or a construction to fix? Necessary: front/back map identification
--   and `(-1)^Q` sign bookkeeping before `negPos_AW_hB_reversal_cancel`; each step used once.
-- * Suboptimal or circular? Not circular.
private lemma negPos_AW_interior_term1_tRegion_cancel_succ (N Q : ℕ) [NeZero Q] (σ : Fin Q → H) :
    (∑ t : Fin (N + 1) → H,
        ((mixedNegIso k H (N + 1) (Q + 1)).inv.hom
            (∑ pos : Fin (N + 1 + 1), ∑ τ : H,
              MonoidAlgebra.single (fun x : Fin (N + 1 + Q + 1) =>
                  Fin.append σ (Fin.insertNth pos τ t)
                    (finCongr (show (N + 1) + Q + 1 = Q + (N + 1 + 1) by omega) x))
                ((1 : k) * (-1 : k) ^ ((Fin.natAdd Q pos : Fin (Q + (N + 1 + 1))) : ℕ))))
          ⊗ₜ[k] ((mixedPosIso k H (N + 1)).inv.hom
            (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ)) (1 : k))))
      + (Int.negOnePow (-(↑(N + 1) : ℤ) - ((Q + 1 : ℕ) : ℤ)) : k) •
        (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (-(↑(N + 1 + 1) : ℤ) - (↑Q : ℤ))
                = (X).X (-(↑(N + 1) : ℤ) - ((Q + 1 : ℕ) : ℤ)) by congr 1; push_cast; ring))
            (eqToHom (show (X).X (((↑(N + 1 + 1) : ℤ)) - 1) = (X).X (↑(N + 1) : ℤ) by
                congr 1; push_cast; ring))).hom
          (∑ t : Fin (N + 1 + 1) → H,
            ((mixedNegIso k H (N + 1 + 1) Q).inv.hom (MonoidAlgebra.single
                (fun i => Fin.append σ t (finCongr (Nat.add_comm (N + 1 + 1) Q) i)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((↑(N + 1 + 1) : ℤ) - 1)).inv.hom
                (∑ p_1 : Fin (N + 1 + 1), (Int.negOnePow (p_1 : ℤ) : k) •
                  MonoidAlgebra.single
                    (fun j : Fin (termEntries ((↑(N + 1 + 1) : ℤ) - 1)) =>
                      (Fin.snoc (faceDrop (H := H) p_1
                          (fun j' : Fin (N + 1 + 1) => t (Fin.rev j'))) (sigmaLast Q σ)
                        : Fin (N + 1 + 1) → H)
                        (finCongr (show termEntries ((↑(N + 1 + 1) : ℤ) - 1) = (N + 1) + 1 by
                          rw [show ((↑(N + 1 + 1) : ℤ) - 1) = ((N + 1 : ℕ) : ℤ) by push_cast; ring,
                            termEntries_ofNat]) j)) (1 : k))))
      = 0 := by
  -- MAIN `P = N + 1 ≥ 1`: reduce to `negPos_AW_hB_reversal_cancel` per the route
  -- above (front/back map identification + `(-1)^Q` sign bookkeeping).
  -- Shared front/back maps and back-block constructor for the abstract core.
  -- BUMP (B.1/A.1): `set` here `whnf`-timed out abstracting the `k[·]`-carrier composite
  -- over the goal; introduce `fN` without abstracting (same `hfN : fN = …`).
  obtain ⟨fN, hfN⟩ : ∃ fN, fN = (Rep.Hom.hom (mixedNegIso k H (N + 1) (Q + 1)).inv).toLinearMap ∘ₗ
      MonoidAlgebra.mapDomainLinearMap k k
        (fun (θ : Fin (N + 1 + 1) → H) (x : Fin (N + 1 + Q + 1)) =>
          Fin.append σ θ (finCongr (show N + 1 + Q + 1 = Q + (N + 1 + 1) by omega) x)) :=
    ⟨_, rfl⟩
  set fP := (Rep.Hom.hom (mixedPosIso k H (N + 1)).inv).toLinearMap with hfP
  set bk : (Fin (N + 1) → H) → (Fin (N + 1 + 1) → H) :=
    fun z => Fin.snoc z (sigmaLast Q σ) with hbk
  -- The abstract reversal-cancellation core at these data (sorry-free, `-3-3`).
  -- BUMP (A.1): giving `s` explicitly made the unifier re-check it against the copy in
  -- `negPos_AW_sign` and time out; let it be read off `hsign` instead.
  have hlem := negPos_AW_hB_reversal_cancel (k := k) (H := H) N fN fP bk
    _ (negPos_AW_sign (k := k) N)
  -- (a) `term1_tRegion` in the abstract front/back frame, `(-1)^Q` pulled out.
  have hA :
      (∑ t : Fin (N + 1) → H,
          ((mixedNegIso k H (N + 1) (Q + 1)).inv.hom
              (∑ pos : Fin (N + 1 + 1), ∑ τ : H,
                MonoidAlgebra.single (fun x : Fin (N + 1 + Q + 1) =>
                    Fin.append σ (Fin.insertNth pos τ t)
                      (finCongr (show N + 1 + Q + 1 = Q + (N + 1 + 1) by omega) x))
                  ((1 : k) * (-1 : k) ^ ((Fin.natAdd Q pos : Fin (Q + (N + 1 + 1))) : ℕ))))
            ⊗ₜ[k] ((mixedPosIso k H (N + 1)).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ)) (1 : k))))
        = (-1 : k) ^ Q •
          (∑ τ : Fin (N + 1) → H,
            (fN (∑ pos : Fin (N + 1 + 1), ∑ ν : H,
                  MonoidAlgebra.single (Fin.insertNth pos ν τ)
                    ((1 : k) * (-1 : k) ^ (pos : ℕ)))
              ⊗ₜ[k] fP (MonoidAlgebra.single (bk (fun j => τ (Fin.rev j))) (1 : k)))) := by
    -- blueprint.tex cup:tate (proof, negPos interior seam, term1 t-region
    -- front/back frame identification): pure `term1` sign + `mapDomain` glue.
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [TensorProduct.smul_tmul']
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
    · -- FRONT factor: `mapDomain` the seam-append, `(-1)^Q` absorbs `Fin.natAdd Q pos`.
      rw [hfN, LinearMap.coe_comp, Function.comp_apply, ← map_smul,
        ← Representation.IntertwiningMap.toLinearMap_apply]
      congr 1
      simp only [map_sum, ma_mapDomainLinearMap_apply, MonoidAlgebra.mapDomain_single,
        Finset.smul_sum, MonoidAlgebra.smul_single, smul_eq_mul]
      refine Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun ν _ => ?_
      congr 1
      simp only [Fin.val_natAdd, one_mul, pow_add]
    · -- BACK factor: defeq up to `j.rev = Fin.rev j` and the `bk`/`fP` unfolds.
      rw [hfP, hbk, Representation.IntertwiningMap.toLinearMap_apply]
  -- (b) the framed `term2_rest` in the abstract front/back frame.
  have hB :
      (MonoidalCategory.tensorHom
          (eqToHom (show (X).X (-(↑(N + 1 + 1) : ℤ) - (↑Q : ℤ))
              = (X).X (-(↑(N + 1) : ℤ) - ((Q + 1 : ℕ) : ℤ)) by congr 1; push_cast; ring))
          (eqToHom (show (X).X (((↑(N + 1 + 1) : ℤ)) - 1) = (X).X (↑(N + 1) : ℤ) by
              congr 1; push_cast; ring))).hom
        (∑ t : Fin (N + 1 + 1) → H,
          ((mixedNegIso k H (N + 1 + 1) Q).inv.hom (MonoidAlgebra.single
              (fun i => Fin.append σ t (finCongr (Nat.add_comm (N + 1 + 1) Q) i)) (1 : k)))
            ⊗ₜ[k] ((termIso k H ((↑(N + 1 + 1) : ℤ) - 1)).inv.hom
              (∑ p_1 : Fin (N + 1 + 1), (Int.negOnePow (p_1 : ℤ) : k) •
                MonoidAlgebra.single
                  (fun j : Fin (termEntries ((↑(N + 1 + 1) : ℤ) - 1)) =>
                    (Fin.snoc (faceDrop (H := H) p_1
                        (fun j' : Fin (N + 1 + 1) => t (Fin.rev j'))) (sigmaLast Q σ)
                      : Fin (N + 1 + 1) → H)
                      (finCongr (show termEntries ((↑(N + 1 + 1) : ℤ) - 1) = N + 1 + 1 by
                        rw [show ((↑(N + 1 + 1) : ℤ) - 1) = ((N + 1 : ℕ) : ℤ) by push_cast; ring,
                          termEntries_ofNat]) j)) (1 : k))))
        = (∑ τ' : Fin (N + 1 + 1) → H,
            (fN (MonoidAlgebra.single τ' (1 : k))
              ⊗ₜ[k] fP (∑ p : Fin (N + 1 + 1),
                MonoidAlgebra.single (bk (faceDrop (H := H) p (fun j => τ' (Fin.rev j))))
                  (Int.negOnePow (p : ℤ) : k)))) := by
    -- Push the parent codomain `eqToHom ⊗ eqToHom` frame through `∑`/`⊗ₜ`.
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
    · -- FRONT: `mixedNegIso_arity_reconcile` brings `term2_rest`'s front into `fN`.
      have hrec := congrArg (fun y => (Rep.Hom.hom (eqToHom
            (show (X).X (-(↑(N + 1 + 1) : ℤ) - (↑Q : ℤ))
                = (X).X (-(↑(N + 1) : ℤ) - ((Q + 1 : ℕ) : ℤ)) by
                  congr 1; push_cast; ring))) y)
        (mixedNegIso_arity_reconcile (k := k) (H := H) (N + 1) Q
          (fun x : Fin (N + 1 + Q + 1) => Fin.append σ t
            (finCongr (show N + 1 + Q + 1 = Q + (N + 1 + 1) by omega) x)))
      dsimp only at hrec
      rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, eqToHom_trans,
        eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply] at hrec
      rw [hfN]
      simp only [LinearMap.comp_apply, ma_mapDomainLinearMap_apply,
          MonoidAlgebra.mapDomain_single,
        Representation.IntertwiningMap.toLinearMap_apply]
      rw [hrec]
      refine congrArg _ (congrArg _
        (congrArg (fun s => MonoidAlgebra.single s (1 : k)) (funext fun i => ?_)))
      exact congrArg (Fin.append σ t) (Fin.ext (by simp))
    · -- BACK: `eqToHom_termIso_inv_single'` bridges `term2_rest`'s back into `fP`.
      rw [hfP]
      simp only [hbk, map_sum, map_smul, Representation.IntertwiningMap.toLinearMap_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [eqToHom_termIso_inv_single' (k := k) (H := H) ((↑(N + 1 + 1) : ℤ) - 1)
          (↑(N + 1) : ℤ) (by push_cast; ring), mixedPosIso_inv_single_termIso,
        ← ma_smul_single_one _ (Int.negOnePow (p : ℤ) : k), map_smul]
      congr 1
  -- (c) sign bookkeeping: the interior seam scalar factors as `(-1)^Q · s`.
  have hscalar : (Int.negOnePow (-(↑(N + 1) : ℤ) - ((Q + 1 : ℕ) : ℤ)) : k)
      = (-1 : k) ^ Q * (Int.negOnePow (-(↑N + 2) : ℤ) : k) := by
    rw [show (-(↑(N + 1) : ℤ) - ((Q + 1 : ℕ) : ℤ)) = -(((N + Q + 2 : ℕ)) : ℤ) by push_cast; ring,
      show (-(↑N + 2 : ℤ)) = -(((N + 2 : ℕ)) : ℤ) by push_cast; ring,
      Int.negOnePow_neg, Int.negOnePow_neg,
      Int.cast_negOnePow_natCast, Int.cast_negOnePow_natCast, ← pow_add,
      show N + Q + 2 = Q + (N + 2) by omega]
  -- Assemble: `(-1)^Q • (term1_abstract + s • term2_abstract) = (-1)^Q • 0 = 0`.
  rw [hA, hscalar, hB, mul_smul, ← smul_add, hlem, smul_zero]

/-- **negPos INTERIOR step 3: the `term1`-tRegion / `term2`-rest reversal
cancellation** (`cup-12-1-2-6-1-3-2-1-2-2-1-3-6-1`).

Standalone helper isolating the second of the two genuinely-lossy pieces the
interior `negPos` Alexander–Whitney match reduces to (the first being the leading
identification `negPos_AW_lhs_term2_leading_match_interior`).  It states that the
`t`-region slice of the negative `(p+1,q)` leg's front-insertion double sum
(`term1_tRegion`, the SECOND summand of `phiNegPos_dTensorOne_mixedDomainIso_ct_split`)
cancels the `↑p.negOnePow`-scaled non-leading BACK face-drop rest of the positive
`(p,q+1)` leg (`term2_rest`, the `∑ p_1` piece of
`phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single'_split`), once the two are
brought into the common codomain frame.  Here `P := q.toNat`,
`Q := (-(p+(q+1))).toNat`, `p := -P-(Q+1)`, `q := P`, and `σ : Fin Q → H` is kept a
FREE variable (the seam tuple `c` is substituted at the call site), so the parent
glue `-6-2` can cite this by name.

ROUTE (recorded for the proof; the `mixedNegIso` arity reconciliation
`mixedNegIso_arity_reconcile` — the KEY sublemma — is already landed).  For
`P = N + 1 ≥ 1` this is `negPos_AW_hB_reversal_cancel` (`-3-3`) with `fN` the
shared front map (term1 and, via `mixedNegIso_arity_reconcile`, `term2_rest`'s
framed front), `fP` the shared back map (`mixedPosIso P .inv = termIso P .inv`),
`bk z := Fin.snoc z (sigmaLast Q σ)`, `s := ↑p.negOnePow` with the global `(-1)^Q`
from `Fin.natAdd Q pos` absorbed by `negPos_AW_sign`.  The EDGE `q.toNat = 0`
(`P = 0`) needs a separate degenerate `Fin 1` argument.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos interior seam,
reversal cancellation). -/
-- Long proof (61 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: case split `P = 0` / `P = N + 1`; the main case is a
--   separate lemma.
-- * A general lemma to extract, or a construction to fix? Extraction done (`…_succ`).
-- * Suboptimal or circular? Not circular.
lemma negPos_AW_interior_term1_tRegion_cancel (P Q : ℕ) [NeZero Q] (σ : Fin Q → H) :
    (∑ t : Fin P → H,
        ((mixedNegIso k H P (Q + 1)).inv.hom
            (∑ pos : Fin (P + 1), ∑ τ : H,
              MonoidAlgebra.single (fun x : Fin (P + Q + 1) =>
                  Fin.append σ (Fin.insertNth pos τ t)
                    (finCongr (show P + Q + 1 = Q + (P + 1) by omega) x))
                ((1 : k) * (-1 : k) ^ ((Fin.natAdd Q pos : Fin (Q + (P + 1))) : ℕ))))
          ⊗ₜ[k] ((mixedPosIso k H P).inv.hom
            (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast Q σ)) (1 : k))))
      + (Int.negOnePow (-(↑P : ℤ) - ((Q + 1 : ℕ) : ℤ)) : k) •
        (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (-(↑(P + 1) : ℤ) - (↑Q : ℤ))
                = (X).X (-(↑P : ℤ) - ((Q + 1 : ℕ) : ℤ)) by congr 1; push_cast; ring))
            (eqToHom (show (X).X (((↑(P + 1) : ℤ)) - 1) = (X).X (↑P : ℤ) by
                congr 1; push_cast; ring))).hom
          (∑ t : Fin (P + 1) → H,
            ((mixedNegIso k H (P + 1) Q).inv.hom (MonoidAlgebra.single
                (fun i => Fin.append σ t (finCongr (Nat.add_comm (P + 1) Q) i)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((↑(P + 1) : ℤ) - 1)).inv.hom
                (∑ p_1 : Fin (P + 1), (Int.negOnePow (p_1 : ℤ) : k) •
                  MonoidAlgebra.single
                    (fun j : Fin (termEntries ((↑(P + 1) : ℤ) - 1)) =>
                      (Fin.snoc (faceDrop (H := H) p_1
                          (fun j' : Fin (P + 1) => t (Fin.rev j'))) (sigmaLast Q σ)
                        : Fin (P + 1) → H)
                        (finCongr (show termEntries ((↑(P + 1) : ℤ) - 1) = P + 1 by
                          rw [show ((↑(P + 1) : ℤ) - 1) = ((P : ℕ) : ℤ) by push_cast; ring,
                            termEntries_ofNat]) j)) (1 : k))))
      = 0 := by
  classical
  -- The two summand families cancel by the reversal bijection
  -- `negPosAWRevEquiv`, but that bijection (front block `τ : Fin (N+1)`,
  -- positions `Fin (N+1+1)`) needs `P = N + 1 ≥ 1`.  Split on `P`:
  --  * `P = N + 1`: instantiate the abstract reversal-cancellation core
  --    `negPos_AW_hB_reversal_cancel` (front map `fN` = `mixedNegIso (N+1) (Q+1)`
  --    inv precomposed with the seam-append `mapDomain`, reconciling `term2_rest`'s
  --    `mixedNegIso (N+2) Q` front via the landed `mixedNegIso_arity_reconcile`;
  --    back map `fP` = `mixedPosIso (N+1)` inv; `bk z := Fin.snoc z (sigmaLast Q σ)`;
  --    scalar via `negPos_AW_sign` after absorbing the `(-1)^Q` from `Fin.natAdd Q pos`).
  --  * `P = 0`: `negPosAWRevEquiv` does not apply (no `N+1+1` room); a separate
  --    degenerate `Fin 1` argument is required.
  rcases P with _ | N
  · -- EDGE `P = 0` (allowed interior, e.g. `p = -2, q = 0`): degenerate `Fin 1`
    -- reversal, handled by a direct single-term argument.  The abstract core
    -- `negPos_AW_hB_reversal_cancel` needs `N + 1 = P ≥ 1`, so it does NOT apply
    -- here.  With `P = 0` the front block `t : Fin 0 → H` is the empty tuple, both
    -- `∑ pos : Fin 1` (front co-face insertion) and `∑ p_1 : Fin 1` (back
    -- face-drop) are single terms, and `Fin.rev` on `Fin 1` is the identity, so the
    -- reversal bijection degenerates to a direct term-by-term match.  The two legs
    -- are brought into the common `termIso` frame (`mixedNegIso_inv_single_termIso`,
    -- `mixedPosIso_inv_single_termIso`, the seam frame absorbed by
    -- `eqToHom_termIso_inv_single'`), the sign parity is
    -- `(1)·(-1)^Q = -(negOnePow (-(Q+1)))` (the degenerate `negPos_AW_sign`), and the
    -- degenerate front insertion `insertNth 0 (t 0) ![]` is just the tuple `t`.
    rw [add_eq_zero_iff_eq_neg]
    rw [Fintype.sum_unique]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_natAdd, Fin.val_zero,
      Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, Nat.cast_zero]
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [map_sum, TensorProduct.sum_tmul, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin (0 + 1)) H) _ _ (fun t => ?_)).symm
    rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
      mixedNegIso_inv_single_termIso, mixedNegIso_inv_single_termIso,
      mixedPosIso_inv_single_termIso]
    rw [eqToHom_termIso_inv_single' k H (((0 + 1 : ℕ) : ℤ) - 1) ((0 : ℕ) : ℤ) (by norm_num),
      eqToHom_termIso_inv_single' k H (-((0 + 1 : ℕ) : ℤ) - ((Q : ℕ) : ℤ))
        (-((0 : ℕ) : ℤ) - ((Q + 1 : ℕ) : ℤ)) (by push_cast; ring)]
    simp only [neg_zero, zero_sub]
    rw [← ma_smul_single_one _ ((1 : k) * (-1 : k) ^ Q)]
    rw [map_smul, TensorProduct.smul_tmul']
    have hsc : (1 : k) * (-1 : k) ^ Q
        = -((Int.negOnePow (-(↑(Q + 1) : ℤ)) : ℤ) : k) := by
      rw [Int.negOnePow_neg, Int.cast_negOnePow_natCast]
      ring
    rw [hsc, neg_smul, ← TensorProduct.neg_tmul]
    congr 1
    congr 1
    congr 1
    congr 1
    congr 1
    funext i
    have ht : (Fin.insertNth 0 ((Equiv.funUnique (Fin (0 + 1)) H) t) default
          : Fin (0 + 1) → H) = t := by
      funext j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [Fin.insertNth_apply_same, Equiv.funUnique]
      exact congrArg t (Subsingleton.elim _ _)
    rw [ht]
    congr 1
  · exact negPos_AW_interior_term1_tRegion_cancel_succ k H N Q σ

/-- The *rest* half of `diagonalφ_chain_negPos_AW_match`: term 1 cancels the scaled rest of
term 2 under the `pos ↦ Fin.rev pos` insertNth/faceDrop reversal bijection. -/
-- Long proof (114 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Already extracted (rest half of `diagonalφ_chain_negPos_AW_match`).
-- * A general lemma to extract, or a construction to fix? Necessary: two transport strips and the
--   reversal reindex; the per-pair cancellation is `negPos_AW_hB_reversal_cancel`.
-- * Suboptimal or circular? Not circular.
private theorem diagonalφ_chain_negPos_AW_match_rest (n : ℕ)
    (c : Fin (termEntries (0 : ℤ)) → H) :
    (MonoidalCategory.tensorHom
          (eqToHom (show (X).X (Int.negSucc (n + 1))
              = (X).X (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) by
            congr 1; try omega))
          (eqToHom (show (X).X (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))
              = (X).X (((n + 1 : ℕ) : ℤ)) by congr 1; try omega))).hom
        (∑ τ : Fin (n + 1) → H,
        ((termIso k H (Int.negSucc (n + 1))).inv.hom
            (∑ pos : Fin (n + 1 + 1), ∑ ν : H,
              MonoidAlgebra.single
                (Fin.insertNth pos ν
                  (fun i => τ (finCongr (termEntries_neg_arity (n + 1) (by omega)) i)))
                ((1 : k) * (-1 : k) ^ (pos : ℕ))))
          ⊗ₜ[k] ((termIso k H (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))).inv.hom
            (MonoidAlgebra.single
              (fun i => Fin.append (fun j => τ (Fin.rev j)) c
                (finCongr (termEntries_add_right_arity 0 (n + 1)) i)) (1 : k))))
      + (Int.negOnePow (-((n : ℤ) + 2)) : k) •
          (MonoidalCategory.tensorHom
              (eqToHom (show (X).X (-((n + 2 : ℕ) : ℤ))
                  = (X).X (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) by congr 1; try omega))
              (eqToHom (show (X).X (((n + 1 : ℕ) : ℤ)) = (X).X (((n + 1 : ℕ) : ℤ)) by
                rfl))).hom
            (∑ τ : Fin (n + 2) → H,
              ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i))
                    (1 : k)))
                ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
                  (∑ p : Fin (n + 1 + 1), (Int.negOnePow (p : ℤ) : k) •
                    MonoidAlgebra.single
                      (Fin.append
                        (faceDrop (H := H) p (fun j' : Fin (n + 1 + 1) => τ (Fin.rev j'))) c :
                        Fin (n + 1 + 1) → H) (1 : k)))) = 0 := by
  classical
  rw [add_eq_zero_iff_eq_neg]
  -- Term 1: strip the transport and distribute the front insertion double sum,
  -- producing a product-indexed sum in the clean common frame.
  have hT1 :
      (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (Int.negSucc (n + 1))
                = (X).X (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) by
              congr 1; try omega))
            (eqToHom (show (X).X (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))
                = (X).X (((n + 1 : ℕ) : ℤ)) by congr 1; try omega))).hom
          (∑ τ : Fin (n + 1) → H,
          ((termIso k H (Int.negSucc (n + 1))).inv.hom
              (∑ pos : Fin (n + 1 + 1), ∑ ν : H,
                MonoidAlgebra.single
                  (Fin.insertNth pos ν
                    (fun i => τ (finCongr (termEntries_neg_arity (n + 1) (by omega)) i)))
                  ((1 : k) * (-1 : k) ^ (pos : ℕ))))
            ⊗ₜ[k] ((termIso k H (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append (fun j => τ (Fin.rev j)) c
                  (finCongr (termEntries_add_right_arity 0 (n + 1)) i)) (1 : k))))
        = ∑ z : (Fin (n + 1) → H) × Fin (n + 1 + 1) × H,
              ((termIso k H (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (fun i => (Fin.insertNth z.2.1 z.2.2
                      (fun j => z.1 (finCongr (termEntries_neg_arity (n + 1) (by omega)) j))
                      : Fin (termEntries (Int.negSucc (n + 1))) → H)
                      (Fin.cast (by congr 1) i))
                    ((1 : k) * (-1 : k) ^ ((z.2.1 : Fin (n + 1 + 1)) : ℕ)))
                ⊗ₜ[k] (termIso k H (((n + 1 : ℕ) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (fun i => (fun i => Fin.append (fun j => z.1 (Fin.rev j)) c
                      (finCongr (termEntries_add_right_arity 0 (n + 1)) i))
                      (Fin.cast (by congr 1; omega) i)) (1 : k))) := by
    simp only [Fintype.sum_prod_type]
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [eqToHom_tensor_termIso_inv_single k H (Int.negSucc (n + 1))
          (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))
          (((n + 1 : ℕ) : ℤ)) (by omega) (by omega) _
          ((1 : k) * (-1 : k) ^ (pos : ℕ)) _ (1 : k)]
  -- Term 2 remainder: strip its transport and distribute the back face-drop sum.
  have hT2 :
      (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (-((n + 2 : ℕ) : ℤ))
                = (X).X (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) by congr 1; try omega))
            (eqToHom (show (X).X (((n + 1 : ℕ) : ℤ)) = (X).X (((n + 1 : ℕ) : ℤ)) by
              rfl))).hom
          (∑ τ : Fin (n + 2) → H,
            ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i))
                  (1 : k)))
              ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
                (∑ p : Fin (n + 1 + 1), (Int.negOnePow (p : ℤ) : k) •
                  MonoidAlgebra.single
                    (Fin.append
                      (faceDrop (H := H) p (fun j' : Fin (n + 1 + 1) => τ (Fin.rev j'))) c :
                      Fin (n + 1 + 1) → H) (1 : k))))
        = ∑ w : (Fin (n + 1 + 1) → H) × Fin (n + 1 + 1),
              ((termIso k H (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (fun i => (fun i => w.1
                      (finCongr (termEntries_neg_arity (n + 2) (by omega)) i))
                      (Fin.cast (by congr 1) i)) (1 : k))
                ⊗ₜ[k] (termIso k H (((n + 1 : ℕ) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (fun i => (Fin.append
                      (faceDrop (H := H) w.2 (fun j' : Fin (n + 1 + 1) => w.1 (Fin.rev j'))) c :
                        Fin (n + 1 + 1) → H)
                      (Fin.cast (by congr 1) i))
                    (Int.negOnePow ((w.2 : Fin (n + 1 + 1)) : ℤ) : k))) := by
    simp only [Fintype.sum_prod_type]
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [ma_smul_single_one, map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact eqToHom_tensor_termIso_inv_single k H (-((n + 2 : ℕ) : ℤ))
          (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) (((n + 1 : ℕ) : ℤ)) (((n + 1 : ℕ) : ℤ))
          (by omega) (by omega) _ (1 : k) _ (Int.negOnePow ((p : Fin (n + 1 + 1)) : ℤ) : k)
  -- Combine: reindex term 2's product sum by the reversal bijection and match
  -- term-by-term (the per-pair cancellation is child `-4-1`).
  rw [hT1, hT2, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_bijective (negPosAWRevEquiv (H := H) n)
    (negPosAWRevEquiv (H := H) n).bijective _ _ (fun z => ?_)
  -- Per-pair cancellation `G z = -(s • K (e z))` (child `-4-1`): pull the front
  -- coefficient of term 1 and the back coefficient of term 2 out as scalars,
  -- match the two basis-tensor factors (front insertNth reindex, back
  -- `faceDrop_rev_insertNth`), and identify the opposite signs via
  -- `negPos_AW_sign`.
  rw [negPosAWRevEquiv_apply]
  rw [← ma_smul_single_one _ ((1 : k) * (-1 : k) ^ (z.2.1 : ℕ)),
    map_smul, ← TensorProduct.smul_tmul', negPos_AW_sign,
    ← ma_smul_single_one _
      (Int.negOnePow ((Fin.rev z.2.1 : Fin (n + 1 + 1)) : ℤ) : k),
    map_smul, TensorProduct.tmul_smul, smul_smul, ← neg_smul]
  congr 1
  refine congr_arg₂ (· ⊗ₜ[k] ·)
    (congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_))
    (congrArg _ (congrArg (MonoidAlgebra.single · (1 : k)) ?_))
  · -- FRONT factors: `insertNth pos ν (τ ∘ finCongr) ∘ Fin.cast`
    -- equals `insertNth pos ν τ ∘ finCongr ∘ Fin.cast`.
    funext i
    refine congr_arg₂ (fun (f : Fin (n + 1) → H) (x : Fin (n + 1 + 1)) =>
        Fin.insertNth z.2.1 z.2.2 f x) ?_ (Fin.ext rfl)
    funext j
    exact congrArg z.1 (Fin.ext rfl)
  · -- BACK factors: the reversed `insertNth` face-drop returns `τ ∘ rev`.
    funext i
    rw [faceDrop_rev_insertNth]
    exact congrArg (Fin.append (fun j => z.1 j.rev) c) (Fin.ext rfl)

/-- **Pure combinatorial Alexander–Whitney match for the `negPos` seam boundary,
general `q = n + 1`** (`p = -(n + 2)`, `0 ≤ q`, `p + q = -1`).

This is the general-`q` analogue of the fully-proven corner case
`diagonalφ_chain_negPos_corner_AW_match` (`q = 0`), and the residual identity
that remains once the LHS seam-norm helper and the two RHS neighbour composite
helpers have fired on the three legs of the boundary goal of
`diagonalφ_negPos_seam_matching` (after the `reindexDiag`/`eqToHom`/`.toNat`
transports are stripped and the LHS is bridged to the mixed frame by
`phiNegPos_hom_single`).  Its three summands are exactly the right-hand sides of
those helpers at the seam parameters:

* **LHS** — the `phiNegPos (n+1) 1` norm/`τ`-sum in the mixed
  `mixedNegIso`/`mixedPosIso` frame (the shape produced by
  `phiNegPos_hom_single`, as in the corner lemma's LHS);
* **RHS term 1** — the `τ`-sum whose *front* factor is the negative co-face /
  insertion double sum (the RHS of
  `phiMinusPlus_comp_dTensorOne_termIso_inv_zero_single k H n c`);
* **RHS term 2**, scaled by `Int.negOnePow (-(n+2)) = (-1)^n` — the `τ`-sum whose
  *back* factor is a positive face-drop sum on the appended back block (the RHS
  of `phiMinusPlus_comp_oneTensorD_termIso_inv_zero_single k H (n+1) c`).

Unlike the corner (where the `(p+1,q) = (0,0)` neighbour stays in the `phiNonneg`
branch and the front truncation collapses), here the `(p+1,q) = (-(n+1), n+1)`
neighbour is `phiMinusPlus`, so this is the full *two-sided* Alexander–Whitney
match: a front insertNth co-face cancellation **and** a back face-drop
cancellation, with shared-middle-vertex telescoping on both factors.

The proof is deferred (this is the standalone lemma requested by
`cup-12-1-2-6-2-5-2-1-1`); it mirrors the fully-proven two-sided template
`diagonalφ_chain_neg_interior_AW_match` (front insertNth split via
`Fin.sum_univ_add`) combined with the corner's `hface0`/`hface1`/`hface`/`hsum`
back-block telescoping generalized from `Fin 0`/`Fin 1` to `Fin (n+1)`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos seam boundary, AW
cancellation). -/
-- Long proof (81 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: assembles the leading match and `…_rest`.
-- * A general lemma to extract, or a construction to fix? Children already extracted.
-- * Suboptimal or circular? Not circular.
theorem diagonalφ_chain_negPos_AW_match (n : ℕ) (c : Fin (termEntries (0 : ℤ)) → H) :
    (∑ d : Fin 1 → H, ∑ t : Fin (n + 1) → H,
        (((mixedNegIso k H (n + 1) 1).inv.hom
            (MonoidAlgebra.single
              (fun i => Fin.append d t (finCongr (Nat.add_comm (n + 1) 1) i)) (1 : k)))
          ⊗ₜ[k] ((mixedPosIso k H (n + 1)).inv.hom
            (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 d)) (1 : k)))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (Int.negSucc (n + 1))
                = (X).X (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) by
              congr 1; try omega))
            (eqToHom (show (X).X (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))
                = (X).X (((n + 1 : ℕ) : ℤ)) by congr 1; try omega))).hom
          (∑ τ : Fin (n + 1) → H,
          ((termIso k H (Int.negSucc (n + 1))).inv.hom
              (∑ pos : Fin (n + 1 + 1), ∑ ν : H,
                MonoidAlgebra.single
                  (Fin.insertNth pos ν
                    (fun i => τ (finCongr (termEntries_neg_arity (n + 1) (by omega)) i)))
                  ((1 : k) * (-1 : k) ^ (pos : ℕ))))
            ⊗ₜ[k] ((termIso k H (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append (fun j => τ (Fin.rev j)) c
                  (finCongr (termEntries_add_right_arity 0 (n + 1)) i)) (1 : k))))
        + (Int.negOnePow (-((n : ℤ) + 2)) : k) •
          (MonoidalCategory.tensorHom
              (eqToHom (show (X).X (-((n + 2 : ℕ) : ℤ))
                  = (X).X (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) by congr 1; try omega))
              (eqToHom (show (X).X (((n + 1 : ℕ) : ℤ)) = (X).X (((n + 1 : ℕ) : ℤ)) by
                rfl))).hom
          (∑ τ : Fin (n + 2) → H,
            ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
                (∑ i : Fin (n + 2 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i
                      (Fin.append (fun j' : Fin (n + 2) => τ (Fin.rev j')) c :
                        Fin (n + 2 + 1) → H)) (1 : k)))) := by
  -- Machine-checked reduction of the two-sided Alexander–Whitney seam match to
  -- two strictly-smaller sub-identities (see RUN-5/RUN-6 notes on task
  -- cup-12-1-2-6-2-5-2-1-1-1):
  --  * child `-3` (`hA`): the seam LHS equals the scaled *leading* face-drop
  --    piece of term2 (frame bridge + `τ = cons a t` reindex);
  --  * child `-4` (`hB`): term1 cancels the scaled *rest* of term2 under the
  --    `pos ↦ Fin.rev pos` insertNth/faceDrop reversal bijection.
  -- The glue below rewrites term2's back face-drop sum with the proven
  -- `negPos_AW_back_faceDrop_split`, pushes `map_add`/`smul_add`/`tmul_add`
  -- through the eqToHom transport, and closes with `hA`/`hB` + `abel`, so the
  -- parent goal is genuinely reduced (and type-checked) to exactly the two open
  -- child obligations.
  classical
  -- child cup-12-1-2-6-2-5-2-1-1-1-3 : `LHS = (-1)^n • term2_leading`
  have hA :
      (∑ d : Fin 1 → H, ∑ t : Fin (n + 1) → H,
          (((mixedNegIso k H (n + 1) 1).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append d t (finCongr (Nat.add_comm (n + 1) 1) i)) (1 : k)))
            ⊗ₜ[k] ((mixedPosIso k H (n + 1)).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 d)) (1 : k)))))
        = (Int.negOnePow (-((n : ℤ) + 2)) : k) •
            (MonoidalCategory.tensorHom
                (eqToHom (show (X).X (-((n + 2 : ℕ) : ℤ))
                    = (X).X (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) by congr 1; try omega))
                (eqToHom (show (X).X (((n + 1 : ℕ) : ℤ)) = (X).X (((n + 1 : ℕ) : ℤ)) by
                  rfl))).hom
              (∑ τ : Fin (n + 2) → H,
                ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
                    (MonoidAlgebra.single
                      (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i))
                      (1 : k)))
                  ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
                    ((Int.negOnePow (((n + 1 : ℕ) : ℤ) + 1) : k) •
                      MonoidAlgebra.single (fun j : Fin (n + 1 + 1) => τ (Fin.rev j))
                          (1 : k)))) := by
    exact negPos_AW_lhs_term2_leading_match k H n
  -- `term1 + (-1)^n • term2_rest = 0`
  have hB := diagonalφ_chain_negPos_AW_match_rest k H n c
  -- Split term2's back face-drop sum into leading + rest (proven helper).
  have hRHS2 :
      (∑ τ : Fin (n + 2) → H,
          ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i)) (1 : k)))
            ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
              (∑ i : Fin (n + 2 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (faceDrop (H := H) i
                    (Fin.append (fun j' : Fin (n + 2) => τ (Fin.rev j')) c :
                      Fin (n + 2 + 1) → H)) (1 : k))))
        = (∑ τ : Fin (n + 2) → H,
            ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
                ((Int.negOnePow (((n + 1 : ℕ) : ℤ) + 1) : k) •
                  MonoidAlgebra.single (fun j : Fin (n + 1 + 1) => τ (Fin.rev j)) (1 : k))))
          + (∑ τ : Fin (n + 2) → H,
            ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
                (∑ p : Fin (n + 1 + 1), (Int.negOnePow (p : ℤ) : k) •
                  MonoidAlgebra.single
                    (Fin.append
                      (faceDrop (H := H) p (fun j' : Fin (n + 1 + 1) => τ (Fin.rev j'))) c :
                      Fin (n + 1 + 1) → H) (1 : k)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← TensorProduct.tmul_add, ← map_add]
    exact congrArg
      (fun z =>
        ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
            (MonoidAlgebra.single
              (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i)) (1 : k)))
          ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom z))
      (negPos_AW_back_faceDrop_split k H (n + 1) τ c)
  -- Reduce the parent goal to the two child obligations.
  rw [hA, hRHS2, map_add, smul_add, add_eq_zero_iff_eq_neg.mp hB]
  abel

/-- **negPos seam RHS term-1 transport bridge.**

Standalone bridge identifying the RHS *first* summand of the residual goal of
`diagonalφ_negPos_seam_matching` — the `(eqToHom ⊗ₘ eqToHom)`-wrapped native
`(X.d (-D1) b ⊗ 𝟙 X_{P1+D1}) ∘ phiMinusPlus P1 D1` composite on a domain basis
single, with the two `.toNat` codomain degrees carried as abstract `ℕ`
parameters `P1, D1` (goal values `P1 = (-(↑n+2)+1+(↑n+1)).toNat = 0`,
`D1 = (-(-(↑n+2)+1)).toNat = n+1`) and the negative-factor differential codomain
carried as `b` (goal value `-↑D1 - 1`, propositionally `Int.negSucc (n+1)`) —
with the first RHS summand (`term1`) of `diagonalφ_chain_negPos_AW_match k H n c'`:
the `(eqToHom ⊗ₘ eqToHom)`-wrapped expanded τ-sum which is exactly the RHS of
`phiMinusPlus_comp_dTensorOne_termIso_inv_zero_single k H n c'`.

Recipe (mirror `diagonalφ_chain_minusPlus_term2_bridge_gen`): keep `P1, D1` as
genuine `ℕ` parameters with hypotheses `P1 = 0`, `D1 = n + 1` and the
differential codomain index `b = Int.negSucc (n + 1)`, then `subst` them so the
frames collapse to the clean `phiMinusPlus 0 (n+1)` / `termIso ↑0` /
`X.d (-(n+1)) (negSucc (n+1))` normal form of the zero_single helper (this
sidesteps the `motive is not type correct` failure of an in-place `rw`), and
finally rewrite with `phiMinusPlus_comp_dTensorOne_termIso_inv_zero_single`.

blueprint.tex `cup:tate` (proof, negPos seam boundary, RHS term-1 transport). -/
theorem diagonalφ_negPos_seam_term1_bridge (n : ℕ)
    (P1 D1 : ℕ) (hP1 : P1 = 0) (hD1 : D1 = n + 1) (hpm : 1 ≤ D1)
    (b : ℤ) (hb : b = Int.negSucc (n + 1))
    (c' : Fin (0 + 1) → H) :
    (MonoidalCategory.tensorHom
        (eqToHom (congrArg (X).X (show b = -((n : ℤ) + 2) by rw [hb]; omega)))
        (eqToHom (congrArg (X).X (show (P1 : ℤ) + (D1 : ℤ) = (n : ℤ) + 1 by
          rw [hP1, hD1]; push_cast; ring)))).hom
      ((MonoidalCategory.tensorHom ((X).d (-(D1 : ℤ)) b)
            (𝟙 ((X).X ((P1 : ℤ) + (D1 : ℤ))))).hom
        ((phiMinusPlus k H P1 D1 hpm).hom
          ((termIso k H (P1 : ℤ)).inv.hom
            (MonoidAlgebra.single
              (fun i => c' (finCongr (show termEntries (P1 : ℤ) = 0 + 1 by
                rw [hP1]; exact termEntries_ofNat 0) i))
              (1 : k)))))
      = (MonoidalCategory.tensorHom
            (eqToHom (congrArg (X).X (show (Int.negSucc (n + 1) : ℤ) = -((n : ℤ) + 2) by
              omega)))
            (eqToHom (congrArg (X).X (show ((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by
              push_cast; ring)))).hom
          (∑ τ : Fin (n + 1) → H,
            ((termIso k H (Int.negSucc (n + 1))).inv.hom
                (∑ pos : Fin (n + 1 + 1), ∑ ν : H,
                  MonoidAlgebra.single
                    (Fin.insertNth pos ν
                      (fun i => τ (finCongr (termEntries_neg_arity (n + 1) (by omega)) i)))
                    ((1 : k) * (-1 : k) ^ (pos : ℕ))))
              ⊗ₜ[k] ((termIso k H (((0 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun i => Fin.append (fun j => τ (Fin.rev j)) c'
                    (finCongr (termEntries_add_right_arity 0 (n + 1)) i)) (1 : k)))) := by
  subst hP1 hD1 hb
  rw [← phiMinusPlus_comp_dTensorOne_termIso_inv_zero_single k H n c']
  rfl

/-- **negPos seam RHS term-2 transport bridge** (child `cup-12-1-2-6-2-5-2-1-1-2-3`).

Identifies the *body* (inside the `↑(-(↑n+2)).negOnePow •` zsmul) of the residual
goal's RHS **second** summand in `diagonalφ_negPos_seam_matching` — the
`(eqToHom ⊗ₘ eqToHom)`-wrapped `(𝟙 ⊗ X.d) ∘ phiMinusPlus P2 D2` composite applied
to the domain basis single (with the neighbour degrees carried in the
`.toNat` normal form `P2 = (p+(q+1)).toNat`, `D2 = (-p).toNat`) — with the second
RHS summand (`term2_body`) of `diagonalφ_chain_negPos_AW_match k H n`.

The degree parameters `P2`, `D2` (the positive/negative arities of the
`phiMinusPlus` neighbour leg) and `Cd` (the differential's target degree) are
kept abstract with the `= 0` / `= n + 2` / `= ↑(n+1)` hypotheses so that the
negative differential `X.d (↑P2+↑D2) Cd`, the family `phiMinusPlus P2 D2`, and
the frame `termIso ↑P2` collapse under `subst` (the proven idiom of the sibling
`diagonalφ_chain_minusPlus_term2_bridge_gen`), sidestepping the `motive is not
type correct` obstruction.  After the `subst` the composite is exactly the clean
template `phiMinusPlus_comp_oneTensorD_termIso_inv_zero_single k H (n+1) c`, whose
RHS τ-sum is precisely `term2_body`; the outer scalar `↑(-(↑n+2)).negOnePow` is
shared and is *not* touched here.  The `c` domain cast (`termEntries ↑0 = 1`) is
reconciled by the `finCongr` in the back block, as in the sibling.

blueprint.tex `cup:tate` (proof, negPos seam boundary, RHS term-2 transport). -/
theorem diagonalφ_negPos_seam_term2_bridge_gen (n : ℕ)
    (P2 D2 : ℕ) (hP2 : P2 = 0) (hD2 : D2 = n + 2) (hpq : 1 ≤ D2)
    (Cd : ℤ) (hCd : Cd = ((n + 1 : ℕ) : ℤ))
    (h1 : (-(D2 : ℤ)) = -((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))
    (c : Fin (termEntries (P2 : ℤ)) → H) :
    (MonoidalCategory.tensorHom
        (eqToHom (congrArg (completeStandardComplex k H).X h1))
        (eqToHom (congrArg (completeStandardComplex k H).X hCd))).hom
      ((MonoidalCategory.tensorHom (𝟙 ((X).X (-(D2 : ℤ))))
          ((X).d ((P2 : ℤ) + (D2 : ℤ)) Cd)).hom
        ((phiMinusPlus k H P2 D2 hpq).hom
          ((termIso k H (P2 : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (-((n + 2 : ℕ) : ℤ))
                = (X).X (-((n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) by congr 1; try omega))
            (eqToHom (show (X).X (((n + 1 : ℕ) : ℤ)) = (X).X (((n + 1 : ℕ) : ℤ)) by
              rfl))).hom
          (∑ τ : Fin (n + 2) → H,
            ((termIso k H (-((n + 2 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun i => τ (finCongr (termEntries_neg_arity (n + 2) (by omega)) i)) (1 : k)))
              ⊗ₜ[k] ((termIso k H ((n + 1 : ℕ) : ℤ)).inv.hom
                (∑ i : Fin (n + 2 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i
                      (Fin.append (fun j' : Fin (n + 2) => τ (Fin.rev j'))
                        (fun j : Fin 1 => c (finCongr (show (1 : ℕ) = termEntries (P2 : ℤ) by
                          rw [hP2]; rfl) j)) :
                        Fin (n + 2 + 1) → H)) (1 : k)))) := by
  subst hP2 hD2 hCd
  rw [phiMinusPlus_comp_oneTensorD_termIso_inv_zero_single k H (n + 1) c]
  rfl

/-- **negPos seam LHS frame bridge** (`mixedNeg`/`mixedPos` mixed frame → bare
`termIso`-frame LHS of `diagonalφ_chain_negPos_AW_match`).

After STAGE 1/STAGE 2 of `diagonalφ_negPos_seam_matching` fire
(`reindexDiag_phiNegPos_termIso_inv_single` + `phiNegPos_hom_single`), the
residual goal's LHS is the seam τ-sum in the mixed frame, wrapped by an outer
`(eqToHom ⊗ₘ eqToHom)` **equal-degree** transport (its source
`X_{-↑P-↑Q} ⊗ X_{↑P}` is definitionally its `reindexDiag` target at
`P = n+1`, `Q = 1`).  This lemma identifies that expression with the *bare*
mixed-frame seam sum that is the LHS of `diagonalφ_chain_negPos_AW_match k H n c'`.

Stated over abstract `.toNat` degrees `P, Q : ℕ` with `hP : P = n + 1`,
`hQ : Q = 1` (and the `Q = termEntries A'` outer-index reconciliation `hQe`), so a
single `subst` collapses the `mixedNegIso`/`mixedPosIso` frames and every
`sigmaLast`/`Fin.append`/`Fin.snoc`/`finCongr` reindexing to the clean `n+1`/`1`
degrees; the `(eqToHom ⊗ₘ eqToHom)` wrapper is then the identity (its endpoints are
defeq), so `tensor_apply` peels it off and the outer sum reindexes along
`hQe : Q = termEntries A'`.  Mirrors the proven sibling
`diagonalφ_chain_minusPlus_lhs_match` and the corner `hPos`/`hNeg` blocks of
`diagonalφ_chain_negPos_corner_AW_match`.

blueprint.tex `cup:tate` (proof, negPos seam boundary, LHS frame bridge). -/
lemma diagonalφ_negPos_seam_lhs_match (n P Q : ℕ) [NeZero Q]
    (hP : P = n + 1) (hQ : Q = 1)
    (A' : ℤ) (hQe : Q = termEntries A')
    (hBobj : (X).X (-(P : ℤ) - (Q : ℤ)) = (X).X (-((n : ℤ) + 2)))
    (hCobj : (X).X (P : ℤ) = (X).X ((n : ℤ) + 1)) :
    (∑ x : Fin (termEntries A') → H,
        (MonoidalCategory.tensorHom (eqToHom hBobj) (eqToHom hCobj)).hom
          (∑ x_1 : Fin P → H,
            ((mixedNegIso k H P Q).inv.hom
                (MonoidAlgebra.single
                  (fun i => Fin.append (fun j => x (finCongr hQe j)) x_1
                    (finCongr (Nat.add_comm P Q) i)) (1 : k)))
              ⊗ₜ[k] ((mixedPosIso k H P).inv.hom
                (MonoidAlgebra.single
                  (Fin.snoc (fun j => x_1 j.rev)
                    (sigmaLast Q (fun j => x (finCongr hQe j)))) (1 : k)))))
      = (∑ d : Fin 1 → H, ∑ t : Fin (n + 1) → H,
          (((mixedNegIso k H (n + 1) 1).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append d t (finCongr (Nat.add_comm (n + 1) 1) i)) (1 : k)))
            ⊗ₜ[k] ((mixedPosIso k H (n + 1)).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 d)) (1 : k))))) := by
  -- `subst` (not `rw`) the two degrees so the `.toNat` frames/reindexings collapse
  -- to clean `n+1`/`1` without a "motive is not type correct" obstacle.
  subst hP hQ
  -- Distribute the equal-degree `(eqToHom ⊗ₘ eqToHom)` wrapper over the inner sum and
  -- peel it via `tensor_apply` (its `.hom` is definitionally the identity, since
  -- source and target objects are defeq).
  simp only [map_sum, Rep.hom_tensorHom]
  -- Reindex the outer seam sum `Fin (termEntries A') → H` to `Fin 1 → H` along `hQe`;
  -- each summand then matches definitionally.
  refine Fintype.sum_equiv ((finCongr hQe).symm.arrowCongr (Equiv.refl H)) _ _ (fun x => ?_)
  refine Finset.sum_congr rfl (fun x_1 _ => ?_)
  rfl

/-- **negPos seam boundary matching identity** (`p ≤ -2`, `0 ≤ q`,
`p + q = -1`).  This is the residual branch identity of `diagonalφ_chain_negPos`
in the boundary regime, *after* the three branch formulas have been substituted:
the `(p,q)` occurrence has been reduced to `reindexDiag (phiNegPos …)` and both
neighbours `(p+1,q)`, `(p,q+1)` to `reindexDiag (phiMinusPlus 0 …)` (via
`diagonalφ_minusPlus`, since `(p+1)+q = p+(q+1) = 0`).

The statement is kept in morphism-composite form.  It was relocated here (from
`Diagonal.lean`) alongside its sole consumer `diagonalφ_chain_negPos` so that its
proof can cite the basis-tuple expansion helpers for `phiNegPos`/`phiMinusPlus`
that live in `CFT/Cup/DiagonalNegPos.lean` (which imports `Diagonal.lean`);
keeping it in `Diagonal.lean` would make those citations a circular import.
Compare the sibling boundary identity `diagonalφ_chain_minusPlus_AW_match`
(minusPlus `p = -1` boundary).

Proof (the pure Alexander–Whitney seam telescoping / sign cancellation, after
stripping the `reindexDiag`/`eqToHom`/degree-cast transports and applying the LHS
seam-norm helper `diagonalφ_negPos_seam_lhs_single` against the two neighbour
τ-sum helpers `phiMinusPlus_comp_dTensorOne_termIso_inv_zero_single` /
`phiMinusPlus_comp_oneTensorD_termIso_inv_zero_single`) is deferred to
`cup-12-1-2-6-2-5-2`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos seam boundary). -/
-- Long proof (131 lines, was 139), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: basis reduction, seam LHS collapse
--   (`diagonalφ_negPos_seam_lhs_single`), two RHS legs.
-- * A general lemma to extract, or a construction to fix? General lemma: the shared
--   `termIso`-basis-single ext preamble (`termIso_inv_single_hom_ext`).
-- * Suboptimal or circular? Not circular.
theorem diagonalφ_negPos_seam_matching (p q : ℤ) (hp : p ≤ -2) (hq : 0 ≤ q)
    (hb : p + q = -1) [NeZero (-(p + q)).toNat] :
    (X).d (p + q + 1) (p + q) ≫ reindexDiag k H (by omega) (by omega) (by omega)
        (phiNegPos k H q.toNat (-(p + q)).toNat)
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫
            reindexDiag (A' := (p + 1) + q) k H (by omega) (by omega) (by omega)
              (phiMinusPlus k H ((p + 1) + q).toNat (-(p + 1)).toNat (by omega)))
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫
              reindexDiag (A' := p + (q + 1)) k H (by omega) (by omega) (by omega)
                (phiMinusPlus k H (p + (q + 1)).toNat (-p).toNat (by omega)))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  -- Reduce the morphism equality to evaluation on a permutation basis single
  -- `(termIso (p+q+1)).inv.hom (single c 1)` (mirrors the interior branch of
  -- `diagonalφ_chain_negPos`).
  refine termIso_inv_single_hom_ext k H fun c => ?_
  simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply]
  -- LHS: collapse the seam differential `X.d (p+q+1)(p+q)` via the norm-sum
  -- helper `diagonalφ_negPos_seam_lhs_single` (genuine content: the seam
  -- differential is resolved to a `∑ d` norm sum over the `H`-orbit).
  rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    diagonalφ_negPos_seam_lhs_single k H p q hq hp hb c 1]
  -- What remains (deferred to cup-12-1-2-6-2-5-2-1): expand each seam summand's
  -- `reindexDiag (phiNegPos q.toNat 1)` and the two RHS `phiMinusPlus` neighbour
  -- legs (via `reindexDiag_phiMinusPlus_comp_dTensorOne_/oneTensorD_termIso_inv_single`
  -- feeding `phiMinusPlus_comp_dTensorOne_/oneTensorD_termIso_inv_zero_single`,
  -- the term-2 leg carrying `Int.negOnePow p`), reconcile the `eqToHom`/`.toNat`
  -- degree transports, then perform the pure `Finset.sum` seam telescoping/sign
  -- cancellation.
  -- RHS term 1: strip the eqToHom/reindexDiag transport, then fire the zero_single helper.
  conv_rhs =>
    lhs
    rw [eqToHom_termIso_inv_single' k H (p + q + 1) ((p + 1) + q) (by ring) c,
      ← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
      reindexDiag_phiMinusPlus_comp_dTensorOne_termIso_inv_single k H
        (p + 1 + q).toNat (-(p + 1)).toNat (by omega)
        (p + 1 + q) (p + 1) q p (by omega) (by omega) (by omega) (by omega)
        (fun i => c (Fin.cast (by rw [show (p + 1 + q : ℤ) = p + q + 1 by ring]) i))]
  -- RHS term 2: distribute the zsmul, strip the eqToHom/reindexDiag transport.
  conv_rhs =>
    rhs
    rw [Category.assoc, Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul,
      Pi.smul_apply, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      eqToHom_termIso_inv_single' k H (p + q + 1) (p + (q + 1)) (by ring) c,
      reindexDiag_phiMinusPlus_comp_oneTensorD_termIso_inv_single k H
        (p + (q + 1)).toNat (-p).toNat (by omega)
        (p + (q + 1)) p (q + 1) q (by omega) (by omega) (by omega) (by omega)
        (fun i => c (Fin.cast (by rw [show (p + (q + 1) : ℤ) = p + q + 1 by ring]) i))]
  -- Both RHS neighbour legs are now stripped of their `reindexDiag`/`eqToHom`/`zsmul`
  -- transports and sit in native `phiMinusPlus` composite form (mirroring the sibling
  -- `diagonalφ_minusPlus_interior_awSum`).  What remains is the pure Alexander–Whitney
  -- seam telescoping / sign cancellation: expand the LHS `∑ d` seam-norm summands' inner
  -- `reindexDiag (phiNegPos q 1)` (via `reindexDiag_phiNegPos_termIso_inv_single` +
  -- `phiNegPos_hom_single`) and the two RHS `phiMinusPlus` legs (via
  -- `phiMinusPlus_comp_dTensorOne_/oneTensorD_termIso_inv_zero_single`, after the
  -- `.toNat` degree-cast reconciliation `(p+1+q).toNat = 0`, `(-(p+1)).toNat = q`,
  -- `(p+(q+1)).toNat = 0`, `(-p).toNat = q+1`), then perform the shared-middle-vertex
  -- cancellation + seam collapse carrying `Int.negOnePow p`.
  -- Instantiate the seam parameters `q = n + 1` (`q ≥ 1` since `p + q = -1`, `p ≤ -2`)
  -- and `p = -(n + 2)`, so every `.toNat` degree becomes concrete:
  --   `(-(p+q)).toNat = 1`, `termEntries (p+q) = 1`, `q.toNat = n+1`,
  --   `(p+1+q).toNat = 0`, `(-(p+1)).toNat = n+1`,
  --   `(p+(q+1)).toNat = 0`, `(-p).toNat = n+2`.
  -- Remaining (cup-12-1-2-6-2-5-2-1-1): normalize these `.toNat`/degree casts to
  -- fire the three expansion helpers
  --   * LHS: `reindexDiag_phiNegPos_termIso_inv_single` (P = n+1, Q = 1) +
  --     `phiNegPos_hom_single`;
  --   * RHS term1: `phiMinusPlus_comp_dTensorOne_termIso_inv_zero_single` (n);
  --   * RHS term2: `phiMinusPlus_comp_oneTensorD_termIso_inv_zero_single` (n+1),
  --     distributing `Int.negOnePow (-(n+2)) = (-1)^n`,
  -- then perform the pure Alexander–Whitney seam telescoping / sign cancellation
  -- (template `diagonalφ_chain_minusPlus_AW_match`).
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = (n : ℤ) + 1 := ⟨(q - 1).toNat, by omega⟩
  obtain rfl : p = -((n : ℤ) + 2) := by omega
  -- STAGE 1 (machine-checked): strip the LHS `reindexDiag (phiNegPos (n+1) 1)`
  -- transport off each `∑ d` seam summand, landing in the
  -- `mixedDomainIso`/`mixedNegIso`/`mixedPosIso` frame (bridged to `termIso`
  -- during STAGE 3).  Confirmed to fire by `reindexDiag_phiNegPos_termIso_inv_single`.
  simp only [reindexDiag_phiNegPos_termIso_inv_single k H ((n : ℤ) + 1).toNat
    (-(-((n : ℤ) + 2) + ((n : ℤ) + 1))).toNat (-((n : ℤ) + 2) + ((n : ℤ) + 1))
    (-((n : ℤ) + 2)) ((n : ℤ) + 1) (by omega) (by omega) (by omega)]
  -- STAGE 2 LHS (machine-checked): fire `phiNegPos_hom_single` (P = n+1, Q = 1) on
  -- each seam summand.  It sits nested under the outer `eqToHom ⊗ₘ eqToHom` wrapper,
  -- so a bare `simp only [phiNegPos_hom_single]` reports "no progress"; rewriting
  -- the wrapped body via `Finset.sum_congr rfl (fun x _ => by rw […])` fires cleanly.
  rw [Finset.sum_congr rfl (fun x _ => by rw [phiNegPos_hom_single])]
  simp only [one_smul]
  -- LHS is now the fully expanded mixed-frame seam τ-sum:
  --   ∑ x, (eqToHom ⊗ₘ eqToHom).hom (∑ t, (mixedNegIso (n+1) 1).inv (single (append …) 1)
  --                                  ⊗ₜ (mixedPosIso (n+1)).inv (single (snoc …) 1)).
  -- REMAINING (this task):
  --   * bridge the LHS mixedNeg/mixedPos frames to `termIso` (cheap: mixedPosIso p
  --     = termIso ↑p definitionally; mixedNegIso p q = termIso(-↑p-↑q) ≪≫ eqToIso …;
  --     see the corner lemma `diagonalφ_chain_negPos_corner_AW_match` bridges below);
  --   * RHS term1: reconcile `.toNat` casts (`(-(n+2)+1+(n+1)).toNat = 0`,
  --     `(-(-(n+2)+1)).toNat = n+1`) then fire
  --     `phiMinusPlus_comp_dTensorOne_termIso_inv_zero_single k H n`;
  --   * RHS term2: reconcile casts (`(-(n+2)+(n+1+1)).toNat = 0`,
  --     `(- -(n+2)).toNat = n+2`), distribute `↑(-(n+2)).negOnePow = (-1)^n`, then fire
  --     `phiMinusPlus_comp_oneTensorD_termIso_inv_zero_single k H (n+1)`;
  --   * STAGE 3: pure Alexander–Whitney seam telescoping / sign cancellation
  --     (template `diagonalφ_chain_minusPlus_AW_match`).
  -- ASSEMBLY (this task): bridge the three purpose-built children to the proven
  -- AW-match helper.  `hc0` collapses the domain frame `termEntries (p+q+1) = termEntries 0`
  -- so the ambient basis tuple `c` re-expresses as the AW helper's `cc`.
  have hc0 : (0 : ℤ) = -((n : ℤ) + 2) + ((n : ℤ) + 1) + 1 := by ring
  -- First bridge the two RHS `phiMinusPlus` composite legs into native τ-sum form
  -- (children `-2-2`/`-2-3`), *before* introducing the AW helper's frames, so that
  -- `kabstract` never has to abstract through the AW helper's dependent `eqToHom`.
  conv_rhs =>
    lhs
    rw (config := { transparency := .default })
      [diagonalφ_negPos_seam_term1_bridge k H n
        ((-((n : ℤ) + 2) + 1 + ((n : ℤ) + 1)).toNat) ((-(-((n : ℤ) + 2) + 1)).toNat)
        (by omega) (by omega) (by omega)
        (-(((-(-((n : ℤ) + 2) + 1)).toNat : ℤ)) - 1) (by omega)
        (fun j => c (Fin.cast (congrArg termEntries hc0) j))]
  conv_rhs =>
    rhs
    rw (config := { transparency := .default })
      [diagonalφ_negPos_seam_term2_bridge_gen k H n
        ((-((n : ℤ) + 2) + ((n : ℤ) + 1 + 1)).toNat) ((- -((n : ℤ) + 2)).toNat)
        (by omega) (by omega) (by omega)
        (((-((n : ℤ) + 2) + ((n : ℤ) + 1 + 1)).toNat : ℤ)
          + ((- -((n : ℤ) + 2)).toNat : ℤ) - 1)
        (by omega) (by omega)
        (fun j => c (Fin.cast (congrArg termEntries
          (show ((-((n : ℤ) + 2) + ((n : ℤ) + 1 + 1)).toNat : ℤ)
              = -((n : ℤ) + 2) + ((n : ℤ) + 1) + 1 by omega)) j))]
  conv_lhs =>
    rw (config := { transparency := .default })
      [diagonalφ_negPos_seam_lhs_match k H n (((n : ℤ) + 1).toNat)
        ((-(-((n : ℤ) + 2) + ((n : ℤ) + 1))).toNat) (by omega) (by omega)
        (-((n : ℤ) + 2) + ((n : ℤ) + 1))
        (by rw [show termEntries (-((n : ℤ) + 2) + ((n : ℤ) + 1)) = 1 by
              rw [show (-((n : ℤ) + 2) + ((n : ℤ) + 1)) = -((1 : ℕ) : ℤ) by push_cast; ring];
              exact termEntries_neg 1]; omega)
        (by congr 1; omega) (by congr 1)]
  -- Reconcile the RHS term-2 scalar `ℤ`-zsmul with the AW helper's `k`-smul.
  rw [← Int.cast_smul_eq_zsmul (R := k)]
  exact diagonalφ_chain_negPos_AW_match k H n
    (fun i => c (Fin.cast (congrArg termEntries hc0) i))


/-- **Pure combinatorial Alexander–Whitney match for the `negPos` corner**
(`p = -1, q = 0`) of `eq:cup-diag-chain`, on a domain basis single
`c : Fin (termEntries 0) → H` (`= Fin 1 → H`).

This is the residual identity that remains once the three seam substrate lemmas
of `DiagonalSeamSubstrate.lean` have fired on the three legs of the corner goal
of `diagonalφ_chain_negPos` (after collapsing the three `reindexDiag`/`eqToHom`
transports, all `rfl` at the corner).  Its three summands are exactly the
right-hand sides of those substrate lemmas at the corner parameters:

* **LHS** — the `phiNegPos 0 1` norm/τ-sum (RHS of
  `phiNegPos_comp_dcomp_seam_single k H 0 c`); since the codomain first-factor
  index is `t : Fin 0 → H`, the inner `t`-sum collapses to a single term;
* **RHS term 1** — the `phiNonneg 0 0` seam term (RHS of
  `phiNonneg00_comp_seamTensorOne_termIso_inv_single_corner k H c`);
* **RHS term 2**, scaled by `Int.negOnePow (-1) = -1` — the signed
  `phiMinusPlus 0 1` Alexander–Whitney positive face-drop `τ`-sum (RHS of
  `phiMinusPlus_comp_oneTensorD_termIso_inv_single k H 0 c`).

The genuine content is the mixed-degree norm/face-drop cancellation together
with the seam collapse of the `phiNonneg 0 0` front truncation.

blueprint.tex `cup:tate` (proof, mixed degree formula, negPos corner AW match). -/
-- Long proof (157 lines, was 173), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: two factor-reconciliation steps (mixed frame → `termIso`
--   frame; now the shared `mixedNegIso_zero_one_inv_single` / `mixedPosIso_zero_inv_single`) and
--   the AW cancellation `S = term1 + term2`.
-- * A general lemma to extract, or a construction to fix? Extracted: the leading face `hface0` is
--   the generic `faceDrop_zero_append_rev` at arity `0`.  `hface1` is the *last* face at arity `0`
--   (it collapses onto the front block `τ`), not the interior face `faceDrop_succ_append_rev`
--   (which needs arity `≥ 1`), so it stays local.  The cancellation bullet (`S = term1 + term2`,
--   ~110 lines) is the natural next split; its local `have`s (`hb2`, `hfront`, `hface0/1`) are
--   specific to arity `0`.
-- * Suboptimal or circular? Not circular.
theorem diagonalφ_chain_negPos_corner_AW_match (c : Fin (termEntries (0 : ℤ)) → H) :
    (∑ d : Fin 1 → H, ∑ t : Fin 0 → H,
        (((mixedNegIso k H 0 1).inv.hom
            (MonoidAlgebra.single
              (fun i => Fin.append d t (finCongr (Nat.add_comm 0 1) i)) (1 : k)))
          ⊗ₜ[k] ((mixedPosIso k H 0).inv.hom
            (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 d)) (1 : k)))))
      = (((termIso k H (-1 : ℤ)).inv.hom
            (∑ h : H, MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))
          ⊗ₜ[k] ((termIso k H (0 : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 c).2 (1 : k))))
        + ((Int.negOnePow (-1) : ℤ)) •
          (∑ τ : Fin 1 → H,
            ((termIso k H (-(1 : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
              ⊗ₜ[k] ((termIso k H (0 : ℤ)).inv.hom
                (∑ i : Fin (0 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                  MonoidAlgebra.single
                    (faceDrop (H := H) i
                      (fun j => Fin.append (fun j' => τ (Fin.rev j')) c
                        (finCongr (termEntries_add_right_arity 0 1) j))) (1 : k)))) := by
  classical
  trans (∑ a : H,
      ((termIso k H (-(1:ℤ))).inv.hom (MonoidAlgebra.single (fun _ => a) (1:k)))
        ⊗ₜ[k] ((termIso k H (0:ℤ)).inv.hom (MonoidAlgebra.single (fun _ => a) (1:k))))
  · -- LHS = S
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) H) _ _ ?_
    intro d
    rw [Fintype.sum_unique]
    change ((mixedNegIso k H 0 1).inv.hom _) ⊗ₜ[k] ((mixedPosIso k H 0).inv.hom _)
        = ((termIso k H (-(1:ℤ))).inv.hom (MonoidAlgebra.single (fun _ : Fin 1 => d 0) (1:k)))
          ⊗ₜ[k] ((termIso k H (0:ℤ)).inv.hom (MonoidAlgebra.single (fun _ : Fin 1 => d 0) (1:k)))
    rw [mixedNegIso_zero_one_inv_single, mixedPosIso_zero_inv_single]
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
    · refine congrArg _ (congrArg (MonoidAlgebra.single · (1:k)) ?_)
      funext i
      show Fin.append d _ (finCongr (Nat.add_comm 0 1) (0 : Fin (0 + 1))) = d 0
      rw [show (finCongr (Nat.add_comm 0 1) (0 : Fin (0 + 1))) = Fin.castAdd 0 (0 : Fin 1) from
            Fin.ext (by simp), Fin.append_left]
    · refine congrArg _ (congrArg (MonoidAlgebra.single · (1:k)) ?_)
      funext i
      rw [show (0 : Fin (0 + 1)) = Fin.last 0 from Fin.ext (by simp), Fin.snoc_last]
      rfl
  · -- S = term1 + term2 (pure Alexander–Whitney cancellation on the clean `termIso`
    -- frame).  The `phiNonneg 0 0` back block collapses to `c 0`, the front
    -- τ-factor collapses to the constant `τ 0`, and the inner face-drop sum over
    -- `Fin 2` splits into the seam block `c 0` (sign `+`) minus the shifted block
    -- `τ 0` (sign `-`).  Reindexing the `τ`-sum to `H` via `Equiv.funUnique`, the
    -- `c 0` cross-terms cancel against RHS term1 and `S` reappears.
    have hlt1 : termEntries (0 : ℤ) = 1 := by decide
    have hlt : (0 : ℕ) < termEntries (0 : ℤ) := by omega
    -- The `phiNonneg 0 0` back block is the constant tuple `fun _ => c ⟨0, hlt⟩`.
    have hb2 : (phiNonnegBasis (H := H) 0 0 c).2
        = fun _ : Fin (termEntries (0 : ℤ)) => c ⟨0, hlt⟩ := by
      funext j; fin_cases j; rfl
    -- The front `τ`-factor is the constant tuple `fun _ => τ 0`.
    have hfront : ∀ τ : Fin 1 → H,
        (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j))
          = fun _ : Fin (termEntries (-(1 : ℤ))) => τ 0 := by
      intro τ; funext j; exact congrArg τ (Subsingleton.elim _ _)
    -- Leading face-drop (`i = 0`) of `append (τ.rev) c` collapses to the seam
    -- back block `c ⟨0, hlt⟩`.
    have hface0 : ∀ τ : Fin 1 → H,
        faceDrop (H := H) (0 : Fin (0 + 1 + 1))
          (fun j : Fin (0 + 1 + 1) => Fin.append (fun j' => τ (Fin.rev j')) c
            (finCongr (termEntries_add_right_arity 0 1) j))
          = fun _ : Fin (termEntries (0 : ℤ)) => c ⟨0, hlt⟩ := by
      intro τ
      rw [faceDrop_zero_append_rev H 0 τ c]
      funext j
      have hj : (j : ℕ) < 1 := hlt1 ▸ j.isLt
      exact congrArg c (Fin.ext (Nat.lt_one_iff.mp hj))
    -- The `i = 1` face-drop collapses to the front block `τ 0`.
    have hface1 : ∀ τ : Fin 1 → H,
        faceDrop (H := H) ((0 : Fin (0 + 1)).succ)
          (fun j : Fin (0 + 1 + 1) => Fin.append (fun j' => τ (Fin.rev j')) c
            (finCongr (termEntries_add_right_arity 0 1) j))
          = fun _ : Fin (termEntries (0 : ℤ)) => τ 0 := by
      intro τ; funext j
      simp only [faceDrop]
      rw [show ((0 : Fin (0 + 1)).succ : Fin (0 + 1 + 1)) = Fin.last (0 + 1) from
            Fin.ext (by simp), Fin.succAbove_last]
      have e1 : (finCongr (termEntries_add_right_arity 0 1) j.castSucc)
          = Fin.castAdd (termEntries 0) (0 : Fin 1) := by
        apply Fin.ext
        have := j.isLt
        simp only [finCongr_apply_coe, Fin.val_castSucc, Fin.val_castAdd, Fin.val_zero]
        omega
      rw [e1, Fin.append_left]
      exact congrArg τ (Subsingleton.elim _ _)
    -- The inner face-drop sum over `Fin 2` = `single (c ⟨0,hlt⟩) - single (τ 0)`.
    have hface : ∀ τ : Fin 1 → H,
        (∑ i : Fin (0 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
          MonoidAlgebra.single (faceDrop (H := H) i
            (fun j : Fin (0 + 1 + 1) => Fin.append (fun j' => τ (Fin.rev j')) c
              (finCongr (termEntries_add_right_arity 0 1) j))) (1 : k))
          = MonoidAlgebra.single (fun _ : Fin (termEntries (0 : ℤ)) => c ⟨0, hlt⟩) (1 : k)
            - MonoidAlgebra.single (fun _ : Fin (termEntries (0 : ℤ)) => τ 0) (1 : k) := by
      intro τ
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        hface0 τ, hface1 τ,
        show (((0 : Fin (0 + 1 + 1)) : ℤ)) = 0 from by simp,
        show ((((0 : Fin (0 + 1)).succ : Fin (0 + 1 + 1)) : ℤ)) = 1 from by simp,
        Int.negOnePow_zero, Int.negOnePow_one]
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
      abel
    -- The `Int.negOnePow (-1)` sign equals `-1`.
    have hng : ((Int.negOnePow (-1 : ℤ)) : ℤ) = -1 := by
      rw [show (-1 : ℤ) = -(1 : ℤ) by ring, Int.negOnePow_neg, Int.negOnePow_one]; simp
    -- The `τ`-sum equals `term1' - S` (the AW cancellation).
    have hsum : (∑ τ : Fin 1 → H,
        ((termIso k H (-(1 : ℤ))).inv.hom
            (MonoidAlgebra.single
              (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
          ⊗ₜ[k] ((termIso k H (0 : ℤ)).inv.hom
            (∑ i : Fin (0 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
              MonoidAlgebra.single (faceDrop (H := H) i
                (fun j : Fin (0 + 1 + 1) => Fin.append (fun j' => τ (Fin.rev j')) c
                  (finCongr (termEntries_add_right_arity 0 1) j))) (1 : k))))
        = (((termIso k H (-1 : ℤ)).inv.hom
              (∑ h : H, MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))
            ⊗ₜ[k] ((termIso k H (0 : ℤ)).inv.hom
              (MonoidAlgebra.single (fun _ : Fin (termEntries (0 : ℤ)) => c ⟨0, hlt⟩) (1 : k))))
          - (∑ a : H,
              ((termIso k H (-(1:ℤ))).inv.hom (MonoidAlgebra.single (fun _ => a) (1:k)))
                ⊗ₜ[k] ((termIso k H (0:ℤ)).inv.hom (MonoidAlgebra.single (fun _ => a) (1:k)))) := by
      have hstep : ∀ τ : Fin 1 → H,
          ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
            ⊗ₜ[k] ((termIso k H (0 : ℤ)).inv.hom
              (∑ i : Fin (0 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single (faceDrop (H := H) i
                  (fun j : Fin (0 + 1 + 1) => Fin.append (fun j' => τ (Fin.rev j')) c
                    (finCongr (termEntries_add_right_arity 0 1) j))) (1 : k)))
          = ((termIso k H (-(1:ℤ))).inv.hom (MonoidAlgebra.single (fun _ => τ 0) (1:k)))
              ⊗ₜ[k] ((termIso k H (0:ℤ)).inv.hom
                (MonoidAlgebra.single (fun _ : Fin (termEntries (0 : ℤ)) => c ⟨0, hlt⟩) (1:k)))
            - ((termIso k H (-(1:ℤ))).inv.hom (MonoidAlgebra.single (fun _ => τ 0) (1:k)))
              ⊗ₜ[k] ((termIso k H (0:ℤ)).inv.hom (MonoidAlgebra.single (fun _ => τ 0) (1:k))) := by
        intro τ
        have hback : (termIso k H (0 : ℤ)).inv.hom
              (∑ i : Fin (0 + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single (faceDrop (H := H) i
                  (fun j : Fin (0 + 1 + 1) => Fin.append (fun j' => τ (Fin.rev j')) c
                    (finCongr (termEntries_add_right_arity 0 1) j))) (1 : k))
            = (termIso k H (0 : ℤ)).inv.hom
                (MonoidAlgebra.single (fun _ : Fin (termEntries (0 : ℤ)) => c ⟨0, hlt⟩) (1 : k))
              - (termIso k H (0 : ℤ)).inv.hom
                (MonoidAlgebra.single (fun _ : Fin (termEntries (0 : ℤ)) => τ 0) (1 : k)) := by
          rw [← map_sub]
          exact congrArg (termIso k H (0 : ℤ)).inv.hom (hface τ)
        have hfr : (termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k))
            = (termIso k H (-(1 : ℤ))).inv.hom
                (MonoidAlgebra.single (fun _ : Fin (termEntries (-(1 : ℤ))) => τ 0) (1 : k)) :=
          congrArg (termIso k H (-(1 : ℤ))).inv.hom
            (congrArg (fun f => MonoidAlgebra.single f (1 : k)) (hfront τ))
        rw [hfr, hback, TensorProduct.tmul_sub]
      rw [Finset.sum_congr rfl (fun τ (_ : τ ∈ Finset.univ) => hstep τ),
        Finset.sum_sub_distrib]
      congr 1
      · -- ∑τ A(τ0) ⊗ B(c0) = term1'
        rw [map_sum, TensorProduct.sum_tmul]
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) H) _ _ (fun τ => ?_)
        refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
        exact congrArg _ (congrArg (MonoidAlgebra.single · (1:k))
          (funext fun j => congrArg τ (Subsingleton.elim _ _)))
      · -- ∑τ A(τ0) ⊗ B(τ0) = S
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) H) _ _ (fun τ => ?_)
        refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
        · exact congrArg _ (congrArg (MonoidAlgebra.single · (1:k))
            (funext fun j => congrArg τ (Subsingleton.elim _ _)))
        · exact congrArg _ (congrArg (MonoidAlgebra.single · (1:k))
            (funext fun j => congrArg τ (Subsingleton.elim _ _)))
    rw [hb2, hng, neg_one_zsmul, hsum]
    abel

/-- **Term2 eqToHom-frame `.toNat`-spelling bridge (negPos interior STEP 3).**

The interior term2 reconciliation of `diagonalφ_chain_negPos` reduces — after the
sign-coercion depth collapse (`Int.cast_smul_eq_zsmul`) and the double→single
`eqToHom ⊗ eqToHom` wrapper composition (`tensorHom_comp_tensorHom` +
`eqToHom_trans`) — to a pure spelling bridge between the positive-leg arity
`M = (-(p+(q+1))).toNat` and the negative-leg arity `M' = (-(p+1+q)).toNat`.
These are equal as naturals (`hMM'`) but not definitionally, and the mismatch
occurs inside the dependent `eqToHom`/`Fin.cast` proof witnesses, so `rw`/`simp`
motives are not type correct; `subst hMM'` collapses the two frames and the
residual differs only by proof-irrelevant `Fin.cast`/`eqToHom` witnesses.

blueprint.tex `cup:tate` (proof, negPos interior seam, term2 frame, `.toNat`
spelling reconciliation). -/
theorem negPos_AW_term2_frame_reconcile (p q : ℤ) (M M' : ℕ) [NeZero M] [NeZero M']
    (hMM' : M = M')
    (hf : -(↑(q.toNat + 1) : ℤ) - ↑M = p) (hf' : -(↑(q.toNat + 1) : ℤ) - ↑M' = p)
    (hb : (↑(q.toNat + 1) : ℤ) - 1 = q)
    (hcM : M = termEntries (p + q + 1)) (hcM' : M' = termEntries (p + q + 1))
    (hsn : termEntries ((↑(q.toNat + 1) : ℤ) - 1) = q.toNat + 1)
    (c : Fin (termEntries (p + q + 1)) → H) :
    (MonoidalCategory.tensorHom (eqToHom (congrArg (X).X hf))
        (eqToHom (congrArg (X).X hb))).hom
      (∑ x : Fin (q.toNat + 1) → H,
        (mixedNegIso k H (q.toNat + 1) M).inv.hom
            (MonoidAlgebra.single
              (fun i => Fin.append (fun i => c (Fin.cast hcM i)) x
                (Fin.cast (Nat.add_comm (q.toNat + 1) M) i)) (1 : k))
          ⊗ₜ[k]
          (termIso k H ((↑(q.toNat + 1) : ℤ) - 1)).inv.hom
            (∑ x_1 : Fin (q.toNat + 1),
              (Int.negOnePow ((x_1 : ℕ) : ℤ) : ℤ) •
                MonoidAlgebra.single
                  (fun j => (Fin.snoc (faceDrop x_1 (fun j' => x j'.rev))
                    (sigmaLast M (fun i => c (Fin.cast hcM i))) :
                      Fin (q.toNat + 1) → H) (Fin.cast hsn j)) (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (X).X hf'))
          (eqToHom (congrArg (X).X hb))).hom
        (∑ x : Fin (q.toNat + 1) → H,
          (mixedNegIso k H (q.toNat + 1) M').inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append (fun i => c (Fin.cast hcM' i)) x
                  (Fin.cast (Nat.add_comm (q.toNat + 1) M') i)) (1 : k))
            ⊗ₜ[k]
            (termIso k H ((↑(q.toNat + 1) : ℤ) - 1)).inv.hom
              (∑ x_1 : Fin (q.toNat + 1),
                (Int.negOnePow ((x_1 : ℕ) : ℤ) : ℤ) •
                  MonoidAlgebra.single
                    (fun j => (Fin.snoc (faceDrop x_1 (fun j' => x j'.rev))
                      (sigmaLast M' (fun i => c (Fin.cast hcM' i))) :
                        Fin (q.toNat + 1) → H) (Fin.cast hsn j)) (1 : k))) := by
  subst hMM'; rfl

/-- Two `insertNth`s agree when their base arities agree (`hNM`), their insertion
positions and query indices have the same underlying value, and their bases agree through
the arity cast. -/
private lemma insertNth_apply_cast_congr {α : Type*} (τ : α) {N M : ℕ} (hNM : N = M)
    (P : Fin (N + 1)) (P' : Fin (M + 1)) (hP : (P : ℕ) = (P' : ℕ)) (f : Fin N → α)
    (g : Fin M → α) (hf : ∀ j : Fin N, f j = g (Fin.cast hNM j)) (j : Fin (N + 1))
    (j' : Fin (M + 1)) (hj : (j : ℕ) = (j' : ℕ)) :
    (P.insertNth τ f : Fin (N + 1) → α) j = (P'.insertNth τ g : Fin (M + 1) → α) j' := by
  subst hNM
  have hfg : f = g := by funext x; rw [hf x, Fin.cast_eq_self]
  subst hfg
  obtain rfl : P = P' := Fin.ext hP
  obtain rfl : j = j' := Fin.ext hj
  rfl

omit [Group H] [Finite H] [DecidableEq H] in
/-- A non-last (`castSucc`) insertion preserves the last vertex `sigmaLast` (the positive
block of STEP 2 of `diagonalφ_chain_negPos_interior`). -/
private lemma negPos_interior_sigmaLast_insertNth (p q : ℤ) (hs : p + q < 0)
    [NeZero (-(p + 1 + q)).toNat] [NeZero (-(p + q)).toNat]
    (c : Fin (termEntries (p + q + 1)) → H)
    (hσ : (-(p + 1 + q)).toNat = termEntries (p + q + 1)) (pos : Fin (-(p + 1 + q)).toNat)
    (τ : H) :
    (sigmaLast (-(p + 1 + q)).toNat fun i => c (Fin.cast hσ i))
      = sigmaLast (-(p + q)).toNat
          (fun i => Fin.insertNth (α := fun _ => H) ((finCongr hσ) pos).castSucc τ c
            (Fin.cast (show (-(p + q)).toNat = termEntries (p + q + 1) + 1 by omega) i)) := by
  simp only [sigmaLast]
  rw [Fin.insertNth_apply_above]
  · simp only [eq_rec_constant]
    congr 1
    apply Fin.ext
    simp only [Fin.val_pred, Fin.val_cast]
    omega
  · rw [Fin.lt_def]
    simp only [Fin.val_castSucc, Fin.val_cast, finCongr_apply]
    omega

-- blueprint.tex `cup:tate` (interior `p + q ≤ -2` branch of `diagonalφ_chain_negPos`;
-- extracted to keep the parent proof short).
-- Long proof (168 lines, was 176), PORT_STANDARD rule 7.
-- * Is the length necessary? Already extracted from `diagonalφ_chain_negPos`. Necessary: basis
--   reduction, two leg expansions, leading-slice peel matched with
--   `negPos_AW_lhs_term2_leading_match`.
-- * A general lemma to extract, or a construction to fix? General lemma: the shared
--   `termIso`-basis-single ext preamble (`termIso_inv_single_hom_ext`).
-- * Suboptimal or circular? Not circular.
private theorem diagonalφ_chain_negPos_interior (p q : ℤ) (hp : p ≤ -1) (hq : 0 ≤ q)
    (hs : p + q < 0) (hb : ¬p + q = -1) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  have : NeZero (-(p + q)).toNat := ⟨by omega⟩
  rw [diagonalφ_negPos k H p q hp hq hs]
  -- Interior `p + q ≤ -2`: both neighbours stay in the `phiNegPos` branch.
  have : NeZero (-(p + 1 + q)).toNat := ⟨by omega⟩
  have : NeZero (-(p + (q + 1))).toNat := ⟨by omega⟩
  have : NeZero (q + 1).toNat := ⟨by omega⟩
  rw [diagonalφ_negPos k H (p + 1) q (by omega) hq (by omega),
      diagonalφ_negPos k H p (q + 1) hp (by omega) (by omega)]
  -- Reduce to evaluation on a permutation-basis single `(termIso (p+q+1)).inv.hom (single c 1)`.
  refine termIso_inv_single_hom_ext k H fun c => ?_
  simp only [Rep.hom_comp, Rep.add_hom, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply]
  -- LHS: expand to the signed Alexander–Whitney insertion double sum.
  rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    diagonalφ_negPos_lhs_single k H p q hq (by omega) c 1]
  rw [diagonalφ_chain_negPos_interior_lhs_termIso_single k H p q hq (by omega) c 1]
  rw [eqToHom_termIso_inv_single' (k := k) (H := H) (a := p + q + 1) (b := p + 1 + q)
      (by ring)]
  rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    reindexDiag_phiNegPos_comp_dTensorOne_termIso_inv_single k H q.toNat (-(p + 1 + q)).toNat
      (p + 1 + q) (p + 1) q p (by omega) (by omega) (by omega) (by omega)]
  rw [phiNegPos_comp_dTensorOne_mixedDomainIso_inv_single k H q.toNat (-(p + 1 + q)).toNat]
  -- The negative `(p+1, q)` leg is expanded; now expand the positive `(p, q+1)` leg.
  rw [Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    eqToHom_termIso_inv_single' (k := k) (H := H) (a := p + q + 1) (b := p + (q + 1))
      (by ring),
    ← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
    -- Normalize `phiNegPos (q + 1).toNat` to the succ-normal `phiNegPos (q.toNat + 1)`.
    reindexDiag_phiNegPos_arity_congr k H (q + 1).toNat (q.toNat + 1)
      (-(p + (q + 1))).toNat (by omega) _ _ _ (by omega) (by omega) (by omega),
    reindexDiag_phiNegPos_comp_oneTensorD_termIso_inv_single' k H
      (q.toNat + 1) (-(p + (q + 1))).toNat
      (p + (q + 1)) p (q + 1) q (by omega) (by omega) (by omega) (by omega),
    phiNegPos_comp_oneTensorD_mixedDomainIso_inv_single'_split k H
      q.toNat (-(p + (q + 1))).toNat (((q.toNat + 1 : ℕ) : ℤ) - 1) (by omega)
      (show termEntries (((q.toNat + 1 : ℕ) : ℤ) - 1) = q.toNat + 1 by
        rw [show (((q.toNat + 1 : ℕ) : ℤ) - 1) = ((q.toNat : ℕ) : ℤ) by push_cast; ring,
          termEntries_ofNat])]
  -- Peel the leading insertion slice `pos = last` and match it with `term2_leading`.
  rw [Fin.sum_univ_castSucc,
    negPos_AW_lhs_term2_leading_match_interior k H p q hq (by omega) c,
    -- Normalize the `term2_leading` arity `(q + 1).toNat` to `q.toNat + 1`.
    negPos_AW_term2_leading_arity_congr k H p q (-(p + (q + 1))).toNat
      (q + 1).toNat (q.toNat + 1) (by omega)
      (by omega) (by omega)
      (show termEntries (((q + 1).toNat : ℤ) - 1) = (q + 1).toNat by
        rw [show (((q + 1).toNat : ℤ) - 1) = (((q + 1).toNat - 1 : ℕ) : ℤ) by omega,
          termEntries_ofNat]; omega)
      (by omega) (by omega)
      (show termEntries (((q.toNat + 1 : ℕ) : ℤ) - 1) = q.toNat + 1 by
        rw [show (((q.toNat + 1 : ℕ) : ℤ) - 1) = ((q.toNat : ℕ) : ℤ) by push_cast; ring,
          termEntries_ofNat])
      (fun i : Fin (-(p + (q + 1))).toNat =>
        c (finCongr
          ((termEntries_neg (-(p + (q + 1))).toNat).symm.trans
            (congrArg termEntries
              (show (-((-(p + (q + 1))).toNat : ℤ)) = p + q + 1 by omega))) i))]
  -- Distribute the RHS over its summands.
  conv_rhs => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib,
    smul_add]
  -- Normalize the two leading summands to a common form.
  simp only [Int.cast_smul_eq_zsmul, finCongr_apply, Fin.cast_cast]
  -- Cancel the shared leading term: `LHS_rest = ↑p.negOnePow • term2_rest + term1`.
  conv_rhs => rw [add_comm, add_assoc]
  conv_lhs => rw [add_comm]
  rw [add_right_inj]
  -- STEP 1: split `term1` into its cRegion and tRegion parts.
  have hσ : (-(p + 1 + q)).toNat = termEntries (p + q + 1) := by
    rw [show (p + q + 1 : ℤ) = -(((-(p + 1 + q)).toNat : ℕ) : ℤ) by omega,
      termEntries_neg]
  have e :=
    (phiNegPos_comp_dTensorOne_mixedDomainIso_inv_single k H q.toNat (-(p + 1 + q)).toNat
        (fun i => c (finCongr hσ i))).symm.trans
      (phiNegPos_dTensorOne_mixedDomainIso_ct_split k H q.toNat (-(p + 1 + q)).toNat
        (fun i => c (finCongr hσ i)))
  simp only [finCongr_apply] at e
  rw [e, map_add]
  -- Remaining: STEP 2 `cRegion = LHS_rest`, STEP 3 `tRegion + ↑p.negOnePow • term2_rest = 0`.
  have key : ∀ {M : Type _} [AddCommMonoid M] (a b lhs : M),
      b = 0 → a = lhs → lhs = a + b := by
    intro M _ a b lhs hb ha; rw [hb, add_zero, ha]
  conv_rhs => rw [add_comm, add_assoc]
  refine key _ _ _ ?step3 ?step2
  · -- STEP 3: tRegion cancel against ↑p.negOnePow • term2_rest
    have hkey := negPos_AW_interior_term1_tRegion_cancel (k := k) (H := H)
      q.toNat (-(p + 1 + q)).toNat (fun i => c (Fin.cast hσ i))
    simp only [finCongr_apply] at hkey
    have hcong := congrArg (Rep.Hom.hom
      (MonoidalCategory.tensorHom
        (eqToHom (congrArg (X).X
          (show -(↑q.toNat : ℤ) - (((-(p + 1 + q)).toNat + 1 : ℕ) : ℤ) = p by omega)))
        (eqToHom (congrArg (X).X (show (↑q.toNat : ℤ) = q by omega))))) hkey
    simp only [map_add, map_smul, map_zero] at hcong
    -- `convert` against `negPos_AW_interior_term1_tRegion_cancel`; the residual is the term2 frame.
    convert hcong using 2
    -- (1) sign: `↑↑` k-smul to `↑` zsmul, then the exponent `-q.toNat - (N1+1) = p`.
    simp only [Int.cast_smul_eq_zsmul]
    -- `simp only [h]`, not `rw`: the exponent occurs inside `eqToHom`/`Fin.cast` proof witnesses.
    have hexp : -(q.toNat : ℤ) - (((-(p + 1 + q)).toNat + 1 : ℕ) : ℤ) = p := by omega
    simp only [hexp]
    -- (2) Compose the double `eqToHom ⊗ eqToHom` wrapper into one.
    rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp,
      MonoidalCategory.tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_trans]
    -- The scalars now agree (`↑p.negOnePow`); drop them.
    congr 1
    -- (3) `.toNat` spelling bridge `(-(p+(q+1))).toNat = (-(p+1+q)).toNat`, via `subst`.
    exact negPos_AW_term2_frame_reconcile k H p q (-(p + (q + 1))).toNat
      (-(p + 1 + q)).toNat (by omega) (by omega) (by omega) (by omega)
      (by rw [show (p + q + 1 : ℤ) = -(((-(p + (q + 1))).toNat : ℕ) : ℤ) by omega,
        termEntries_neg])
      hσ
      (by rw [show ((↑(q.toNat + 1) : ℤ) - 1) = ((q.toNat : ℕ) : ℤ) by push_cast; ring,
        termEntries_ofNat])
      c
  · -- STEP 2: cRegion reshape onto LHS_rest
    classical
    simp only [map_sum, Finset.smul_sum, one_mul,
      Rep.hom_tensorHom, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    -- Reorder/reindex the two triple sums to a common iterated form.
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (finCongr hσ) _ _ (fun pos => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun τ _ =>
      Finset.sum_congr rfl (fun t _ => ?_))
    -- Sum-free per-tuple tensor equality (child -6-2-1-1-1).
    rw [show (((finCongr hσ) pos).castSucc : ℕ) = (pos.castSucc : ℕ) by
          simp [finCongr_apply, Fin.val_castSucc, Fin.val_cast]]
    rw [Representation.IntertwiningMap.tensor_apply,
        Representation.IntertwiningMap.tensor_apply,
        mixedNegIso_inv_single_termIso, mixedNegIso_inv_single_termIso,
        mixedPosIso_inv_single_termIso, mixedPosIso_inv_single_termIso,
        ← ma_smul_single_one _ ((-1 : k) ^ (↑pos.castSucc : ℕ)),
        map_smul, map_smul, map_smul,
        eqToHom_termIso_inv_single' k H
          (-(q.toNat : ℤ) - (((-(p + 1 + q)).toNat + 1 : ℕ) : ℤ)) p (by omega),
        eqToHom_termIso_inv_single' k H
          (-(q.toNat : ℤ) - ((-(p + q)).toNat : ℤ)) p (by omega),
        eqToHom_termIso_inv_single' k H (q.toNat : ℤ) q (by omega),
        eqToHom_termIso_inv_single' k H (q.toNat : ℤ) q (by omega)]
    refine congr_arg₂ (· ⊗ₜ[k] ·) ?neg ?pos
    case neg =>
      -- Negative block: `Fin.append`/`insertNth` per-index tuple equality.
      refine congrArg _ (congrArg (termIso k H p).inv.hom
        (congrArg (MonoidAlgebra.single · (1 : k)) ?_))
      funext i
      simp only [Fin.append, Fin.addCases, Fin.val_cast, finCongr_apply, Fin.cast_cast,
        eq_rec_constant]
      split_ifs with h1 h2
      · -- both indices land in the negative (insertNth) block
        refine insertNth_apply_cast_congr τ hσ _ _ ?_ _ _ ?_ _ _ ?_
        · simp [Fin.val_cast]
        · intro j; rfl
        · simp [Fin.val_cast]
      · exfalso; omega
      · exfalso; omega
      · -- both indices land in the `t` block
        congr 1
        exact Fin.ext (by simp only [Fin.val_subNat, Fin.val_cast]; omega)
    case pos =>
      -- Positive block: `Fin.snoc`/`sigmaLast` per-index tuple equality.
      refine congrArg (termIso k H q).inv.hom
        (congrArg (MonoidAlgebra.single · (1 : k)) ?_)
      funext i
      -- Both `Fin.snoc` share the base `fun j => t j.rev`; the non-last insertion
      -- preserves the last vertex.
      rw [negPos_interior_sigmaLast_insertNth H p q hs c hσ pos τ]

/-- **The chain identity, restricted to `p ≤ -1, q ≥ 0, p + q < 0`** (the
`phiNegPos` branch of `diagonalφ`).  The neighbours `(p+1, q)`, `(p, q+1)` may
cross into the `phiMinusPlus` branch at the boundary `p + q = -1` (where
`p+q+1 = 0`), and `(p+1, q)` further crosses to the positive `phiNonneg` branch
when `p = -1` (forcing `q = 0`); those crossings are dispatched by casing on
`p + q = -1` and `p = -1`, reducing each occurrence to its branch formula.

blueprint.tex `cup:tate` (proof, mixed degree formula). -/
-- Long proof (46 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Necessary: four-way case split, each branch one `exact` or a short
--   reduction.
-- * A general lemma to extract, or a construction to fix? Branches already extracted.
-- * Suboptimal or circular? Not circular.
theorem diagonalφ_chain_negPos (p q : ℤ) (hp : p ≤ -1) (hq : 0 ≤ q)
    (hs : p + q < 0) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  -- Reduce the `(p,q)` occurrence to `phiNegPos`; then case on the boundary
  -- `p+q = -1` (neighbours cross to `phiMinusPlus`) vs the interior `p+q ≤ -2`
  -- (neighbours stay `phiNegPos`), and, on the boundary, on `p = -1` (where the …
  by_cases hb : p + q = -1
  · have : NeZero (-(p + q)).toNat := ⟨by omega⟩
    rw [diagonalφ_negPos k H p q hp hq hs]
    by_cases hpb : p = -1
    · -- `p = -1` (so `q = 0`): `(p+1,q) = (0,q)` is `phiNonneg`,
      -- `(p,q+1) = (-1,q+1)` is `phiMinusPlus`.
      rw [diagonalφ_pos k H (p + 1) q (by omega) hq,
          diagonalφ_minusPlus k H p (q + 1) hp (by omega) (by omega)]
      subst hpb
      obtain rfl : q = 0 := by omega
      refine termIso_inv_single_hom_ext k H fun c => ?_
      -- The equation is now reduced to evaluation on the permutation-basis single
      -- `(termIso (-1+0+1)).inv (single c 1)`, with the RHS split into its two
      -- summands (the `phiNonneg` seam term and the `Int.negOnePow (-1) = -1` …
      simp only [Rep.add_hom, Rep.zsmul_hom, Rep.hom_comp,
        Representation.IntertwiningMap.coe_add, Representation.IntertwiningMap.coe_zsmul,
        Pi.add_apply, Pi.smul_apply, Representation.IntertwiningMap.comp_apply]
      -- Discharge the three legs with the bundled `reindexDiag`/`eqToHom` transport
      -- lemmas (all defeq-tolerant against the un-reduced `toNat`/numeral degree
      -- literals and proof-irrelevant `reindexDiag` frame proofs), leaving exactly …
      conv in (reindexDiag k H _ _ _ (phiNegPos k H (Int.toNat 0) (-(-1 + 0)).toNat)) =>
        change reindexDiag k H (by norm_num) (by norm_num) (by norm_num) (phiNegPos k H 0 1)
      refine (reindexDiag_phiNegPos_comp_dcomp_seam_single k H (-1 + 0) (by norm_num) c).trans ?_
      refine (diagonalφ_chain_negPos_corner_AW_match k H c).trans ?_
      refine congr_arg₂ (· + ·)
        (reindexDiag_phiNonneg00_comp_seamTensorOne_termIso_inv_single_corner k H c).symm ?_
      exact congrArg (fun x => ((-1 : ℤ).negOnePow : ℤ) • x)
        (diagonalφ_chain_negPos_term2_transport k H c).symm
    · -- `p ≤ -2`, `p+q = -1`: both neighbours are `phiMinusPlus`.
      -- After substituting both neighbour branch formulas the goal is exactly the
      -- seam-boundary matching identity `diagonalφ_negPos_seam_matching`.
      rw [diagonalφ_minusPlus k H (p + 1) q (by omega) hq (by omega),
          diagonalφ_minusPlus k H p (q + 1) hp (by omega) (by omega)]
      exact diagonalφ_negPos_seam_matching k H p q (by omega) hq hb
  · exact diagonalφ_chain_negPos_interior k H p q hp hq hs hb

/-- **The chain identity `eq:cup-diag-chain` for the assembled explicit family
`diagonalφ`, for all `p, q ∈ ℤ`.**  This is the load-bearing verification of
`cup:tate` (the blueprint remark: the only nontrivial one).  It matches the
`DiagonalApprox.chain` field verbatim (with `φ := diagonalφ`) and so is directly
consumable by `cup-12-1-3` to build `DiagonalApprox`.  The proof dispatches by
the six sign ranges of `diagonalφ` to the range-restricted lemmas above.

blueprint.tex `cup:tate` (eq. `cup-diag-chain`). -/
theorem diagonalφ_chain (p q : ℤ) :
    (X).d (p + q + 1) (p + q) ≫ diagonalφ k H p q
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ diagonalφ k H (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))
        + (Int.negOnePow p : ℤ) •
          ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ diagonalφ k H p (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)) := by
  by_cases hp : 0 ≤ p
  · by_cases hq : 0 ≤ q
    · exact diagonalφ_chain_pos k H p q hp hq
    · rw [not_le] at hq
      by_cases hs : 0 ≤ p + q
      · exact diagonalφ_chain_plusMinus k H p q hp (by omega) hs
      · exact diagonalφ_chain_posNeg k H p q hp (by omega) (by omega)
  · rw [not_le] at hp
    by_cases hq : 0 ≤ q
    · by_cases hs : 0 ≤ p + q
      · exact diagonalφ_chain_minusPlus k H p q (by omega) hq hs
      · exact diagonalφ_chain_negPos k H p q (by omega) hq (by omega)
    · rw [not_le] at hq
      exact diagonalφ_chain_neg k H p q (by omega) (by omega)


omit [DecidableEq H] in
/-- **Existence of a diagonal approximation** on the complete standard resolution
(`cup:tate`, the load-bearing construction), assembled from the explicit family
`diagonalφ`, the chain identity `diagonalφ_chain` and the augmentation
normalisation `diagonalφ_aug`.

blueprint.tex `cup:tate` (eq. `cup-diag-chain`, `cup-diag-aug`). -/
theorem exists_diagonalApprox : Nonempty (DiagonalApprox k H) := by
  classical
  exact ⟨{ φ := diagonalφ k H
           chain := diagonalφ_chain k H
           aug := diagonalφ_aug k H }⟩

end Assembly

end groupCohomology
