/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChainPlusMinus

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedBridge


/-!
# `reindexDiag`/`eqToHom` transport bridges for the `q = -1` boundary of the
`phiPlusMinus` chain (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, norm seam, `q = -1`
boundary).

Shared substrate for the boundary branch (`0 ≤ p`, `q = -1`, `0 ≤ p + q`, i.e.
`1 ≤ p`) of `groupCohomology.diagonalφ_chain_plusMinus` (`CFT/Cup/Diagonal.lean`,
`sorry -- proof: cup-12-1-2-3-2-4-4`).

At the boundary `q = -1` the neighbour `(p, q + 1) = (p, 0)` is the *positive*
branch `phiNonneg p 0` and the second-factor differential `X.d 0 (-1)` is the
norm seam `∑_{h : H} single (fun _ => h) 1`.  After `diagonalφ_pos` rewrites this
neighbour to its `reindexDiag (phiNonneg p.toNat 0)` normal form, the RHS term-2
leg of the chain identity is a `reindexDiag`/`eqToHom` degree transport wrapped
around the already-completed clean-ℕ-degree norm-seam helper
`groupCohomology.phiNonneg_comp_oneTensorDSeam_termIso_inv_single` (`CFT/Cup/Diagonal.lean`,
task `cup-12-1-2-3-2-3`).  This file bridges those transports on a
permutation-module basis single tuple.

## Main declarations

* `groupCohomology.term2_reindexDiag_boundary_termIso_inv_single` — the **RHS term-2
  bridge** (`cup-12-1-2-3-2-4-3`): evaluates the integer-degree/`reindexDiag`
  term-2 leg `(eqToHom ≫ reindexDiag (phiNonneg p.toNat 0)) ≫ (𝟙 ⊗ X.d (-1+1) (-1))`
  on a basis single, reconciling the leading `eqToHom`/`reindexDiag` and trailing
  `eqToHom ⊗ eqToHom` transports with the clean norm-seam τ-sum.
* `groupCohomology.d_eqToHom_phiPlusMinus_int_single` — integer-frame LHS kernel
  (`cup:tate`, LHS face sum).
* `groupCohomology.diagonalφ_plusMinus_boundary_lhs_single` — the LHS bridge lemma,
  consumed by the final `q = -1` boundary assembly `cup-12-1-2-3-2-4-4`.
* `groupCohomology.phiPlusMinus_one_comp_dTensorOne_reindexDiag_termIso_inv_single` —
  the **term1 (∂⊗1) bridge**: the `reindexDiag`/integer-degree term1 leg of the
  `q = -1` boundary equals the `eqToHom`-transport of the clean-ℕ-degree helper
  `phiPlusMinus_one_comp_dTensorOne_termIso_inv_single` (clean degree `P+1`,
  `q = 1`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteChainPlusMinusBoundary : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

/-- Recast the `ℕ`-degree arguments of `phiPlusMinus` through `eqToHom`s.  Used to
turn the `.toNat` boundary arguments into their evaluated `ℕ` literals without a
dependent `rw`. -/
private lemma phiPlusMinus_arg_recast (p p' q q' : ℕ) (hp : p = p') (hq : q = q')
    (h : 1 ≤ q) (h' : 1 ≤ q') :
    phiPlusMinus k H p q h
      = eqToHom (by rw [hp]) ≫ phiPlusMinus k H p' q' h'
          ≫ eqToHom (by rw [hp, hq]) := by
  subst hp; subst hq; simp

omit [Finite H] [DecidableEq H] in
/-- Three consecutive `eqToHom` transports collapse to a single one. -/
private lemma eqToHom_hom3 {U V W T : Rep k H} (h1 : U = V) (h2 : V = W) (h3 : W = T)
    (x : U.V) :
    (eqToHom h3).hom ((eqToHom h2).hom ((eqToHom h1).hom x))
      = (eqToHom (h1.trans (h2.trans h3))).hom x := by
  subst h1; subst h2; subst h3; simp

omit [Finite H] [DecidableEq H] in
/-- `tensorHom` of two `eqToHom`s is the `eqToHom` of the tensored object equality. -/
private lemma tensor_eqToHom {U U' V V' : Rep k H} (h1 : U = U') (h2 : V = V') :
    MonoidalCategory.tensorHom (eqToHom h1) (eqToHom h2)
      = eqToHom (by rw [h1, h2]) := by
  subst h1; subst h2; simp

omit [Finite H] [DecidableEq H] in
/-- Recast the degrees of a `(X.d ⊗ 𝟙)` first-factor differential tensor through
`eqToHom`s. -/
private lemma dTensorId_recast (a a' b b' e e' : ℤ) (ha : a = a') (hb : b = b')
    (he : e = e') :
    MonoidalCategory.tensorHom ((X).d a b) (𝟙 ((X).X e))
      = eqToHom (by rw [ha, he]) ≫
          MonoidalCategory.tensorHom ((X).d a' b') (𝟙 ((X).X e'))
          ≫ eqToHom (by rw [hb, he]) := by
  subst ha; subst hb; subst he; simp

/-- **term1 (∂⊗1) `reindexDiag` transport bridge** (`cup:tate`, `q = -1` boundary).

After the boundary substitutions `q = -1`, `p = ↑P + 1` the `(∂ ⊗ 1)` term1 leg of
`diagonalφ_chain_plusMinus` is the integer-degree / `reindexDiag` / `eqToHom`
composite

  `(eqToHom … ≫ reindexDiag … (phiPlusMinus (↑P+1+1+-1).toNat (- -1).toNat …))
      ≫ (X.d (↑P+1+1) (↑P+1) ⊗ₘ 𝟙 (X.X (-1)))`.

Evaluated on the domain basis single `single c r` (transported through
`termIso (↑P+1+ -1+1)`), it equals the `eqToHom`-transport (into the boundary
codomain degrees `(↑P+1, -1)`) of the clean-ℕ-degree term1 kernel
`(X.d (↑(P+1)+↑1) ↑(P+1) ⊗ₘ 𝟙 (X.X (-↑1))) ∘ phiPlusMinus (P+1) 1` applied to the
`finCongr`-recast tuple `c'` on the clean domain `termIso ↑(P+1)`.

The real content is the degree bridge `↑P+1+1+-1 = ↑P+1`, `(↑P+1+1+-1).toNat = P+1`,
`(- -1).toNat = 1`, `↑(P+1) = ↑P+1`, `-↑1 = -1`, reconciled via `eqToHom`/`congr`
(NOT bare `simp`, which is UNUSED on the dependent `X.d`/`X.X` index positions).
The clean kernel is then discharged by
`phiPlusMinus_one_comp_dTensorOne_termIso_inv_single` (task `cup-12-1-2-3-2-2`).
Consumed by the boundary assembly `cup-12-1-2-3-2-4-4`.

blueprint.tex `cup:tate` (proof, mixed degree formula, term1). -/
lemma phiPlusMinus_one_comp_dTensorOne_reindexDiag_termIso_inv_single (P : ℕ)
    (c : Fin (termEntries ((P : ℤ) + 1 + -1 + 1)) → H) (r : k) :
    ((eqToHom (show (X).X ((P : ℤ) + 1 + -1 + 1) = (X).X ((P : ℤ) + 1 + 1 + -1) by
            rw [show ((P : ℤ) + 1 + -1 + 1) = (P : ℤ) + 1 + 1 + -1 by ring])
          ≫ reindexDiag k H (by omega) (by omega) (by omega)
              (phiPlusMinus k H ((P : ℤ) + 1 + 1 + -1).toNat (-(-1 : ℤ)).toNat (by omega)))
        ≫ MonoidalCategory.tensorHom ((X).d ((P : ℤ) + 1 + 1) ((P : ℤ) + 1))
            (𝟙 ((X).X (-1)))).hom
      ((termIso k H ((P : ℤ) + 1 + -1 + 1)).inv.hom (MonoidAlgebra.single c r))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (((P + 1 : ℕ) : ℤ)) = (X).X ((P : ℤ) + 1) by
              congr 1))
            (eqToHom (show (X).X (-((1 : ℕ) : ℤ)) = (X).X (-1) by norm_num))).hom
          ((MonoidalCategory.tensorHom
              ((X).d (((P + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) ((P + 1 : ℕ) : ℤ))
              (𝟙 ((X).X (-((1 : ℕ) : ℤ))))).hom
            ((phiPlusMinus k H (P + 1) 1 le_rfl).hom
              ((termIso k H ((P + 1 : ℕ) : ℤ)).inv.hom
                (MonoidAlgebra.single
                  (c ∘ finCongr (congrArg termEntries
                    (show (((P + 1 : ℕ) : ℤ)) = (P : ℤ) + 1 + -1 + 1 by push_cast; ring)))
                  r)))) := by
  -- Peel the outer composites and unfold `reindexDiag`, exposing the leading
  -- domain `eqToHom`s (before `phiPlusMinus`) and the trailing
  -- `tensorHom (eqToHom) (eqToHom)` codomain transports (before `X.d ⊗ 𝟙`).
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      reindexDiag]
  rw [phiPlusMinus_arg_recast k H ((P:ℤ)+1+1+-1).toNat (P+1) (-(-1:ℤ)).toNat 1
        (by omega) (by omega) (by omega) le_rfl]
  have single_r : ∀ {n : ℕ} (t : Fin n → H),
      (MonoidAlgebra.single t r : (Rep.ofMulAction k H (Fin n → H)).V)
        = r • MonoidAlgebra.single t (1:k) := fun t => by
    rw [MonoidAlgebra.smul_single', mul_one]
  simp only [single_r, map_smul]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  congr 1
  -- Collapse the LHS domain `eqToHom`s into the clean `termIso ↑(P+1)` frame.
  rw [eqToHom_termIso_inv_single', eqToHom_termIso_inv_single',
      eqToHom_termIso_inv_single'] <;> try omega
  -- Recast the LHS differential into the clean `↑(P+1)+↑1 → ↑(P+1)` frame.
  rw [dTensorId_recast k H ((P:ℤ)+1+1) (((P+1:ℕ):ℤ)+((1:ℕ):ℤ)) ((P:ℤ)+1)
        (((P+1:ℕ):ℤ)) (-1) (-((1:ℕ):ℤ))
        (by omega) (by omega) (by omega)]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, tensor_eqToHom]
  rw [eqToHom_hom3]
  simp only [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply, Fin.cast_cast,
    finCongr_apply, Function.comp_def]

/-- **RHS term-2 (`1 ⊗ ∂`, norm seam) `reindexDiag` transport bridge at the
boundary `q = -1`** (`cup:tate`).

For `0 ≤ p`, `1 ≤ p` (so the boundary neighbour `(p, 0)` is nonnegative), the
integer-degree/`reindexDiag` term-2 leg of `diagonalφ_chain_plusMinus` at
`q = -1` — the degree-transported positive neighbour
`φ_{p,0} = reindexDiag (phiNonneg p.toNat (-1+1).toNat)` post-composed with the
right-factor norm-seam differential `𝟙 ⊗ X.d (-1+1) (-1)` — evaluated on a basis
single `single c r` (transported through `termIso (p + -1 + 1)`), equals the
`r`-scaled clean norm-seam τ-sum coming from
`phiNonneg_comp_oneTensorDSeam_termIso_inv_single` (clean degree `p.toNat`, second
parameter `0`): the (unchanged) front block tensored with the `H`-norm sum
`∑_{h : H} single (fun _ => h) 1`.

The degree bridge collapses `↑p.toNat = p`, `(-1+1).toNat = 0`, `-1+1 = 0` and the
leading `eqToHom`/`reindexDiag` and trailing `eqToHom ⊗ eqToHom` transports via an
`eqToHom`/`congr` bridge (not bare `simp`).

blueprint.tex `cup:tate` (proof, norm seam, `q = -1` boundary, term2). -/
theorem term2_reindexDiag_boundary_termIso_inv_single
    (p : ℤ) (hp : 0 ≤ p) (hp1 : 1 ≤ p)
    (c : Fin (termEntries (p + -1 + 1)) → H) (r : k) :
    ((eqToHom (show (X).X (p + -1 + 1) = (X).X (p + (-1 + 1)) by
            rw [show (p + -1 + 1 : ℤ) = p + (-1 + 1) by ring])
          ≫ reindexDiag k H (by omega) (by omega) (by omega)
              (phiNonneg k H p.toNat (-1 + 1).toNat))
        ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (-1 + 1) (-1))).hom
      ((termIso k H (p + -1 + 1)).inv.hom (MonoidAlgebra.single c r))
      = r • (((termIso k H p).inv.hom
              (MonoidAlgebra.single
                ((phiNonnegBasis (H := H) p.toNat 0
                    (c ∘ finCongr (by
                      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
                      rw [show ((n : ℤ) + -1 + 1) = ((n : ℤ)) by ring]
                      simp [termEntries_ofNat]))).1 ∘
                  finCongr (by
                    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
                    simp [termEntries_ofNat] : termEntries p = p.toNat + 1))
                (1 : k)))
            ⊗ₜ[k] ((termIso k H (-1 : ℤ)).inv.hom
              (∑ h : H, MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  rw [show MonoidAlgebra.single c r = r • MonoidAlgebra.single c (1 : k) by
        rw [MonoidAlgebra.smul_single', mul_one]]
  simp only [map_smul]
  refine congrArg (r • ·) ?_
  simp only [reindexDiag, Rep.hom_comp, Rep.hom_tensorHom,
    Representation.IntertwiningMap.comp_apply]
  rw [eqToHom_termIso_inv_single' k H ((n : ℤ) + -1 + 1) ((n : ℤ) + (-1 + 1)) (by omega) c]
  conv in (Rep.Hom.hom (phiNonneg k H ((↑n : ℤ)).toNat (-1 + 1).toNat)) _ =>
    rw [eqToHom_termIso_inv_single']
  -- The tuple is typed `Fin (termEntries ↑(p+q)) → H` (the `termIso` carrier), so use the
  -- primed restatement `phiNonneg_hom_termIso_inv_single'`, whose binder has that type: a plain
  -- `rw` then matches (the unprimed lemma's literal `Fin (p + q + 1)` binder did not match
  -- under plain `rw`).
  have key := phiNonneg_hom_termIso_inv_single' k H ((↑n : ℤ)).toNat (-1 + 1).toNat
    (fun i =>
      c (Fin.cast (show termEntries ((n : ℤ) + (-1 + 1)) = termEntries ((n : ℤ) + -1 + 1) by
            congr 1; ring)
        (Fin.cast (show termEntries (↑((↑n : ℤ).toNat + (-1 + 1).toNat))
              = termEntries ((n : ℤ) + (-1 + 1)) by congr 1)
          i)))
  rw [key]
  rw [Representation.IntertwiningMap.tensor_apply,
    Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ ?_
  · simp only [Rep.hom_id, Representation.IntertwiningMap.id_apply]
    -- The tuple `(phiNonnegBasis …).1 : Fin (a + 1) → H` is literal-typed, so the `_ofNat`
    -- restatement of `eqToHom_termIso_inv_single'` matches it under plain `rw`; the residual
    -- `Fin.cast`-vs-`finCongr` / `∘`-vs-lambda relabelling is unfolded by `finCongr_apply` and
    -- `Function.comp_def`, after which the goal closes by `rfl` at implicit transparency.
    rw [eqToHom_termIso_inv_single_ofNat k H ((↑n : ℤ).toNat) (↑n) (by omega)]
    simp only [finCongr_apply, Function.comp_def]
    rfl
  · have h2 := congrArg (fun x => (termIso k H (-1)).inv.hom x)
      (termIso_d_seam k H
        (phiNonnegBasis (H := H) ((↑n : ℤ)).toNat (-1 + 1).toNat
          (fun i : Fin ((↑n : ℤ).toNat + (-1 + 1).toNat + 1) =>
            c (Fin.cast (show termEntries ((n : ℤ) + (-1 + 1)) = termEntries ((n : ℤ) + -1 + 1) by
                  congr 1; ring)
              (Fin.cast (show termEntries (↑((↑n : ℤ).toNat + (-1 + 1).toNat))
                    = termEntries ((n : ℤ) + (-1 + 1)) by
                  congr 1)
                i)))).2 (1 : k))
    rw [Rep.inv_hom_apply] at h2
    exact h2

/-- **Integer-frame LHS kernel** (`cup:tate`).  For a nonnegative domain degree
`i` and back arity `Q ≥ 1`, pre-composing `phiPlusMinus i.toNat Q` with the
positive-half differential `X.d (i+1) i` (bridged by the `eqToHom : X_i → X_{↑i.toNat}`
degree cast that identifies `X_i` with `phiPlusMinus`'s domain) evaluates, on a
domain basis single `single c r` transported through `termIso`, as the
Alexander–Whitney positive face sum of `d_comp_phiPlusMinus_termIso_inv_single`.

The `finCongr` recasts the domain tuple `c : Fin (termEntries (i+1)) → H` into the
clean ℕ-frame `Fin (i.toNat + 1 + 1) → H` expected by the helper.  The proof
`obtain ⟨A, rfl⟩`s `i = ↑A` (whence `i.toNat = A` and `termEntries (↑A+1) = A+1+1`
definitionally, so the bridging `eqToHom` and `finCongr` collapse) and closes by
the clean helper.

blueprint.tex `cup:tate` (proof, mixed degree formula, LHS face sum). -/
theorem d_eqToHom_phiPlusMinus_int_single (i : ℤ) (hi : 0 ≤ i) (Q : ℕ) (hQ : 1 ≤ Q)
    (c : Fin (termEntries (i + 1)) → H) (r : k) :
    (phiPlusMinus k H i.toNat Q hQ).hom
        ((eqToHom (congrArg (completeStandardComplex k H).X
            (show i = (i.toNat : ℤ) by omega))).hom
          (((X).d (i + 1) i).hom
            ((termIso k H (i + 1)).inv.hom (MonoidAlgebra.single c r))))
      = ∑ j : Fin (i.toNat + 1 + 1), ∑ τ : Fin Q → H,
          ((termIso k H ((i.toNat : ℤ) + Q)).inv.hom
              (MonoidAlgebra.single
                (plusMinusFront i.toNat Q
                  ((fun l => c (finCongr (show termEntries (i + 1) = i.toNat + 1 + 1 by
                      rw [termEntries_of_nonneg (i + 1) (by omega)]; omega).symm l))
                    ∘ j.succAbove) τ)
                (r * (-1 : k) ^ (j : ℕ))))
            ⊗ₜ[k] ((termIso k H (-(Q : ℤ))).inv.hom
              (MonoidAlgebra.single (plusMinusBack Q hQ τ) (1 : k))) := by
  obtain ⟨A, rfl⟩ : ∃ A : ℕ, i = (A : ℤ) := ⟨i.toNat, by omega⟩
  simp only [Int.toNat_natCast]
  exact d_comp_phiPlusMinus_termIso_inv_single k A Q hQ c r

/-- **LHS `reindexDiag`/degree bridge at the `q = -1` boundary** (`cup:tate`).

For `p = ↑P + 1`, `q = -1`, the left-hand side of the mixed-range chain identity
`X.d (p+q+1) (p+q) ≫ reindexDiag(…) (phiPlusMinus (p+q).toNat (-q).toNat)`,
evaluated on a domain basis single tuple `single c r` (transported through
`termIso`), equals the Alexander–Whitney positive face sum of
`d_comp_phiPlusMinus_termIso_inv_single` (integer-frame degrees `(↑P+1+-1).toNat`,
`(- -1).toNat`, `= P`, `1`), wrapped by the trailing `reindexDiag` codomain tensor
transports `tensorHom (eqToHom …) (eqToHom …)` (the output degree bookkeeping
`↑((↑P+1+-1).toNat) + ↑((- -1).toNat) = ↑P+1`, `-↑((- -1).toNat) = -1`).

Route: unfold `reindexDiag`, collapse the leading domain `eqToHom` and apply the
integer-frame kernel `d_eqToHom_phiPlusMinus_int_single` (`i := ↑P+1+-1 ≥ 0`).
The remaining trailing tensor transports coincide on both sides by `rfl`.  The
residual ℕ-degree normalisation (`(↑P+1+-1).toNat = P`, `(- -1).toNat = 1`) and
the trailing-transport collapse are absorbed by the final matching task
`cup-12-1-2-3-2-4-4`.

blueprint.tex `cup:tate` (proof, mixed degree formula, LHS face sum). -/
theorem diagonalφ_plusMinus_boundary_lhs_single (P : ℕ)
    (c : Fin (termEntries ((P : ℤ) + 1 + -1 + 1)) → H) (r : k) :
    ((X).d ((P : ℤ) + 1 + -1 + 1) ((P : ℤ) + 1 + -1) ≫
        reindexDiag k H (by omega) (by omega) (by omega)
          (phiPlusMinus k H ((P : ℤ) + 1 + -1).toNat (- (-1 : ℤ)).toNat (by omega))).hom
      ((termIso k H ((P : ℤ) + 1 + -1 + 1)).inv.hom (MonoidAlgebra.single c r))
      = (MonoidalCategory.tensorHom
            (eqToHom (by congr 1; omega : (X).X (((P : ℤ) + 1 + -1).toNat + (- (-1 : ℤ)).toNat)
                = (X).X ((P : ℤ) + 1)))
            (eqToHom (by congr 1 : (X).X (-((- (-1 : ℤ)).toNat : ℤ)) = (X).X (-1 : ℤ)))).hom
          (∑ j : Fin (((P : ℤ) + 1 + -1).toNat + 1 + 1), ∑ τ : Fin (- (-1 : ℤ)).toNat → H,
            ((termIso k H ((((P : ℤ) + 1 + -1).toNat : ℤ) + (- (-1 : ℤ)).toNat)).inv.hom
                (MonoidAlgebra.single
                  (plusMinusFront ((P : ℤ) + 1 + -1).toNat (- (-1 : ℤ)).toNat
                    ((fun l => c (finCongr
                        (show termEntries ((P : ℤ) + 1 + -1 + 1)
                            = ((P : ℤ) + 1 + -1).toNat + 1 + 1 by
                          rw [termEntries_of_nonneg ((P : ℤ) + 1 + -1 + 1) (by omega)]
                          omega).symm l))
                      ∘ j.succAbove) τ)
                  (r * (-1 : k) ^ (j : ℕ))))
              ⊗ₜ[k] ((termIso k H (-((- (-1 : ℤ)).toNat : ℤ))).inv.hom
                (MonoidAlgebra.single (plusMinusBack (- (-1 : ℤ)).toNat (by omega) τ)
                  (1 : k)))) := by
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, reindexDiag]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_tensorHom]
  rw [d_eqToHom_phiPlusMinus_int_single k H ((P : ℤ) + 1 + -1) (by omega)
    (- (-1 : ℤ)).toNat (by omega) c r]

end groupCohomology
