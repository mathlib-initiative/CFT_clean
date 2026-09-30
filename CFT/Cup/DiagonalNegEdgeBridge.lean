/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Diagonal
import CFT.Cup.DiagonalComposite


/-!
# `reindexDiag`/`eqToHom` transport bridges for the negative edge chain (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, negative degree formula, the norm seam
`∂₀ = ε ≫ μ`).

Shared substrate for the edge branch `p = -1, q ≤ -2` of
`CFT.Cup.diagonalφ_chain_neg` (`CFT/Cup/Diagonal.lean`).

* **LHS bridge** (`cup-12-1-2-2-5-3-1`).  The `(p,q)` occurrence is
  `φneg 0 (-q-1).toNat`, whose domain `X_{q}` (`= X_{-1+q+1}`) sits in strictly
  negative degree, so its differential `X.d q (q-1)` is a step of the negative
  half and the LHS is the dual co-face insertion `τ`-sum produced by
  `CFT.Cup.φneg_comp_dcomp_negSucc_single` (`CFT/Cup/DiagonalComposite.lean`).
* `rhsTerm1_seam_reindexDiag_single` (`cup-12-1-2-2-5-3-2`): the first RHS term,
  where the `(p+1,q) = (0,q)` neighbour has crossed from the `φneg` branch into
  the `phiPosNeg` branch and the left differential `X.d 0 (-1)` is the **norm
  seam** acting on the left tensor factor.  After `diagonalφ_posNeg` rewrites the
  `(0,q)` neighbour to `reindexDiag (phiPosNeg 0 (-q).toNat)`, this bridge strips
  the `reindexDiag`/`eqToHom` transports on a permutation-module basis single,
  landing on `phiPosNeg_comp_seamTensorOne_mixedIso_inv_single` (`cup-12-1-2-2-5-2`).

* `rhsTerm2_reindexDiag_negEdge_single` (`cup-12-1-2-2-5-3-3`): the second RHS
  term, where the neighbour `(p, q+1) = (-1, q+1)` stays in the fully-negative
  `φneg` branch.  After `diagonalφ_neg` rewrites it to `reindexDiag (φneg 0 n)`,
  this bridge strips the transports and lands on
  `φneg_comp_oneTensorD_termIso_inv_single` (`cup-12-1-2-2-5-1`).

## Reuse

`cup:tate` is a `build` node.  These bridges are thin transports over
`CFT.Cup.reindexDiag` (`CFT/Cup/Diagonal.lean`), the tensor identification
`CFT.Cup.ofMulActionTensorIso`, the domain reconciliations
`CFT.Cup.eqToHom_termIso_inv_single` / `CFT.Cup.termIso_eqToIso`
(`CFT/Cup/DiagonalComposite.lean`), and the completed composites
`CFT.Cup.φneg_comp_dcomp_negSucc_single`,
`CFT.Cup.phiPosNeg_comp_seamTensorOne_mixedIso_inv_single` and
`CFT.Cup.φneg_comp_oneTensorD_termIso_inv_single`
(`CFT/Cup/DiagonalComposite.lean`).

## Main declarations

* `CFT.Cup.lhs_reindexDiag_negEdge_single` — the LHS bridge for `p = -1, q ≤ -2`
  (`cup-12-1-2-2-5-3-1`).
* `CFT.Cup.rhsTerm1_seam_reindexDiag_single` — the RHS first-term seam bridge
  (`cup-12-1-2-2-5-3-2`).
* `CFT.Cup.rhsTerm2_reindexDiag_negEdge_single` — the RHS second-term bridge
  (`cup-12-1-2-2-5-3-3`).
-/

open CategoryTheory MonoidalCategory

namespace CFT.Cup

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteNegEdgeBridge : Fintype H := Fintype.ofFinite H

open CFT.Foundations

local notation3 "X" => completeStandardComplex k H

variable {k H}

set_option maxRecDepth 8000 in
/-- **LHS `reindexDiag` transport bridge for the `p = -1, q ≤ -2` edge**
(`cup:tate`, fully-negative branch).

For `q ≤ -2` the left-hand side of the negative chain identity at `p = -1` —
the assembled diagonal `diagonalφ_{-1,q} = reindexDiag(φneg 0 (-q-1).toNat)`
precomposed with the standard differential `X.d (-1+q+1) (-1+q)` — evaluated on a
basis single tuple `single c r` (transported through `termIso (-1+q+1)`) and
pushed through the codomain permutation-module identification
`tensorIso (termIso (-1)) (termIso q) ≪≫ ofMulActionTensorIso` at the target
degrees `(-1, q)`, equals the explicit dual co-face insertion `τ`-sum of
`φneg_comp_dcomp_negSucc_single`: over insertion positions `pos : Fin (b+2)`
(`b := (-q-1).toNat`) and inserted coordinates `t ∈ H`, the front/back split
`negSplitFun 0 b (Fin.insertNth pos t (c ∘ finCongr))` recast to the tensor
permutation module, with alternating sign `(-1)^pos`.

The `reindexDiag`/`eqToHom` degree transports collapse because, at the target
degrees, `-1 = -(↑(0+1))` and `q = -(↑(b+1))`, so the codomain identification
already coincides with `φneg`'s; the residual domain/`X.d` degree casts
(`-1+q+1` vs `Int.negSucc b`) are bridged by `eqToHom` proof irrelevance.

blueprint.tex `cup:tate` (proof, negative degree formula, LHS co-face sum). -/
-- Proof length (PORT_STANDARD rule 7, ~105 lines, > 100): extraction attempted — the local
-- `dgen`/`tigen` helpers are now the shared DiagonalComposite lemmas (-7 lines); the scalar-1
-- bridge `key1` is stated at the frame of this theorem only.  The remaining length is the
-- degree-frame transport onto `φneg_comp_dcomp_negSucc_single` (reduce to `r = 1`, collapse
-- `reindexDiag`, peel the permutation `eqToHom`s).  Not circular (the target lemma is earlier).
-- The construction to fix is the degree-frame bookkeeping (`reindexDiag`'s `eqToHom` frames and the
-- `termEntries`/`.toNat` degree casts the bridges must reconcile), filed as task port-cup-l08-1-1.
theorem lhs_reindexDiag_negEdge_single (q : ℤ) (hq : q ≤ -2)
    (c : Fin (termEntries (-1 + q + 1)) → H) (r : k) :
    (tensorIso (termIso k H (-1)) (termIso k H q)
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries (-1 : ℤ)) → H) (Fin (termEntries q) → H)).hom.hom
      (((X).d (-1 + q + 1) (-1 + q)
          ≫ reindexDiag k H (by omega) (by omega) (by omega)
              (φneg k H 0 (-q - 1).toNat)).hom
        ((termIso k H (-1 + q + 1)).inv.hom (MonoidAlgebra.single c r)))
      = ∑ pos : Fin (0 + (-q - 1).toNat + 2), ∑ t : H,
          MonoidAlgebra.single
            ( (fun j : Fin (termEntries (-1 : ℤ)) =>
                (negSplitFun 0 (-q - 1).toNat
                  (Fin.insertNth pos t
                    (fun l => c (finCongr (by
                      obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = Int.negSucc m := ⟨(-q).toNat - 1, by omega⟩
                      rw [show (-1 + Int.negSucc m + 1 : ℤ) = Int.negSucc m by
                            rw [Int.negSucc_eq]; ring, termEntries_negSucc]; omega) l)))).1
                  (finCongr (show termEntries (-1 : ℤ) = 0 + 1 from rfl) j)),
              (fun j : Fin (termEntries q) =>
                (negSplitFun 0 (-q - 1).toNat
                  (Fin.insertNth pos t
                    (fun l => c (finCongr (by
                      obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = Int.negSucc m := ⟨(-q).toNat - 1, by omega⟩
                      rw [show (-1 + Int.negSucc m + 1 : ℤ) = Int.negSucc m by
                            rw [Int.negSucc_eq]; ring, termEntries_negSucc]; omega) l)))).2
                  (finCongr (show termEntries q = (-q - 1).toNat + 1 by
                    obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = Int.negSucc m := ⟨(-q).toNat - 1, by omega⟩
                    rw [termEntries_negSucc]; omega) j)) )
            (r * (-1 : k) ^ (pos : ℕ)) := by
  -- Substitute the strict-negative witness `q = -(↑(b+1))` so that the codomain
  -- degrees `-1 = -(↑(0+1))` and `q = -(↑(b+1))` coincide with `φneg`'s
  -- definitionally, leaving only the domain degree cast to bridge.
  -- Abbreviation for the domain arity.
  set B := (-q - 1).toNat with hB
  -- Reduce to the scalar-`1` bridge `key1` by linearity of the whole composite.
  rw [show MonoidAlgebra.single c r = r • MonoidAlgebra.single c (1 : k) by
        rw [MonoidAlgebra.smul_single', mul_one], map_smul, map_smul, map_smul]
  have key1 :
      (tensorIso (termIso k H (-1)) (termIso k H q)
          ≪≫ ofMulActionTensorIso (k := k) (H := H)
              (Fin (termEntries (-1 : ℤ)) → H) (Fin (termEntries q) → H)).hom.hom
        (((X).d (-1 + q + 1) (-1 + q)
            ≫ reindexDiag k H (by omega) (by omega) (by omega)
                (φneg k H 0 B)).hom
          ((termIso k H (-1 + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k))))
        = ∑ pos : Fin (0 + B + 2), ∑ t : H,
            MonoidAlgebra.single
              ( (fun j : Fin (termEntries (-1 : ℤ)) =>
                  (negSplitFun 0 B
                    (Fin.insertNth pos t
                      (fun l => c (finCongr (by
                        obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = Int.negSucc m := ⟨(-q).toNat - 1, by omega⟩
                        rw [show (-1 + Int.negSucc m + 1 : ℤ) = Int.negSucc m by
                              rw [Int.negSucc_eq]; ring, termEntries_negSucc]; omega) l)))).1
                    (finCongr (show termEntries (-1 : ℤ) = 0 + 1 from rfl) j)),
                (fun j : Fin (termEntries q) =>
                  (negSplitFun 0 B
                    (Fin.insertNth pos t
                      (fun l => c (finCongr (by
                        obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = Int.negSucc m := ⟨(-q).toNat - 1, by omega⟩
                        rw [show (-1 + Int.negSucc m + 1 : ℤ) = Int.negSucc m by
                              rw [Int.negSucc_eq]; ring, termEntries_negSucc]; omega) l)))).2
                    (finCongr (show termEntries q = B + 1 by
                      obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = Int.negSucc m := ⟨(-q).toNat - 1, by omega⟩
                      rw [termEntries_negSucc, hB]; omega) j)) )
              ((-1 : k) ^ (pos : ℕ)) := by
    rw [reindexDiag]
    rw [d_eq_eqToHom_comp_d_comp_eqToHom (X) (a := (-1 + q + 1)) (b := (-1 + q))
        (a' := (Int.negSucc (0 + B))) (b' := (Int.negSucc (0 + B + 1)))
        (by rw [Int.negSucc_eq, hB]; omega) (by rw [Int.negSucc_eq, hB]; push_cast; omega),
        termIso_eqToIso k (-1 + q + 1) (Int.negSucc (0 + B)) (by rw [Int.negSucc_eq, hB]; omega)]
    simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl]
    -- Fold all three `.hom` applications into one composite, then collapse the
    -- domain/`X.d` `eqToHom` transports (they cancel between the merged pieces).
    rw [← Rep.comp_apply, ← Rep.comp_apply]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    -- Re-expand into element form.
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    -- The leading `eqToHom` reindexes the domain single by `finCongr`.
    have eqfree : ∀ {a a' : ℕ} (h : a = a') (cc : Fin a → H),
        (eqToHom (show Rep.ofMulAction k H (Fin a → H)
              = Rep.ofMulAction k H (Fin a' → H) by rw [h])).hom (MonoidAlgebra.single cc (1 : k))
          = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) (1 : k) := by
      intro a a' h cc; subst h; simp
    have hce : termEntries (-1 + q + 1) = 0 + B + 1 := by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = Int.negSucc m := ⟨(-q).toNat - 1, by omega⟩
      rw [show (-1 + Int.negSucc m + 1 : ℤ) = Int.negSucc m by
            rw [Int.negSucc_eq]; ring, termEntries_negSucc, hB]; omega
    rw [eqfree hce c]
    -- Apply the negative composite expansion, then the codomain wrapper.
    rw [φneg_comp_dcomp_negSucc_single k 0 B (fun i => c (finCongr hce.symm i))]
    -- Codomain reconciliation: `termIso q .hom ∘ eqToHom ∘ termIso D .inv` on a single
    -- reindexes the tuple by `finCongr` (`D = -↑(B+1) = q`).
    have hcod : ∀ (D : ℤ) (hD : D = q) (s : Fin (termEntries D) → H),
        (termIso k H q).hom.hom
            ((eqToHom (congrArg (fun z => (completeStandardComplex k H).X z) hD)).hom
              ((termIso k H D).inv.hom (MonoidAlgebra.single s (1 : k))))
          = MonoidAlgebra.single (fun j => s (finCongr (by rw [hD]) j)) (1 : k) := by
      intro D hD s; subst hD; simp
    simp only [map_sum, map_smul, MonoidalCategory.tensorIso_hom, Rep.hom_tensorHom]
    refine Finset.sum_congr rfl (fun pos _ => ?_)
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hidu : ∀ (Y : Rep k H) (u : Y), (Rep.Hom.hom (𝟙 Y)) u = u := fun _ _ => rfl
    rw [Representation.IntertwiningMap.tensor_apply, hidu,
      Representation.IntertwiningMap.tensor_apply]
    erw [Rep.inv_hom_apply]
    -- BUMP (A.1): `hcod` unifies its tuple argument only at `default` (`Fin (B+1)` vs
    -- `Fin (termEntries (-↑(B+1)))`).
    rw [hcod (-↑(B + 1)) (by rw [hB]; omega)]
    rw [ofMulActionTensorIso_hom_single]
    rw [mul_one, MonoidAlgebra.smul_single', mul_one]
    refine congr_arg₂ MonoidAlgebra.single (Prod.ext ?_ ?_) rfl
    · funext j; rfl
    · funext j; rfl
  rw [key1, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun pos _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [MonoidAlgebra.smul_single']

attribute [local irreducible] CFT.Foundations.dualStandardComplex_xIso

/-- `termEntries (p+q+1) = (-q).toNat` at the negative edge `p = -1`, `q ≤ -2`. -/
lemma termEntries_negEdge (q : ℤ) (hq : q ≤ -2) :
    termEntries ((-1 : ℤ) + q + 1) = (-q).toNat := by
  rw [show ((-1 : ℤ) + q + 1) = q by ring,
    show q = Int.negSucc ((-q).toNat - 1) by rw [Int.negSucc_eq]; omega,
    termEntries_negSucc]
  omega

/-- **RHS term 1 (`∂ ⊗ 𝟙`) norm-seam `reindexDiag` transport bridge**
(`cup:tate`, negative edge `p = -1`, `q ≤ -2`).

On the permutation-module basis single `single c r` of the domain `X_{p+q+1}`
(`p = -1`, transported through `termIso`), the first RHS term of the negative edge
chain goal — the degree-transported neighbour `diagonalφ_{0,q}`
(`= reindexDiag (phiPosNeg 0 (-q).toNat)`) precomposed with the outer degree cast
`eqToHom (p+q+1 = (p+1)+q)` and postcomposed with the norm-seam differential
`X.d 0 (-1) ⊗ 𝟙 (X_q)` on the *left* tensor factor — pushed through the codomain
permutation-module identification `tensorIso (termIso (-1)) (termIso q) ≪≫
ofMulActionTensorIso` at the target degrees `(-1, q)`, equals `r` times the same
identification applied to the explicit norm-seam sum produced by
`phiPosNeg_comp_seamTensorOne_mixedIso_inv_single`, whose right factor is
transported from degree `-(0)-(-q).toNat` to degree `q` by the trailing
`reindexDiag` `eqToHom` (`dC`).

The transport is stripped by folding the outer `eqToHom` with the leading
`reindexDiag` domain `eqToHom` into the domain reconciliation
`eqToHom_termIso_inv_single` (`termIso (p+q+1)` inverse ↦ `mixedDomainIso` inverse
on the `finCongr`-reindexed tuple), leaving the seam composite
`phiPosNeg_comp_seamTensorOne_mixedIso_inv_single` to fire on the front, and the
trailing `reindexDiag` codomain `eqToHom` `dC` on the (unchanged) right factor.

blueprint.tex `cup:tate` (proof, the norm seam `∂₀ = ε ≫ μ`). -/
-- Proof length (PORT_STANDARD rule 7, ~61 lines): necessary — degree-frame transport of the seam
-- term.
-- The construction to fix is the degree-frame bookkeeping (`reindexDiag`'s `eqToHom` frames and the
-- `termEntries`/`.toNat` degree casts the bridges must reconcile), filed as task port-cup-l08-1-1.
-- Not circular.
theorem rhsTerm1_seam_reindexDiag_single (q : ℤ) (hq : q ≤ -2)
    [NeZero (-q).toNat]
    (c : Fin (termEntries ((-1 : ℤ) + q + 1)) → H) (r : k) :
    (tensorIso (termIso k H (-1 : ℤ)) (termIso k H q)
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries (-1 : ℤ)) → H) (Fin (termEntries q) → H)).hom.hom
      (((eqToHom (show (X).X ((-1 : ℤ) + q + 1) = (X).X (((-1 : ℤ) + 1) + q) by
              rw [show ((-1 : ℤ) + q + 1) = ((-1 : ℤ) + 1) + q by ring])
            ≫ reindexDiag k H (by omega) (by omega) (by omega)
                (phiPosNeg k H 0 (-q).toNat))
          ≫ MonoidalCategory.tensorHom ((X).d 0 (-1)) (𝟙 ((X).X q))).hom
        ((termIso k H ((-1 : ℤ) + q + 1)).inv.hom (MonoidAlgebra.single c r)))
      = r • (tensorIso (termIso k H (-1 : ℤ)) (termIso k H q)
            ≪≫ ofMulActionTensorIso (k := k) (H := H)
                (Fin (termEntries (-1 : ℤ)) → H) (Fin (termEntries q) → H)).hom.hom
          (∑ t : Fin 0 → H,
            ((termIso k H (-1 : ℤ)).inv.hom (seamNorm k H))
              ⊗ₜ[k] ((eqToHom (show (X).X (-(0 : ℤ) - ((-q).toNat : ℤ)) = (X).X q by
                        congr 1; omega)).hom
                ((mixedNegIso k H 0 (-q).toNat).inv.hom
                  (MonoidAlgebra.single (Fin.append (fun j : Fin 0 => t j.rev)
                    (fun i => c (finCongr (termEntries_negEdge q hq).symm i))) (1 : k))))) := by
  -- Pull the scalar `r` out of every (linear) leg.
  have hsingle : MonoidAlgebra.single c r = r • MonoidAlgebra.single c (1 : k) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [hsingle]
  simp only [map_smul]
  refine congrArg (fun z => r • z) ?_
  refine congrArg _ ?_
  -- Degree data.
  have hobj : (X).X ((-1 : ℤ) + q + 1) = (X).X (-((((-q).toNat : ℕ)) : ℤ)) := by
    congr 1; omega
  have dC : (X).X (-(0 : ℤ) - ((-q).toNat : ℤ)) = (X).X q := by congr 1; omega
  -- Morphism-level normal form: fold the outer `eqToHom` with the `reindexDiag`
  -- domain `eqToHom`, collapse the trivial codomain `eqToHom dB` (`0 = 0`), and
  -- keep the right-factor `eqToHom dC` (`-(0)-q' = q`).
  have hmor :
      (eqToHom (show (X).X ((-1 : ℤ) + q + 1) = (X).X (((-1 : ℤ) + 1) + q) by
            rw [show ((-1 : ℤ) + q + 1) = ((-1 : ℤ) + 1) + q by ring])
          ≫ reindexDiag k H (by omega) (by omega) (by omega)
              (phiPosNeg k H 0 (-q).toNat))
          ≫ MonoidalCategory.tensorHom ((X).d 0 (-1)) (𝟙 ((X).X q))
        = eqToHom hobj ≫ phiPosNeg k H 0 (-q).toNat
            ≫ MonoidalCategory.tensorHom ((X).d 0 (-1)) (eqToHom dC) := by
    rw [reindexDiag]
    simp only [Category.assoc, eqToHom_trans_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom,
      eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hmor]
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [eqToHom_termIso_inv_single k ((-1 : ℤ) + q + 1) ((-q).toNat) (by omega) hobj
    (termEntries_negEdge q hq) c]
  -- Factor the differential tensor to expose the norm-seam composite.
  have hfac : MonoidalCategory.tensorHom ((X).d 0 (-1)) (eqToHom dC)
      = MonoidalCategory.tensorHom ((X).d 0 (-1))
            (𝟙 ((X).X (-(0 : ℤ) - ((-q).toNat : ℤ))))
          ≫ MonoidalCategory.tensorHom (𝟙 ((X).X (-1 : ℤ))) (eqToHom dC) := by
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [hfac, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    phiPosNeg_comp_seamTensorOne_mixedIso_inv_single k (-q).toNat
      (fun i => c (finCongr (termEntries_negEdge q hq).symm i))]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  rw [show (𝟙 ((X).X (-1 : ℤ))).hom = Representation.IntertwiningMap.id _ from rfl,
    Representation.IntertwiningMap.id_apply]

/-- **RHS second-term `reindexDiag` transport bridge** (`cup:tate`, edge
`p = -1, q ≤ -2`, written `q = negSucc (n+1)`).

On the permutation-module basis single `single c 1` of the domain
`X_{-1+negSucc(n+1)+1}` (transported through `termIso`), the second RHS term of
the negative chain goal — the `(-1)^p`-scaled composite of the degree-transported
neighbour `φ_{-1,q+1}` (`= reindexDiag (φneg 0 n)`) with the right-factor
differential `𝟙 ⊗ X.d (q+1) q`, pushed through the codomain identification
`tensorIso (termIso (-1)) (termIso (negSucc (n+1))) ≪≫ ofMulActionTensorIso` —
equals the same identification applied to the completed composite normal form
`φneg_comp_oneTensorD_termIso_inv_single 0 n`: the (unchanged) front block
tensored with the back co-face insertion `τ`-sum, all carrying the outer sign
`Int.negOnePow (-1)`.

Route: collapse the outer `eqToHom` (`-1+q+1 = -1+(q+1)`), bridge the domain
`termIso`/degree cast via `termIso_eqToIso`, reconcile the `negSucc` degree cast
of the back differential (`negSucc (n+1)+1 = negSucc n`) via an `eqToHom` on
`X.d`, unfold `reindexDiag`, collapse the residual identity `eqToHom`s, and apply
`φneg_comp_oneTensorD_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, negative degree formula, back co-face sum). -/
-- Proof length (PORT_STANDARD rule 7, ~61 lines): necessary — degree-frame transport onto
-- `φneg_comp_oneTensorD_termIso_inv_single`; shared cast helpers extracted.
-- The construction to fix is the degree-frame bookkeeping (`reindexDiag`'s `eqToHom` frames and the
-- `termEntries`/`.toNat` degree casts the bridges must reconcile), filed as task port-cup-l08-1-1.
-- Not circular.
theorem rhsTerm2_reindexDiag_negEdge_single (n : ℕ)
    (c : Fin (termEntries (-1 + Int.negSucc (n + 1) + 1)) → H) :
    (tensorIso (termIso k H (-1)) (termIso k H (Int.negSucc (n + 1)))
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries (-1 : ℤ)) → H) (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom
      ((Int.negOnePow (-1 : ℤ) : ℤ) •
        ((eqToHom (show (X).X (-1 + Int.negSucc (n + 1) + 1)
                = (X).X (-1 + (Int.negSucc (n + 1) + 1)) by
              rw [show (-1 + Int.negSucc (n + 1) + 1 : ℤ) = -1 + (Int.negSucc (n + 1) + 1) by ring])
            ≫ (reindexDiag k H (by omega) (by omega) (by omega)
                (φneg k H 0 n) :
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
  rw [map_zsmul]
  refine congrArg (fun w => (Int.negOnePow (-1 : ℤ) : ℤ) •
    (tensorIso (termIso k H (-1)) (termIso k H (Int.negSucc (n + 1)))
        ≪≫ ofMulActionTensorIso (k := k) (H := H)
            (Fin (termEntries (-1 : ℤ)) → H)
            (Fin (termEntries (Int.negSucc (n + 1))) → H)).hom.hom w) ?_
  -- Reduce the `reindexDiag`/`eqToHom` transport to the bare composite
  -- `φneg_comp_oneTensorD_termIso_inv_single`.
  have eqfree : ∀ {a b : ℕ} (h : a = b) (cc : Fin a → H) (rr : k),
      (eqToHom (show Rep.ofMulAction k H (Fin a → H)
            = Rep.ofMulAction k H (Fin b → H) by rw [h])).hom (MonoidAlgebra.single cc rr)
        = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) rr := by
    intro a b h cc rr; subst h; simp
  -- Bridge the domain `termIso`/degree cast and the back differential degree cast.
  rw [termIso_eqToIso k (-1 + Int.negSucc (n + 1) + 1) (-(↑(0 + n + 2) : ℤ)) (by
    rw [show (-1 + Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc (n + 1) by ring]; omega)]
  rw [d_eq_eqToHom_comp_d_comp_eqToHom (X) (a := (Int.negSucc (n + 1) + 1))
      (b := (Int.negSucc (n + 1)))
      (a' := (Int.negSucc n)) (b' := (Int.negSucc (n + 1))) (by omega) (by omega)]
  simp only [reindexDiag, Category.assoc, Iso.trans_inv, eqToIso.inv,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    eqToHom_refl, Category.comp_id,
    MonoidalCategory.tensorHom_comp_tensorHom]
  -- BUMP (A.1): `simp` now already collapses the domain `eqToHom` (the two `termEntries`
  -- degrees are `rfl`-equal), so `eqfree` has nothing to rewrite; instead strip the
  -- residual identity morphisms it left behind (`(𝟙 Y).hom u = u` is `rfl`; the
  -- `𝟙 ≫ 𝟙 ≫ d` leg needs `erw` because the objects agree only at `default`).
  have hidu : ∀ (Y : Rep k H) (u : Y), (Rep.Hom.hom (𝟙 Y)) u = u := fun _ _ => rfl
  rw [hidu, hidu, hidu]
  have hd : (𝟙 ((X).X (-↑(n + 1))) ≫ 𝟙 ((X).X (Int.negSucc (n + 1) + 1))
        ≫ (X).d (Int.negSucc n) (Int.negSucc (n + 1)))
      = (X).d (Int.negSucc n) (Int.negSucc (n + 1)) := by
    rw [Category.id_comp]; erw [Category.id_comp]
  rw [hd]
  exact φneg_comp_oneTensorD_termIso_inv_single k 0 n _

end CFT.Cup
