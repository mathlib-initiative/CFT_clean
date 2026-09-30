/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Diagonal
import CFT.Cup.DiagonalComposite
import CFT.Cup.DiagonalChainPlusMinus


/-!
# `reindexDiag`/`eqToHom` transport bridges for the `p=0, q=-1` mixed corner (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, `p=0,q=-1` corner).

Shared substrate for case A (`p = 0, q = -1`) of `CFT.Cup.diagonalφ_chain_posNeg`
(`CFT/Cup/Diagonal.lean`).  After the case-A reduction rewrites the three
neighbours to their `reindexDiag (…)` normal forms and distributes to
`.hom`-of-single form, each leg of the chain-identity goal is a
`reindexDiag`/`eqToHom` degree transport wrapped around an already-completed
basis normal form.  This file strips those transports for two legs of the
`p = 0, q = -1` corner chain identity.

## RHS leg 2 (norm-seam corner)

The **RHS leg 2** bridge (`(-1)^p (1 ⊗ seam) φ_{0,0}`, the norm-seam corner)
lands on the completed normal form
`CFT.Cup.phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner`
(`CFT/Cup/DiagonalComposite.lean`), so the final τ-sum match
(`cup-12-1-2-4-1-2-4`) works on clean `Finsupp` sums.

## LHS corner (norm seam on the left)

The **LHS corner** bridge rewrites the `reindexDiag`-wrapped `phiPosNeg`
norm-seam LHS leg of the `p = 0, q = -1` corner into the bare
`phiPosNeg k H 0 1` / `termIso k H 0` form consumed by
`phiPosNeg_comp_dcomp_seam_single` (`CFT/Cup/DiagonalComposite.lean`).

## Reuse

`cup:tate` is a `build` node.  These bridges are thin transports over
`CFT.Cup.reindexDiag` (`CFT/Cup/Diagonal.lean`), `CFT.Cup.termIso_eqToIso`
(`CFT/Cup/DiagonalComposite.lean`), the degree-cast helper
`CFT.Cup.eqToHom_d_termIso_inv_single` (`CFT/Cup/Diagonal.lean`), and the
completed normal form
`CFT.Cup.phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner`, mirroring the
`dgen` + `termIso_eqToIso` + `teq`/`eqfree` technique of
`CFT/Cup/DiagonalMixedBridge.lean`.

## Main declarations

* `CFT.Cup.rhsLeg2_corner_reindexDiag_termIso_inv_single` — the **RHS leg 2
  bridge** (`cup-12-1-2-4-1-2-3`): strips the `reindexDiag`/`eqToHom` transports
  from `(-1)^0 (𝟙 ⊗ X.d (-1+1) (-1)) ∘ reindexDiag(φ_{0,0})` on a basis single
  and lands on `phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner`.
* `CFT.Cup.lhs_reindexDiag_posNeg_seam_single` — the **LHS corner bridge**
  (`cup-12-1-2-4-1-2-1`): rewrites the `reindexDiag`-wrapped `phiPosNeg` norm-seam
  LHS leg of the `p = 0, q = -1` corner into the bare `phiPosNeg k H 0 1` /
  `termIso k H 0` form consumed by `phiPosNeg_comp_dcomp_seam_single`.
-/

open CategoryTheory MonoidalCategory

namespace CFT.Cup

universe u

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H] [DecidableEq H]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteCornerBridge : Fintype H := Fintype.ofFinite H

open CFT.Foundations

local notation3 "X" => completeStandardComplex k H

/-- Degree-cast congruence for `phiNonneg`: at equal natural arguments the two
morphisms differ only by `eqToHom` reindexing of domain and codomain. -/
lemma phiNonneg_cast (n m n' m' : ℕ) (hn : n = n') (hm : m = m') :
    phiNonneg k H n m
      = eqToHom (by rw [hn, hm]) ≫ phiNonneg k H n' m'
          ≫ eqToHom (by rw [hn, hm]) := by
  subst hn; subst hm; simp

/-- **RHS leg 2 (`1 ⊗ seam`) `reindexDiag` transport bridge** for the
`p = 0, q = -1` corner (`cup:tate`).

On the permutation-module basis single `single c 1` of the domain `X_{0+-1+1}`
(transported through `termIso`), RHS leg 2 of the case-A corner chain goal — the
`(-1)^0`-scaled composite of the degree-transported neighbour `φ_{0,0}`
(`= reindexDiag (phiNonneg 0 0)`, via `diagonalφ_pos`) with the right-factor norm
seam `𝟙 ⊗ X.d (-1+1) (-1) = 𝟙 ⊗ X.d 0 (-1)` — equals the explicit single tensor
of `phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner`: the (unchanged)
front truncation tensored with the `H`-norm seam sum on the back.

The outer sign is trivial (`Int.negOnePow 0 = 1`), and the `reindexDiag`/`eqToHom`
degree transports collapse because every degree here is `0` or `-1`: `p = 0`,
`q + 1 = -1 + 1 = 0`, and `X.d (-1+1) (-1) = X.d 0 (-1)` is the norm SEAM.

blueprint.tex `cup:tate` (proof, mixed degree formula, `p=0,q=-1` corner, RHS leg
2 seam on right). -/
theorem rhsLeg2_corner_reindexDiag_termIso_inv_single
    (c : Fin (termEntries (0 + -1 + 1)) → H) :
    (Int.negOnePow (0 : ℤ) : ℤ) •
        ((eqToHom (show (X).X (0 + -1 + 1) = (X).X (0 + (-1 + 1)) by
                rw [show (0 + -1 + 1 : ℤ) = 0 + (-1 + 1) by ring])
              ≫ reindexDiag k H (by omega) (by omega) (by omega)
                  (phiNonneg k H (0 : ℤ).toNat (-1 + 1).toNat))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X).X (0 : ℤ))) ((X).d (-1 + 1) (-1))).hom
          ((termIso k H (0 + -1 + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = ((termIso k H (0 : ℤ)).inv.hom
            (MonoidAlgebra.single
              (phiNonnegBasis (H := H) 0 0 (fun i => c (finCongr (by rfl) i))).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (-1 : ℤ)).inv.hom
            (∑ h : H, MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k))) := by
  have hsign : (Int.negOnePow (0 : ℤ) : ℤ) = 1 := by simp
  rw [hsign, one_smul]
  -- Generic degree-cast transport helpers (templates from `DiagonalMixedBridge`).
  have dgen : ∀ (x y x' y' : ℤ) (hx : x = x') (hy : y = y'),
      (X).d x y = eqToHom (by rw [hx]) ≫ (X).d x' y' ≫ eqToHom (by rw [hy]) := by
    intro x y x' y' hx hy; subst hx; subst hy; simp
  have tigen : ∀ (D D' : ℤ) (h : D = D'),
      termIso k H D = eqToIso (by rw [h]) ≪≫ termIso k H D' ≪≫ eqToIso (by rw [h]) := by
    intro D D' h; subst h; simp
  have teq : ∀ {W X' Y Z : Rep k H} (h1 : W = Y) (h2 : X' = Z),
      (eqToHom h1 ⊗ₘ eqToHom h2) = eqToHom (by rw [h1, h2]) := by
    intro W X' Y Z h1 h2; subst h1; subst h2; simp
  have eqfree : ∀ {a b : ℕ} (h : a = b) (cc : Fin a → H) (rr : k),
      (eqToHom (show Rep.ofMulAction k H (Fin a → H)
            = Rep.ofMulAction k H (Fin b → H) by rw [h])).hom (MonoidAlgebra.single cc rr)
        = MonoidAlgebra.single (fun i => cc (finCongr h.symm i)) rr := by
    intro a b h cc rr; subst h; simp
  -- Normalise `phiNonneg (Int.toNat 0) (-1+1).toNat` to the clean `phiNonneg 0 0`.
  rw [phiNonneg_cast k H ((0 : ℤ).toNat) ((-1 + 1 : ℤ).toNat) 0 0 (by omega) (by omega)]
  -- Normalise the seam differential `X.d (-1+1) (-1)` to `X.d 0 (-1)`.
  rw [dgen (-1 + 1) (-1) 0 (-1) (by ring) rfl]
  -- Bridge the domain `termIso` degree cast `0+-1+1 = 0`.
  rw [tigen (0 + -1 + 1) 0 (by ring)]
  -- Merge every applied morphism into a single composite acting on the base
  -- permutation single, collapsing the `eqToHom` degree transports.
  simp only [reindexDiag, Iso.trans_inv, eqToIso.inv, ← Rep.comp_apply, Category.assoc]
  simp only [← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl]
  rw [← Rep.comp_apply]
  simp only [teq, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  -- BUMP (A.1): `simp` now already collapses the leading permutation `eqToHom`
  -- (`termEntries (0 + -1 + 1) ≡ termEntries 0` by `rfl`), so the old `eqfree heq`
  -- step has nothing to rewrite; only the residual `𝟙 ⊗ₘ 𝟙` frame remains.
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  erw [Rep.comp_apply]
  erw [Rep.comp_apply]
  -- The remaining composite `.hom` and residual codomain `eqToHom` casts are
  -- between definitionally-equal objects, so `exact` discharges them by proof
  -- irrelevance against the corner helper.
  exact phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner (k := k) (H := H)
    (fun i => c (finCongr rfl i))

variable {k H}

/-- **LHS `reindexDiag` transport bridge for the `posNeg` corner** (`cup:tate`,
corner `p = 0, q = -1`).

The LHS leg of `diagonalφ_chain_posNeg` case A, after the `cup-12-1-2-4-1`
reduction, is the norm-seam composite `diagonalφ_{0,-1} ∘ X.d 0 (-1)` in its
`reindexDiag`-transported form, evaluated on a domain basis single
`(termIso (0+-1+1)).inv (single c 1)`.  Since `0+-1 = -1`, `0+-1+1 = 0`,
`Int.toNat 0 = 0` and `(-(0+-1)).toNat = 1` all hold *definitionally*, the whole
`reindexDiag`/`eqToHom` transport collapses onto the bare form

  `(phiPosNeg k H 0 1) (X.d 0 (-1) ((termIso 0).inv (single c 1)))`

consumed by `CFT.Cup.phiPosNeg_comp_dcomp_seam_single` (with `p := 0`).  The
domain `eqToHom` is absorbed by `eqToHom_d_termIso_inv_single` (relabelling the
domain tuple by a `Fin.cast` that is itself definitionally the identity here) and
the codomain `eqToHom ⊗ₘ eqToHom` is collapsed by a `subst`-based `HEq` argument
(all four codomain degrees are definitionally equal).

blueprint.tex `cup:tate` (proof, mixed degree formula; the norm seam `∂₀ = ε ≫ μ`). -/
theorem lhs_reindexDiag_posNeg_seam_single [NeZero (-(0 + -1 : ℤ)).toNat]
    (c : Fin (termEntries (0 + -1 + 1)) → H)
    (hA : (0 + -1 : ℤ) = -((((-(0 + -1 : ℤ)).toNat) : ℤ)))
    (hB : ((Int.toNat 0 : ℤ)) = (0 : ℤ))
    (hC : (-(Int.toNat 0 : ℤ) - (((-(0 + -1 : ℤ)).toNat) : ℤ)) = (-1 : ℤ)) :
    (reindexDiag k H hA hB hC
        (phiPosNeg k H (Int.toNat 0) (-(0 + -1 : ℤ)).toNat)).hom
      (((X).d (0 + -1 + 1) (0 + -1)).hom
        ((termIso k H (0 + -1 + 1)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = (phiPosNeg k H 0 1).hom
          (((X).d 0 (-1)).hom ((termIso k H 0).inv.hom (MonoidAlgebra.single c (1 : k)))) := by
  -- Unfold `reindexDiag` into its `eqToHom` transports, keeping the tensor factors.
  simp only [reindexDiag, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  -- Absorb the domain `eqToHom` into the differential/`termIso` normal form
  -- (relabelling the domain tuple by a `Fin.cast`, definitionally the identity).
  rw [eqToHom_d_termIso_inv_single k H (0 + -1) (-(((-(0 + -1 : ℤ)).toNat) : ℤ)) hA c]
  -- Collapse the codomain `eqToHom ⊗ₘ eqToHom`: all four target degrees are
  -- definitionally equal, so the transport is the identity up to `HEq`.
  have tcollapse : ∀ (B0 C0 B1 C1 : ℤ) (hb : B0 = B1) (hc : C0 = C1)
      (z : ((X).X B0 ⊗ (X).X C0 : Rep k H)),
      HEq ((MonoidalCategory.tensorHom (eqToHom (congrArg (X).X hb))
          (eqToHom (congrArg (X).X hc))).hom z) z := by
    intro B0 C0 B1 C1 hb hc z
    subst hb; subst hc; simp
  apply eq_of_heq
  refine (tcollapse _ _ _ _ hB.symm hC _).trans ?_
  rfl

end CFT.Cup
