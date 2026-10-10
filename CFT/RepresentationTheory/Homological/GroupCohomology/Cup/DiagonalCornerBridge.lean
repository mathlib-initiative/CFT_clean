/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Diagonal

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalComposite

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChainPlusMinus



/-!
# `reindexDiag`/`eqToHom` transport bridges for the `p=0, q=-1` mixed corner (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, `p=0,q=-1` corner).

Shared substrate for case A (`p = 0, q = -1`) of `groupCohomology.diagonalφ_chain_posNeg`
(`CFT/Cup/Diagonal.lean`).  After the case-A reduction rewrites the three
neighbours to their `reindexDiag (…)` normal forms and distributes to
`.hom`-of-single form, each leg of the chain-identity goal is a
`reindexDiag`/`eqToHom` degree transport wrapped around an already-completed
basis normal form.  This file strips those transports for two legs of the
`p = 0, q = -1` corner chain identity.

## RHS leg 2 (norm-seam corner)

The **RHS leg 2** bridge (`(-1)^p (1 ⊗ seam) φ_{0,0}`, the norm-seam corner)
lands on the completed normal form
`groupCohomology.phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner`
(`CFT/Cup/DiagonalComposite.lean`), so the final τ-sum match
(`cup-12-1-2-4-1-2-4`) works on clean `Finsupp` sums.

## LHS corner (norm seam on the left)

The **LHS corner** bridge rewrites the `reindexDiag`-wrapped `phiPosNeg`
norm-seam LHS leg of the `p = 0, q = -1` corner into the bare
`phiPosNeg k H 0 1` / `termIso k H 0` form consumed by
`phiPosNeg_comp_dcomp_seam_single` (`CFT/Cup/DiagonalComposite.lean`).

## Reuse

`cup:tate` is a `build` node.  These bridges are thin transports over
`groupCohomology.reindexDiag` (`CFT/Cup/Diagonal.lean`), the element-level degree-transport
lemmas `groupCohomology.eqToHom_termIso_inv_single_smul` /
`groupCohomology.d_termIso_inv_single_of_eq_seam`
(`CFT/Cup/DiagonalComposite.lean`), the degree-cast helper
`groupCohomology.eqToHom_d_termIso_inv_single` (`CFT/Cup/Diagonal.lean`), and the
completed normal forms `groupCohomology.phiNonneg_hom_termIso_inv_single` /
`groupCohomology.phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner`.

## Main declarations

* `groupCohomology.rhsLeg2_corner_reindexDiag_termIso_inv_single` — the **RHS leg 2
  bridge** (`cup-12-1-2-4-1-2-3`): strips the `reindexDiag`/`eqToHom` transports
  from `(-1)^0 (𝟙 ⊗ X.d (-1+1) (-1)) ∘ reindexDiag(φ_{0,0})` on a basis single
  and lands on `phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner`.
* `groupCohomology.lhs_reindexDiag_posNeg_seam_single` — the **LHS corner bridge**
  (`cup-12-1-2-4-1-2-1`): rewrites the `reindexDiag`-wrapped `phiPosNeg` norm-seam
  LHS leg of the `p = 0, q = -1` corner into the bare `phiPosNeg k H 0 1` /
  `termIso k H 0` form consumed by `phiPosNeg_comp_dcomp_seam_single`.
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
noncomputable local instance fintypeOfFiniteCornerBridge : Fintype H := Fintype.ofFinite H

open TateCohomology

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
-- Element-level transport (task port-cup-l08-1-1-1): every `eqToHom` frame is absorbed by
-- `eqToHom_termIso_inv_single_smul`, `phiNonneg` by `phiNonneg_hom_termIso_inv_single` and the seam
-- by `d_termIso_inv_single_of_eq_seam`; the closing `rfl` identifies `phiNonnegBasis (Int.toNat 0)
-- (-1 + 1).toNat` with `phiNonnegBasis 0 0` (closed numerals).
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
  rw [show (Int.negOnePow (0 : ℤ) : ℤ) = 1 by simp, one_smul]
  simp only [reindexDiag, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [eqToHom_termIso_inv_single_smul (a := 0 + -1 + 1) (b := 0 + (-1 + 1)) (by ring),
    eqToHom_termIso_inv_single_smul (b := (((0 : ℤ).toNat + (-1 + 1 : ℤ).toNat : ℕ) : ℤ))
      (by rfl),
    phiNonneg_hom_termIso_inv_single, tensorHom_apply_tmul, tensorHom_apply_tmul, Rep.id_apply,
    eqToHom_termIso_inv_single_smul (b := 0) (by rfl),
    eqToHom_termIso_inv_single_smul (b := -1 + 1) (by rfl),
    d_termIso_inv_single_of_eq_seam (by ring)]
  rfl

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

consumed by `groupCohomology.phiPosNeg_comp_dcomp_seam_single` (with `p := 0`).  The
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

end groupCohomology
