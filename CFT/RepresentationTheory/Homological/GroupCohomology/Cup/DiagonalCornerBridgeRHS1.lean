/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChainPlusMinus

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalMixedBridge


/-!
# `reindexDiag`/`eqToHom` transport bridge for RHS leg 1 of the `p=0,q=-1` corner
of the `phiPosNeg` chain (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, `p=0, q=-1`
corner).

This file provides the transport-stripping bridge for **RHS leg 1** — the
`(∂ ⊗ 1) φ_{1,-1}` leg, i.e. `phiPlusMinus k H 0 1` — of
`groupCohomology.diagonalφ_chain_posNeg` case A (corner `p = 0, q = -1`,
`CFT/Cup/Diagonal.lean`).  It mirrors the `dgen` + `termIso_eqToIso` +
`phiPlusMinus_cast` technique of `CFT/Cup/DiagonalMixedBridge.lean`
(`rhsFamily1_reindexDiag_termIso_inv_single`), specialised to the fully concrete
corner degrees.

## Main declarations

* `groupCohomology.phiPlusMinus_dTensorOne_reindexDiag_corner_termIso_inv_single` — the
  bridge rewriting the integer-degree/`reindexDiag`/`eqToHom` RHS leg-1 composite
  applied on a basis single into the bare `(∂ ⊗ 1) ∘ phiPlusMinus 0 1` form
  consumed by `phiPlusMinus_comp_dTensorOne_termIso_inv_single`
  (`CFT/Cup/DiagonalChainPlusMinus.lean`).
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
noncomputable local instance fintypeOfFiniteCornerBridgeRHS1 : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

/-- **RHS leg 1 (`∂ ⊗ 1`) `reindexDiag` transport bridge at the `p=0, q=-1`
corner** (`cup:tate`).

At the corner `p = 0, q = -1` the crossing neighbour `(p+1, q) = (1, -1)` is the
`phiPlusMinus` branch, and `diagonalφ_plusMinus` rewrites it to the
`reindexDiag (phiPlusMinus (0+1+-1).toNat (- -1).toNat)` normal form.  The RHS
leg-1 term of `diagonalφ_chain_posNeg` case A is then the integer-degree
`reindexDiag`/`eqToHom` composite

  `(eqToHom … ≫ reindexDiag … (phiPlusMinus (0+1+-1).toNat (- -1).toNat …))
      ≫ (X.d (0+1) 0 ⊗ₘ 𝟙 (X.X (-1)))`,

evaluated on the domain basis single `single c r` (transported through
`termIso (0+-1+1)`).  This bridge strips the `reindexDiag`/`eqToHom` degree
transports and the implicit codomain tensor identification, landing on the bare
clean-ℕ-degree form consumed by
`phiPlusMinus_comp_dTensorOne_termIso_inv_single` (`P := 0`, `S := 0`) applied to
the `finCongr`-recast tuple.

blueprint.tex `cup:tate` (proof, mixed degree formula, `p=0,q=-1` corner, RHS
leg 1). -/
lemma phiPlusMinus_dTensorOne_reindexDiag_corner_termIso_inv_single
    (c : Fin (termEntries ((0 : ℤ) + -1 + 1)) → H) (r : k) :
    (MonoidalCategory.tensorHom ((X).d ((0 : ℤ) + 1) 0) (𝟙 ((X).X (-1)))).hom
      ((reindexDiag k H (by omega) (by omega) (by omega)
            (phiPlusMinus k H ((0 : ℤ) + 1 + -1).toNat (-(-1 : ℤ)).toNat (by omega))).hom
        ((eqToHom (show (X).X ((0 : ℤ) + -1 + 1) = (X).X (((0 : ℤ) + 1) + -1) by
              rw [show ((0 : ℤ) + -1 + 1) = ((0 : ℤ) + 1) + -1 by ring])).hom
          ((termIso k H ((0 : ℤ) + -1 + 1)).inv.hom (MonoidAlgebra.single c r))))
      = r • ((MonoidalCategory.tensorHom
              ((X).d (((0 : ℕ) : ℤ) + ((0 + 1 : ℕ) : ℤ)) (((0 + 0 : ℕ) : ℤ)))
              (𝟙 ((X).X (-(((0 + 1 : ℕ) : ℤ)))))).hom
            ((phiPlusMinus k H 0 (0 + 1) (Nat.le_add_left 1 0)).hom
              ((termIso k H (((0 : ℕ) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (c ∘ finCongr (show termEntries (((0 : ℕ) : ℤ)) = termEntries ((0 : ℤ) + -1 + 1)
                    by norm_num)) (1 : k))))) := by
  -- Factor the scalar `r` out to the very front.
  rw [show (MonoidAlgebra.single c r) = r • MonoidAlgebra.single c (1 : k) from by
        rw [MonoidAlgebra.smul_single', mul_one]]
  simp only [map_smul]
  refine congrArg (r • ·) ?_
  -- Unfold `reindexDiag`, exposing the leading domain `eqToHom`s (before
  -- `phiPlusMinus`) and the trailing `eqToHom ⊗ eqToHom` codomain transports.
  simp only [reindexDiag, Rep.hom_comp, Rep.hom_tensorHom,
    Representation.IntertwiningMap.comp_apply]
  -- Collapse the two leading domain `eqToHom`s into the `termIso` domain single.
  rw [eqToHom_termIso_inv_single' k H ((0 : ℤ) + -1 + 1) (((0 : ℤ) + 1) + -1) (by ring) c]
  rw [eqToHom_termIso_inv_single' k H (((0 : ℤ) + 1) + -1) ((((0 : ℤ) + 1 + -1).toNat : ℤ))
      (by norm_num)]
  rw [phiPlusMinus_cast k H ((0 : ℤ) + 1 + -1).toNat (-(-1 : ℤ)).toNat 0 1
        (by norm_num) (by norm_num) (by norm_num)]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [eqToHom_termIso_inv_single' k H (((0 + 1 + -1 : ℤ).toNat : ℤ)) (((0 : ℕ) : ℤ))
      (by norm_num)]
  conv_lhs => rw [← Rep.hom_tensorHom, ← Rep.hom_tensorHom, ← Rep.comp_apply, ← Rep.comp_apply]
  have teq : ∀ {W X' Y Z : Rep k H} (h1 : W = Y) (h2 : X' = Z),
      (eqToHom h1 ⊗ₘ eqToHom h2) = eqToHom (by rw [h1, h2]) := by
    intro W X' Y Z h1 h2; subst h1; subst h2; simp
  have dgen : ∀ (x y x' y' : ℤ) (hx : x = x') (hy : y = y'),
      (X).d x y = eqToHom (by rw [hx]) ≫ (X).d x' y' ≫ eqToHom (by rw [hy]) := by
    intro x y x' y' hx hy; subst hx; subst hy; simp
  simp only [← Rep.hom_tensorHom]
  rw [dgen (((0 : ℕ) : ℤ) + (((0 + 1 : ℕ)) : ℤ)) (((0 + 0 : ℕ)) : ℤ) ((0 : ℤ) + 1) 0
      (by norm_num) (by norm_num)]
  simp only [Category.id_comp, Category.comp_id, eqToHom_refl]
  -- BUMP (A.1): `simp` now collapses the codomain `eqToHom`s to `𝟙 ⊗ₘ 𝟙`, and
  -- `Category.id_comp` does not fire inside `simp only`; strip the residual identity by a
  -- separate `rw` (see the bump-note of `bump-catalogue-consolidate-6-1-2-9`,
  -- `DiagonalCornerBridge`).
  simp only [MonoidalCategory.id_tensorHom_id]
  rw [Category.id_comp]
  rfl

end groupCohomology
