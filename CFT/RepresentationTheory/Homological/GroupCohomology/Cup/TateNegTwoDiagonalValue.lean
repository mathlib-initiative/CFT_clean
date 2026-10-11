/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChain

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalSeamSubstrate

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Cochain


/-!
# The canonical diagonal approximation `Dstd` and its `(-2,1)` corner value

blueprint.tex `\label{cup:tate}` (proof, existence half) / `cup:tate-explicit`
(Prop. 2.14, corner `(-2,1)`).

This helper packages the *canonical* diagonal approximation `Dstd` — the explicit
`DiagonalApprox` exhibited by `groupCohomology.exists_diagonalApprox`, whose diagonal
family is the explicit `groupCohomology.diagonalφ` — and computes its `(-2,1)` diagonal
component on the degree-`(-1)` complete-resolution basis generator.

The chain-level cup cochain `cochainCup D φ (-2) 1 …` is genuinely `D`-dependent
(two diagonal approximations agree only up to chain homotopy, so the cochains
differ by a coboundary via `cochainCup_leibniz`); only for the *canonical* `Dstd`
does its underlying degree-`(-1)` cochain reduce, through the `phiNegPos` branch
of `diagonalφ`, to the clean `tateNegTwoQ1CupElement` contraction sum.  See the
task notes of `cup-13-5-2-3-2-2-3-1-2-1-1-3-1-3-2-1`.

## Main declarations

* `groupCohomology.Dstd` — the canonical diagonal approximation on the complete standard
  resolution, `{ φ := diagonalφ, chain := diagonalφ_chain, aug := diagonalφ_aug }`.
* `groupCohomology.diagonalφ_negTwo_one` — the branch reduction
  `diagonalφ (-2) 1 = phiNegPos 1 1` (the `(-2,1)` corner sits in the
  `phiNegPos` branch and its `reindexDiag` transport is the identity).
* `groupCohomology.Dstd_phi_negTwo_one_hom_mixedDomainIso_inv_single` — the value of the
  canonical diagonal component `Dstd.φ (-2) 1` on the degree-`(-1)` generator
  `single σ 1`, the finite `t`-sum of pure tensors from
  `phiNegPos_hom_mixedDomainIso_inv_single` at `p = q = 1`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

variable (k : Type u) [CommRing k] (G : Type u) [Group G] [Finite G] [DecidableEq G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` on the section variable instead — the same `Fintype.ofFinite`
-- datum, `local` so it does not leak downstream (as `CFT/Cup/TateNegTwoFirstFactor.lean` does).
noncomputable local instance fintypeOfFiniteTateNegTwoDiagonalValue : Fintype G :=
  Fintype.ofFinite G

open TateCohomology

local notation3 "X" => completeStandardComplex k G

/-- **The canonical diagonal approximation** on the complete standard resolution
`X_• = completeStandardComplex k G`, assembled from the explicit diagonal family
`diagonalφ`, its chain identity `diagonalφ_chain`, and the augmentation
normalisation `diagonalφ_aug`.  This is exactly the witness inside
`groupCohomology.exists_diagonalApprox`, exposed as a named term so the corner cup
computations can pin the chain-level value to it.

blueprint.tex `cup:tate` (proof, existence: `eq:cup-diag-chain`, `cup-diag-aug`). -/
noncomputable def Dstd : DiagonalApprox k G where
  φ := diagonalφ k G
  chain := diagonalφ_chain k G
  aug := diagonalφ_aug k G

@[simp]
theorem Dstd_φ (p q : ℤ) : (Dstd k G).φ p q = diagonalφ k G p q := rfl

/-- **Branch reduction of `diagonalφ` at the corner `(-2, 1)`.**  The corner
`(p, q) = (-2, 1)` sits in the `p ≤ -1, q ≥ 0, p + q < 0` branch of `diagonalφ`,
selecting `phiNegPos k G 1 1` (`q.toNat = 1`, `(-(p+q)).toNat = 1`); its
`reindexDiag` transport is between definitionally equal degrees
(`(-2) + 1 = -(1) = -1`, `-2 = -(1) - (1)`, `1 = 1`), hence the identity.

blueprint.tex `cup:tate` (proof, mixed degree formula `φ_{-p-q,p}`). -/
theorem diagonalφ_negTwo_one :
    diagonalφ k G (-2) 1 = phiNegPos k G 1 1 := by
  have : NeZero (-((-2 : ℤ) + 1)).toNat := ⟨by decide⟩
  rw [diagonalφ_negPos k G (-2) 1 (by decide) (by decide) (by decide)]
  exact reindexDiag_rfl k G (phiNegPos k G 1 1)

/-- **Value of the canonical `(-2,1)` diagonal component on the degree-`(-1)`
generator.**  Feeding the degree-`(-1)` complete-resolution basis generator
`(mixedDomainIso k G 1).inv (single σ 1)` into `Dstd.φ (-2) 1 = phiNegPos 1 1`
expands, via `phiNegPos_hom_mixedDomainIso_inv_single` at `p = q = 1`, into the
finite `t : Fin 1 → G` sum of pure tensors: the `X_{-2}` factor is a
`mixedNegIso`-single on the `Fin.append σ t` tuple, the `X_1` factor a
`mixedPosIso`-single on the `Fin.snoc (t·.rev) (sigmaLast 1 σ)` tuple.

blueprint.tex `cup:tate-explicit` (Prop. 2.14, corner `(-2,1)`; `φ_{-2,1} = phiNegPos 1 1`). -/
theorem Dstd_phi_negTwo_one_hom_mixedDomainIso_inv_single (σ : Fin 1 → G) :
    ((Dstd k G).φ (-2) 1).hom ((mixedDomainIso k G 1).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = ∑ t : Fin 1 → G,
          ((mixedNegIso k G 1 1).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append σ t (finCongr (Nat.add_comm 1 1) i)) (1 : k)))
            ⊗ₜ[k] ((mixedPosIso k G 1).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 σ)) (1 : k))) := by
  rw [Dstd_φ, diagonalφ_negTwo_one]
  exact phiNegPos_hom_mixedDomainIso_inv_single k G 1 1 σ

end groupCohomology
