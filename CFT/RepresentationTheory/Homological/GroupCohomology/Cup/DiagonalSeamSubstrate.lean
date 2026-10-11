/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplex

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalPlusMinus

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferential

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialNeg

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialPos

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialSeam


/-!
# Basis-single seam substrate for the diagonal chain-identity corner assemblies

blueprint.tex `\label{cup:tate}` (proof, chain-identity substrate).

This module collects the **basis-single + differential composite** substrate
lemmas that the `diagonalφ_chain_*` corner assemblies (`cup-12-1-2-6-3` and its
`posNeg`/`minusPlus` siblings, in `CFT/Cup/Diagonal.lean`) must consume.  These
lemmas were previously scattered *downstream* of `Diagonal.lean`
(`DiagonalComposite.lean`, `DiagonalMinusPlusBoundary.lean`) or *after* the chain
theorems in the same file, so they were unreachable at the assembly site.  They
are relocated here — a single upstream source of truth that `Diagonal.lean` (and
the old downstream homes) now import.

The module deliberately stays *upstream* of `Diagonal.lean`: it references only
the diagonal families (`phiNonneg`, `phiMinusPlus`, `phiNegPos`) and the
differential/seam basis formulas, never `reindexDiag` or `diagonalφ` (which live
in `Diagonal.lean`), so there is no import cycle.

## Main declarations

* `ofMulActionTensorIso_inv_single`, `phiNonneg_hom_termIso_inv_single`,
  `phiMinusPlus_hom_termIso_inv_single`, `phiNegPos_hom_mixedDomainIso_inv_single`
  — the **core transports** of each diagonal family on a domain basis single.
* `phiNonneg00_comp_seamTensorOne_termIso_inv_single_corner`,
  `phiNegPos_comp_dcomp_seam_single`,
  `phiMinusPlus_comp_oneTensorD_termIso_inv_single` — the composite substrate
  lemmas consumed by the `negPos`/`minusPlus` chain corners.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

-- Route P (p15-finite-refactor-2): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/DiagonalDifferentialSeam.lean` does.

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [Finite H]

noncomputable local instance fintypeOfFiniteSeamSubstrate : Fintype H := Fintype.ofFinite H

open TateCohomology

/-- The complete standard resolution `X_•(H)` used throughout. Local abbreviation
for readability. -/
local notation3 "X" => completeStandardComplex k H

section Assembly

variable [DecidableEq H]
omit [Finite H] [DecidableEq H] in
/-- **Tensor identification on permutation bases.** `ofMulActionTensorIso` sends
the pure tensor of two basis elements `single s r ⊗ single t u` to the single
basis element `single (s, t) (r * u)` of the product permutation module.  This is
the forward behaviour used to compute the tensor augmentation.

blueprint.tex `cup:tate` (proof, `X_p ⊗ X_q = Z[G^{...}]`). -/
lemma ofMulActionTensorIso_hom_single {S T : Type u} [MulAction H S] [MulAction H T]
    (s : S) (t : T) (r u : k) :
    (ofMulActionTensorIso k H S T).hom.hom
        (MonoidAlgebra.single s r ⊗ₜ[k] MonoidAlgebra.single t u)
      = MonoidAlgebra.single (s, t) (r * u) := by
  -- BUMP (B.3): `Representation.linearizeOfMulActionIso_symm_apply` / `_apply` were removed
  -- upstream; both type-change equivalences are `Representation.Equiv.mk (.refl ..) _`, so
  -- their forward and inverse applications are `rfl`.  Structural step first (mkIso/tensor
  -- rewrites), then evaluate `μ` and `linearizeMap` on the pair of singles, exactly as in
  -- `HomologyRestrictionShapiroDesc.barPi_f0_tensorStep` / `barPi_f0_muStep`.
  have hstep : (ofMulActionTensorIso k H S T).hom.hom
        (MonoidAlgebra.single s r ⊗ₜ[k] MonoidAlgebra.single t u)
      = (Rep.linearizationOfMulActionIso k H (S × T)).hom.hom
          ((Rep.ofHom (Representation.linearizeMap (actionOfMulActionProdIso S T).hom)).hom
            ((Representation.LinearizeMonoidal.μ (Action.ofMulAction H S) (Action.ofMulAction H T))
              (MonoidAlgebra.single s r ⊗ₜ[k] MonoidAlgebra.single t u))) := by
    simp only [ofMulActionTensorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
      Functor.mapIso_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Functor.Monoidal.μIso_hom, Rep.μ_hom, Rep.hom_tensorHom]
    rw [Representation.IntertwiningMap.tensor_apply, Rep.mkIso_inv_hom_apply,
      Rep.mkIso_inv_hom_apply]
    rfl
  rw [hstep]
  simp only [Rep.hom_ofHom, Rep.linearizationOfMulActionIso]
  -- `erw` kept (PORT_STANDARD rule 5): `rw` fails with "did not find an occurrence" because
  -- `μ_apply_single_single` is stated on the carrier `(Action.ofMulAction H S).V`, while the goal's
  -- singles live on `S` — Mathlib's type-changing `linearizeOfMulActionIso` carriers (upstream).
  erw [Representation.LinearizeMonoidal.μ_apply_single_single]
  rw [Representation.linearizeMap_single]
  rfl

omit [Finite H] [DecidableEq H] in
/-- The inverse of `ofMulActionTensorIso` on a product basis element:
`single (s, t) 1 ↦ single s 1 ⊗ single t 1`. -/
lemma ofMulActionTensorIso_inv_single {S T : Type u} [MulAction H S] [MulAction H T]
    (s : S) (t : T) :
    (ofMulActionTensorIso k H S T).inv.hom (MonoidAlgebra.single (s, t) (1 : k))
      = MonoidAlgebra.single s (1 : k) ⊗ₜ[k] MonoidAlgebra.single t (1 : k) := by
  have h := ofMulActionTensorIso_hom_single k H (S := S) (T := T) s t (1 : k) (1 : k)
  rw [one_mul] at h
  rw [← h, Rep.inv_hom_apply]
lemma phiNonneg_hom_termIso_inv_single (p q : ℕ) (σ : Fin (p + q + 1) → H) :
    (phiNonneg k H p q).hom ((termIso k H (↑(p + q))).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = ((termIso k H (↑p)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) p q σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (↑q)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) p q σ).2 (1 : k))) := by
  simp only [phiNonneg, Rep.hom_comp, Rep.hom_tensorHom,
    Representation.IntertwiningMap.comp_apply]
  rw [Rep.hom_inv_apply, freeHom_hom_single, one_smul, show phiNonnegBasis (H := H) p q σ
        = ((phiNonnegBasis (H := H) p q σ).1, (phiNonnegBasis (H := H) p q σ).2) from rfl,
    ofMulActionTensorIso_inv_single, Representation.IntertwiningMap.tensor_apply]

/-- Restatement of `phiNonneg_hom_termIso_inv_single` with the domain basis tuple
typed at the `termIso` carrier `Fin (termEntries ↑(p + q)) → H` (rather than the
literal `Fin (p + q + 1)`), so a plain `rw` matches a goal single produced by
`(termIso ↑(p + q)).inv`.  Defeq to the original by `termEntries_ofNat`. -/
lemma phiNonneg_hom_termIso_inv_single' (p q : ℕ)
    (σ : Fin (termEntries ((p + q : ℕ) : ℤ)) → H) :
    (phiNonneg k H p q).hom ((termIso k H (↑(p + q))).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = ((termIso k H (↑p)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) p q σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (↑q)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) p q σ).2 (1 : k))) :=
  phiNonneg_hom_termIso_inv_single k H p q σ

/-- **Basis-tuple formula for `φ_{-q,p+q}` (`phiMinusPlus`).**  Applying
`phiMinusPlus` to a permutation-basis single `single c 1` transported into `X_p`
through `(termIso p).inv` yields the `τ`-sum of pure tensors of the two
`phiMinusPlusFun` basis tuples, each transported back through the corresponding
`termIso` inverse.  This mirrors `phiNonneg_hom_termIso_inv_single` and is the
pure unfolding/reindex lemma reused by the seam boundary assembly
(`cup-12-1-2-6-2`).

Proof: unfold `phiMinusPlus`, cancel `(termIso p).hom` against its inverse with
`Rep.hom_inv_apply`, evaluate `freeHom` on the single, distribute the codomain
inverse over the `τ`-sum with `map_sum`, then push through
`ofMulActionTensorIso_inv_single` and the `tensorIso` inverse.

blueprint.tex `cup:tate` (proof, `φ_{-q,p+q}` basis-tuple action, ~line 2049). -/
lemma phiMinusPlus_hom_termIso_inv_single (p q : ℕ) (hq : 1 ≤ q)
    (c : Fin (termEntries (p : ℤ)) → H) :
    (phiMinusPlus k H p q hq).hom
        ((termIso k H (p : ℤ)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = ∑ τ : Fin q → H,
          ((termIso k H (-(q : ℤ))).inv.hom
              (MonoidAlgebra.single (fun i => τ (finCongr (termEntries_neg_arity q hq) i))
                (1 : k)))
            ⊗ₜ[k] ((termIso k H ((p : ℤ) + q)).inv.hom
              (MonoidAlgebra.single (fun i => Fin.append (fun j => τ (Fin.rev j)) c
                  (finCongr (termEntries_add_right_arity p q) i)) (1 : k))) := by
  simp only [phiMinusPlus, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [Rep.hom_inv_apply, freeHom_hom_single, one_smul, phiMinusPlusFun, map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Iso.trans_inv, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    ofMulActionTensorIso_inv_single, tensorIso_inv, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]
/-- **`phiNegPos` on a basis single, transported through the isos.**  The direct
analogue of `phiNonneg_hom_termIso_inv_single` for the mixed family `φ_{-p-q,p}`.
Unfolding `phiNegPos` as `mixedDomainIso.hom ≫ freeHom (phiNegPos_f …) ≫
ofMulActionTensorIso.inv ≫ tensorHom (mixedNegIso.inv) (mixedPosIso.inv)` and
using `freeHom_hom_single` turns the domain single `σ` (fed through
`mixedDomainIso.inv`, chosen so the leading `mixedDomainIso.hom` cancels via
`Rep.hom_inv_apply`) into the `τ`-sum `phiNegPos_f k p q σ`; `map_sum` then
distributes the two remaining hom applications over each `MonoidAlgebra.single`
summand, on which `ofMulActionTensorIso_inv_single` and the tensor action split
the pair into the two factors.

blueprint.tex `cup:tate` (proof, `φ_{-p-q,p}` formula, line ~2043). -/
lemma phiNegPos_hom_mixedDomainIso_inv_single (p q : ℕ) [NeZero q] (σ : Fin q → H) :
    (phiNegPos k H p q).hom ((mixedDomainIso k H q).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = ∑ t : Fin p → H,
          ((mixedNegIso k H p q).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append σ t (finCongr (Nat.add_comm p q) i)) (1 : k)))
            ⊗ₜ[k] ((mixedPosIso k H p).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast q σ)) (1 : k))) := by
  simp only [phiNegPos, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [Rep.hom_inv_apply, freeHom_hom_single, one_smul, phiNegPos_f, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [ofMulActionTensorIso_inv_single, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]
/-- **RHS composite `φ_{0,0} ≫ (X.d 0 (-1) ⊗ 𝟙)` — norm seam on the LEFT factor.**

This is the first RHS term of the `p = -1, q = 0` corner of
`diagonalφ_chain_negPos` (`cup-12-1-2-6-3`).  Unlike
`phiNonneg_comp_dTensorOne_termIso_inv_single` /
`phiNonneg_comp_oneTensorD_termIso_inv_single` (which post-compose `phiNonneg`
with a positive *face-map* differential), here the differential is the norm
**seam** `X.d 0 (-1) : X_0 ⟶ X_{-1}` acting on the *left* tensor factor.

Post-composing the diagonal formula `phiNonneg 0 0` with the seam on the first
factor evaluates, on a basis single `single σ 1` (transported through
`termIso 0`), as the `H`-norm sum: the front truncation is collapsed and spread
over the whole `H`-orbit `h : H` through `(termIso (-1)).inv`, tensored with the
(unchanged) back truncation through `(termIso 0).inv`.  There is no `(-1)^i`
sign, matching the augmentation-then-norm form of the seam.

Combines `phiNonneg_hom_termIso_inv_single` (splitting `φ_{0,0}` into its two
`phiNonnegBasis 0 0 σ` factors) with the norm-seam differential formula
`termIso_d_seam` (`cup-12-1-2-7-3`) pushed through the left factor.  Mirroring
`phiNonneg_comp_dTensorOne_termIso_inv_single`, the `H`-norm sum is kept *inside*
the left `(termIso (-1)).inv` transport; the corner assembly can distribute it
over the tensor with `map_sum`/`TensorProduct.sum_tmul` when matching the LHS.

This is the `q = 0` corner specialization used by the negPos corner assembly
(`cup-12-1-2-6-3`); it is stated separately from the general-`q` boundary lemma
`DiagonalMinusPlusBoundary.phiNonneg_comp_seamTensorOne_termIso_inv_single`
(σ : Fin (0+q+1) → H) to avoid a name collision, and could be derived from it
once the general version is proved.

blueprint.tex `cup:tate` (proof, negPos corner, RHS term 1 seam on left). -/
theorem phiNonneg00_comp_seamTensorOne_termIso_inv_single_corner (σ : Fin 1 → H) :
    (MonoidalCategory.tensorHom ((X).d 0 (-1)) (𝟙 ((X).X (0 : ℤ)))).hom
        ((phiNonneg k H 0 0).hom
          ((termIso k H (0 : ℤ)).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (-1 : ℤ)).inv.hom
            (∑ h : H, MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k)))
          ⊗ₜ[k] ((termIso k H (0 : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 σ).2 (1 : k))) := by
  -- The core transport `phiNonneg_hom_termIso_inv_single` produces the nat-cast
  -- degree literals `↑(0+0)` / `↑0`; we ascribe it the defeq integer-literal type
  -- `(0 : ℤ)` so it matches the goal and `termIso_d_seam` syntactically (the
  -- degree cannot be rewritten because `phiNonneg`'s type depends on it).
  have key : (phiNonneg k H 0 0).hom
        ((termIso k H (0 : ℤ)).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = ((termIso k H (0 : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (0 : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 σ).2 (1 : k))) :=
    phiNonneg_hom_termIso_inv_single k H 0 0 σ
  rw [key, Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  have hd := termIso_d_seam k H (phiNonnegBasis (H := H) 0 0 σ).1 (1 : k)
  have h2 := congrArg (fun x => (termIso k H (-1 : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2
/-- **LHS composite `X.d 0 (-1) ≫ φ_{-p-1,p}` — seam regime `q = 1`.**

The `phiNegPos` analogue of `phiPosNeg_comp_dcomp_seam_single`: pre-composing
`phiNegPos p 1` with the norm-seam differential `X.d 0 (-1)` on its domain
`X_{-1}` (feeding in from `X_0`) evaluates, on a domain basis single
`single σ 1` (`σ : Fin 1 → H`, transported through `termIso`), as the norm sum
`termIso_seam_hom_single` run through the core transport
`phiNegPos_hom_mixedDomainIso_inv_single` (`cup-12-1-2-6-3-1`).  The seam
collapses `σ` and spreads over the whole `H`-orbit `d : Fin 1 → H`, so there is
no `(-1)^i` sign.

Specialising `p := 0` yields the `phiNegPos 0 1` corner of
`diagonalφ_chain_negPos` (the `p = -1, q = 0` case, `cup-12-1-2-6-3`); since the
codomain first factor index is then `t : Fin 0 → H` the inner `t`-sum collapses
to a single term, leaving a clean `∑ d : Fin 1 → H` of pure tensors.  The
`reindexDiag` wrapper produced by `diagonalφ_negPos` at `(-1, 0)` has all three
reindexing equalities `rfl`, so it acts as the identity (`reindexDiag_rfl`) and
this lemma plugs straight into the corner assembly.

blueprint.tex `cup:tate` (proof, negPos corner, LHS norm seam). -/
theorem phiNegPos_comp_dcomp_seam_single (p : ℕ) (σ : Fin 1 → H) :
    (phiNegPos k H p 1).hom
        (((X).d 0 (-1)).hom
          ((termIso k H 0).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ d : Fin 1 → H, ∑ t : Fin p → H,
          (((mixedNegIso k H p 1).inv.hom
              (MonoidAlgebra.single
                (fun i => Fin.append d t (finCongr (Nat.add_comm p 1) i)) (1 : k)))
            ⊗ₜ[k] ((mixedPosIso k H p).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 d)) (1 : k)))) := by
  have hd := termIso_seam_hom_single k H σ
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (-1 : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  have hbridge : ((X).d 0 (-1)).hom
        ((termIso k H 0).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = (mixedDomainIso k H 1).inv.hom
          (∑ d : Fin 1 → H, MonoidAlgebra.single d (1 : k)) := by
    rw [h2, seamNorm]; rfl
  rw [hbridge, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [phiNegPos_hom_mixedDomainIso_inv_single k H p 1 d]
/-- **term2 composite `φ_{-1,q+1} ≫ (𝟙 ⊗ X.d (q+1) q)` on a domain basis single**
(the `(p,q+1) = (-1,q+1)` neighbour, `p = -1`).

Post-composing the mixed diagonal family `phiMinusPlus q 1` (`= φ_{-1,q+1}` after
reindexing) with the positive-degree differential on its *right* tensor factor
`X_{q+1} → X_q` evaluates, on a domain basis single `single σ 1`
(`σ : Fin (q+1) → H`, transported through `termIso`), as the `τ`-sum
(`phiMinusPlus_hom_termIso_inv_single`) whose right factor is the Alexander–Whitney
positive face-drop sum `termIso_conj_d_single` (`termIso_d_ofNat`) applied to the
back block `(τ_q,…,τ₁,σ₀,…,σ_{q-1})`, tensored with the unchanged `τ`-block front
factor.

blueprint.tex `cup:tate` (proof, `p = -1` boundary, positive right-factor term). -/
theorem phiMinusPlus_comp_oneTensorD_termIso_inv_single (q : ℕ)
    (σ : Fin (q + 1) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (-(1 : ℤ)))) ((X).d ((q : ℤ) + 1) (q : ℤ))).hom
        ((phiMinusPlus k H q 1 (le_refl 1)).hom
          ((termIso k H (q : ℤ)).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ τ : Fin 1 → H,
          ((termIso k H (-(1 : ℤ))).inv.hom
              (MonoidAlgebra.single
                (fun j => τ (finCongr (termEntries_neg_arity 1 (le_refl 1)) j)) (1 : k)))
            ⊗ₜ[k] ((termIso k H (q : ℤ)).inv.hom
              (∑ i : Fin (q + 1 + 1), (Int.negOnePow (i : ℤ) : k) •
                MonoidAlgebra.single
                  (faceDrop (H := H) i
                    (fun j => Fin.append (fun j' => τ (Fin.rev j')) σ
                      (finCongr (termEntries_add_right_arity q 1) j))) (1 : k))) := by
  -- Expand the core transport `phiMinusPlus q 1` on the single into its `τ`-sum,
  -- distribute the tensor differential over the sum, and on each summand apply
  -- `tensor_apply`: the left (identity) factor is unchanged and the right factor
  -- is the positive face-drop differential `termIso_conj_d_single` on the back
  -- block `(τ_q,…,τ₁,σ₀,…)`.  Mirrors `phiNonneg_comp_oneTensorD_termIso_inv_single`.
  rw [phiMinusPlus_hom_termIso_inv_single, map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  have hd := termIso_conj_d_single k H q
    (fun j => Fin.append (fun j' => τ (Fin.rev j')) σ
      (finCongr (termEntries_add_right_arity q 1) j))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (q : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

end Assembly

end groupCohomology
