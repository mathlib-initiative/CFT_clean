/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.DiagonalBasis

/-!
# Differential-action formulas on basis tuples (`cup:tate`, chain-identity substrate)

blueprint.tex `\label{cup:tate}` (proof, the differential in the degree formulas).

Every range-restricted chain-identity proof
`CFT.Cup.diagonalφ_chain_pos/neg/plusMinus/posNeg/minusPlus/negPos`
(`cup-12-1-2-1 … cup-12-1-2-6`) must rewrite the composite `X.d a b ≫ (—)` where
`(—)` is a `diagonalφ` branch map built via `termIso` / `freeHom` /
`ofMulActionTensorIso`.  This file supplies the reusable substrate: how the
complete-standard-complex differential `X := completeStandardComplex k H` acts,
transported through `termIso`, on the permutation-module basis single tuples, in
each of the three regimes of the two-sided complex.

## Main declarations

* `CFT.Cup.termIso_d_ofNat` — **positive half** (`p = n + 1 ≥ 1`): transported
  through `termIso`, `X.d (n+1) n` is the alternating face-map sum of
  `Rep.standardComplex` on basis single tuples
  `c ↦ ∑_{i} (-1)^i · (c ∘ i.succAbove)`.

* `CFT.Cup.termIso_d_negSucc` — **negative half** (degree `≤ -2`): transported
  through `termIso`, `X.d (-1-n) (-1-(n+1)) = X.d (negSucc n) (negSucc (n+1))`
  agrees with the transpose boundary `dualStandardComplex.d n (n+1)` on basis
  single tuples (statement; proof deferred to `cup-12-1-2-7-2`).

* `CFT.Cup.termIso_d_seam` — **the norm seam** `d 0 (-1) = completeSeam k H`
  (`= ε ≫ μ`): its transported basis-tuple action, the `H`-norm sum (statement;
  proof deferred to `cup-12-1-2-7-3`).

## Reuse

`cup:tate` is a `build` node.  These lemmas are thin transports over
`Rep.standardComplex.d_single` / `Rep.standardComplex.d_apply`
(`Mathlib/RepresentationTheory/Homological/Resolution.lean`),
`CFT.Foundations.dualStandardComplex_d`, and
`CFT.Foundations.completeStandardComplex.d_zero_negOne`.
-/

open CategoryTheory MonoidalCategory

namespace CFT.Cup

universe u

-- Route P (p15-finite-refactor-2): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/DiagonalBasis.lean` does.

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [hfinH : Finite H] [DecidableEq H]

include hfinH in
noncomputable local instance fintypeOfFiniteDiff : Fintype H := Fintype.ofFinite H

open CFT.Foundations

local notation3 "X" => completeStandardComplex k H

-- PORT: declared seam (PORT_STANDARD.md rule 2). The statement transports the differential
-- `X.d (n+1) n` of the *glued* complex through `termIso`, so the proof needs the type-level
-- identification `X.X ↑n = (Rep.standardComplex k H).X n` (`completeStandardComplex.X_ofNat`),
-- i.e. an unfolding of `CFT.Foundations.completeStandardComplex`.  That definition already has a
-- `difficult` verdict (dashboard/definitions/CFT.Foundations.completeStandardComplex.json): the
-- `@[implicit_reducible]` tag is verified to clear the seam but is blocked on cleaning
-- CFT/Foundations/TateCorRestrictedRelabel.lean first (task port-cup-l01-1-1).  Same seam and
-- same citation as the already-landed `CFT.Cup.DiagonalBasis.termIso_conj_d_single`.
--
-- The body of the source docstring is reproduced here, above the marker, because
-- `dashboard/tools/seamcheck.py` only recognises a declaration's marker in the three lines
-- directly above it: with the full docstring in between, the declared seam would be counted as
-- hidden.  Docstring text (unchanged):
--
--   Transported through the term identifications `termIso`, the complete-standard differential
--   `X.d (n+1) n : X_{n+1} ⟶ X_n` becomes the alternating face-map sum of the (nonnegative)
--   standard resolution on the permutation-module basis single tuples:
--   `c ↦ ∑_{i : Fin (n+2)} (-1)^i · (c ∘ i.succAbove)`.
--
--   Since in nonnegative degrees `termIso` is (definitionally) the identity — the `X_ofNat`
--   gluing identification composed with `Rep.standardComplex.xIso = Iso.refl` — this is exactly
--   `Rep.standardComplex.d_single` (`Rep.standardComplex.d_apply`) transported across the
--   `completeStandardComplex.d_ofNat` gluing.
set_option backward.isDefEq.respectTransparency false in
/-- **Positive half of the differential on basis tuples** (`p = n + 1 ≥ 1`): through `termIso`,
`X.d (n+1) n` is the alternating face-map sum.  blueprint.tex `cup:tate` (positive-degree). -/
theorem termIso_d_ofNat (n : ℕ) (c : Fin (n + 1 + 1) → H) (r : k) :
    (termIso k H (n : ℤ)).hom.hom
        (((completeStandardComplex k H).d ((n : ℤ) + 1) (n : ℤ)).hom
          ((termIso k H ((n : ℤ) + 1)).inv.hom (MonoidAlgebra.single c r)))
      = Finset.univ.sum fun i : Fin (n + 1 + 1) =>
          MonoidAlgebra.single (c ∘ i.succAbove) (r * (-1 : k) ^ (i : ℕ)) := by
  -- `termIso` in nonnegative degree = `eqToIso (X_ofNat) ≪≫ Rep.standardComplex.xIso`,
  -- and `xIso = Iso.refl`, so both transports are `eqToHom` of `rfl`-equalities; the
  -- differential across the gluing is `Rep.standardComplex.d` (`d_ofNat`), whose
  -- basis-tuple action is `Rep.standardComplex.d_single`.
  -- The face-map sum on standard-complex basis tuples.
  -- BUMP (B.1): the carrier of `X_n` is `k[Fin (n+1) → H]`, basis tuples are
  -- `MonoidAlgebra.single`; (A.1) `rw [d_apply]` no longer fires, chain it as a term.
  have hd : ((Rep.standardComplex k H).d (n + 1) n).hom (MonoidAlgebra.single c r)
      = Finset.univ.sum fun i : Fin (n + 1 + 1) =>
          MonoidAlgebra.single (c ∘ i.succAbove) (r * (-1 : k) ^ (i : ℕ)) := by
    refine (Rep.standardComplex.d_apply (k := k) (G := H) (n := n)
      (MonoidAlgebra.single c r)).trans ?_
    exact Rep.standardComplex.d_single (k := k) (G := H) (n := n + 1) c r
  -- In nonnegative degree the two `termIso` transports and the degree reindex
  -- `(n:ℤ)+1` vs `((n+1:ℕ):ℤ)` are all definitional (`xIso = Iso.refl`, `X_ofNat`/`d_ofNat`
  -- are `rfl`), so the transported differential is definitionally `standardComplex.d`.
  rw [← hd]
  rfl

/-- **Negative half of the differential on basis tuples** (degree `≤ -2`).

Transported through `termIso`, the complete-standard differential
`X.d (Int.negSucc n) (Int.negSucc (n+1)) : X_{-1-n} ⟶ X_{-2-n}` agrees with the
transpose (dual) boundary `dualStandardComplex.d n (n+1)` — the `k`-linear
transpose (`MonoidalClosed.pre`) of the positive face-map differential — on the
permutation-module basis single tuples.  Its explicit basis-tuple form is the
"coface / insertion" sum dual to the positive face sum.

blueprint.tex `cup:tate` (proof, negative-degree dual boundary). -/
theorem termIso_d_negSucc (n : ℕ) (c : Fin (n + 1) → H) (r : k) :
    (termIso k H (Int.negSucc (n + 1))).hom.hom
        (((completeStandardComplex k H).d (Int.negSucc n) (Int.negSucc (n + 1))).hom
          ((termIso k H (Int.negSucc n)).inv.hom (MonoidAlgebra.single c r)))
      = (dualStandardComplex_xIso k H (n + 1)).hom.hom
          (((dualStandardComplex k H).d n (n + 1)).hom
            ((dualStandardComplex_xIso k H n).inv.hom (MonoidAlgebra.single c r))) := by
  -- In strictly-negative degree `termIso` is `eqToIso (X_negSucc) ≪≫ dualStandardComplex_xIso`,
  -- and `d (negSucc n) (negSucc (n+1)) = dualStandardComplex.d n (n+1)` (both `rfl`).
  rfl

-- PORT (PORT_STANDARD.md rule 7, proof of 57 lines).  Is the length necessary?  Yes: the seam
-- differential is `ε ≫ μ` and the proof has to identify *four* independent things — the
-- coefficients of the norm sum `V` (`hVi`), the coseam functional `μ(r) = ε(·) • r` (`hcoseam`),
-- its dual-basis presentation (`hφ`) and `ε (single c r) = r` (`hac`) — before the transport
-- through `termIso` is a one-liner.  Is there a general lemma to extract, or a construction to
-- fix?  `hcoseam`/`hφ` are facts about `CFT.Foundations.completeCoseam` alone and belong next to
-- it in `CFT/Foundations/CompleteResolutionSeam.lean`; that module is already landed, so
-- extracting them there is a separate contribution (it would also serve
-- `CFT.Cup.DiagonalDifferentialSeam`, whose `termIso_seam_hom_single` is now derived from *this*
-- lemma rather than reproving the seam).  Is the strategy suboptimal or circular?  Neither: it is
-- the direct route (compute both halves of the seam on the basis, then transport), and nothing it
-- uses depends on this theorem.
-- PORT: declared seam (PORT_STANDARD.md rule 4, `upstream`; task port-slab-02-fix-3). The steps
-- that must unfold are Mathlib's: the curry of `completeCoseam` (`Rep.ihom`, `Rep.tensorHomEquiv`),
-- `ε` on a basis tuple (`Rep.standardComplex.ε`), the tensor `lid`/`liftAux` reduction, and the
-- `MonoidAlgebra.basis` coefficients. `Rep.ofMulActionDualIso` (ours) is *not* load-bearing: the
-- proof elaborates with it `local irreducible`, and the final transport goes through the rfl API
-- lemma `dualStandardComplex_xIso_hom`. Annotation in dashboard/annotations.json.
set_option backward.isDefEq.respectTransparency false in
/-- **The norm seam on basis tuples** (`d 0 (-1) = completeSeam k H = ε ≫ μ`).

Transported through `termIso`, the seam differential `X.d 0 (-1) : X_0 ⟶ X_{-1}`
is the `H`-norm map on the permutation modules `k[H^1] ⟶ k[H^1]`: on a basis
single tuple `c = (σ)` it is the augmentation-then-norm
`(σ) ↦ ∑_{h : H} r · (h)` (the image of `1` under `ε ≫ μ`, spread over the whole
`H`-orbit).

blueprint.tex `cup:tate` (proof, the norm seam `∂₀ = ε ≫ μ`). -/
theorem termIso_d_seam (c : Fin 1 → H) (r : k) :
    (termIso k H (-1 : ℤ)).hom.hom
        (((completeStandardComplex k H).d 0 (-1)).hom
          ((termIso k H (0 : ℤ)).inv.hom (MonoidAlgebra.single c r)))
      = Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h) r := by
  classical
  -- BUMP (B.1): `X₀` has carrier `k[Fin 1 → H]` (a `MonoidAlgebra` structure): basis tuples are
  -- `MonoidAlgebra.single`, the standard basis is `MonoidAlgebra.basis`, coefficients are
  -- `.coeff`, and `ε` factors through `MonoidAlgebra.coeffLinearEquiv` (B.2).
  set b : Module.Basis (Fin 1 → H) k (MonoidAlgebra k (Fin 1 → H)) :=
    MonoidAlgebra.basis (Fin 1 → H) k with hb_def
  set V : MonoidAlgebra k (Fin 1 → H) :=
    Finset.univ.sum fun h : H => MonoidAlgebra.single (fun _ : Fin 1 => h) r with hV
  -- Coefficient of the norm sum `V` at any basis tuple `i` is `r`.
  have hVi : ∀ i : (Fin 1 → H), V.coeff i = r := by
    intro i
    rw [hV, MonoidAlgebra.coeff_sum, Finset.sum_apply']
    rw [Finset.sum_eq_single (i 0)]
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left]
      funext j; exact congrArg i (Subsingleton.elim (0 : Fin 1) j)
    · intro h _ hne
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      intro hcontra
      exact hne (by simpa using congrFun hcontra 0)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  -- The coseam functional `μ(r)` acts as `x ↦ ε(x) • r` (as in `coaugmentation_mono`).
  have hcoseam : ∀ x : MonoidAlgebra k (Fin 1 → H),
      (show ((Rep.standardComplex k H).X 0).V →ₗ[k] (Rep.trivial k H k).V from
          (completeCoseam k H).hom r) x
        = (Finsupp.linearCombination k (fun _ : Fin 1 → H => (1 : k)))
            (MonoidAlgebra.coeffLinearEquiv k x) • r := by
    intro x
    change ((TensorProduct.curry (completeSeamTensor k H).hom.toLinearMap).flip r) x
      = (Finsupp.linearCombination k (fun _ : Fin 1 → H => (1 : k)))
          (MonoidAlgebra.coeffLinearEquiv k x) • r
    rw [LinearMap.flip_apply, TensorProduct.curry_apply]
    change (completeSeamTensor k H) (TensorProduct.tmul k x r)
      = (Finsupp.linearCombination k (fun _ : Fin 1 → H => (1 : k)))
          (MonoidAlgebra.coeffLinearEquiv k x) • r
    rw [completeSeamTensor, Rep.comp_apply]
    rfl
  -- `μ(r)` equals the dual-basis image of the norm sum `V`.
  have hφ : (completeCoseam k H).hom r
      = (Rep.ofMulActionDualIso (k := k) (H := H) (Fin 1 → H)).hom.hom V := by
    rw [Rep.ofMulActionDualIso_hom_hom_apply]
    refine b.ext fun i => ?_
    have hbi : b i = MonoidAlgebra.single i (1 : k) := by
      rw [hb_def, MonoidAlgebra.basis_apply]
    rw [Module.Basis.toDual_apply_left]
    change (show ((Rep.standardComplex k H).X 0).V →ₗ[k] (Rep.trivial k H k).V from
        (completeCoseam k H).hom r) (b i) = V.coeff i
    rw [hVi, hcoseam, hbi]
    simp
  -- The augmentation sends the single basis tuple `single c r` to its coefficient `r`.
  have hac : (completeAugmentation k H).hom (MonoidAlgebra.single c r) = r := by
    change (Finsupp.linearCombination k (fun _ => (1 : k)))
      (MonoidAlgebra.coeffLinearEquiv k (MonoidAlgebra.single c r)) = r
    simp
  -- Transport through the term identifications (all definitional) and finish.  The `change`
  -- stops at `dualStandardComplex_xIso` (tagged) and the self-duality is reached through its rfl
  -- API lemma `dualStandardComplex_xIso_hom`, so `Rep.ofMulActionDualIso` stays opaque here
  -- (task port-slab-02-fix-3; verdict dashboard/definitions/Rep.ofMulActionDualIso.json).
  change (dualStandardComplex_xIso k H 0).hom.hom
      ((completeCoseam k H).hom ((completeAugmentation k H).hom (MonoidAlgebra.single c r))) = V
  rw [dualStandardComplex_xIso_hom, hac, hφ]
  exact Rep.inv_hom_apply (e := Rep.ofMulActionDualIso (k := k) (H := H) (Fin 1 → H)) (x := V)

end CFT.Cup
