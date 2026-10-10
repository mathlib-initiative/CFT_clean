/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Diagonal

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferential

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialNeg

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialPos

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalDifferentialSeam


/-!
# Generator-level composite-expansion lemmas for the `posNeg` chain identity

blueprint.tex `\label{cup:tate}` (proof, mixed degree formula, term-by-term).

Shared substrate for the four `diagonalφ_chain_posNeg` leaf cases
(`cup-12-1-2-4-1 … cup-12-1-2-4-4`) in `CFT/Cup/Diagonal.lean`.  Each of those
cases must match, term by term, the three composites of the chain identity
`eq:cup-diag-chain` restricted to the `phiPosNeg` branch.  The pieces to
evaluate a single composite on a basis single tuple already exist
(`freeHom_hom_single`, `ofMulActionTensorIso_inv_single`, the mixed term
identifications `mixedDomainIso`/`mixedPosIso`/`mixedNegIso`, and the
differential formulas `termIso_d_ofNat` / `termIso_d_negSucc` / `termIso_d_seam`
from `cup-12-1-2-7`), but there is no lemma packaging the *full* composites on a
generator.  Deriving them inline in each of the four cases would triplicate a
very large computation, so we factor them out here.

## Main declarations

* `groupCohomology.phiPosNeg_hom_mixedDomainIso_inv_single` — the **core transport**:
  evaluates `phiPosNeg k H p q` on a domain basis single tuple `σ` (transported
  through `mixedDomainIso`) as the explicit `τ`-sum of tensors of transported
  factor singles.  Every composite lemma below is post- or pre-composition of a
  differential onto this.

* `groupCohomology.phiPosNeg_comp_dTensorOne_mixedIso_inv_single` — the composite
  `φ_{p+1,q} ≫ (X.d (p+1) p ⊗ 𝟙)` on a basis single: apply the core transport,
  then the **positive face sum** `termIso_d_ofNat` on the left tensor factor
  `X_{p+1}`.

* `groupCohomology.phiPosNeg_comp_dcomp_negSucc_single` /
  `groupCohomology.phiPosNeg_comp_dcomp_seam_single` — the LHS composite
  `X.d (-(q-1)) (-q) ≫ φ_{p,-p-q}` on a basis single (differential first, on the
  negative-degree domain): the interior regime `q ≥ 2` runs the co-face insertion
  sum `termIso_conj_d_negSucc_single`, and the seam regime `q = 1` runs the norm
  sum `termIso_seam_hom_single`, each fed through the core transport.

The remaining composite of the chain identity is scaffolded as a follow-up task,
building directly on the core transport above:

* the neighbour `φ_{p,-p-q-1} ≫ (𝟙 ⊗ X.d)` (negative differential on the right
  tensor factor) — task `cup-12-1-2-8-2`.

## Reuse

`cup:tate` is a `build` node.  These lemmas are thin transports over the already
established evaluated pieces: `phiPosNeg`/`phiPosNeg_f`
(`groupCohomology.DiagonalBasis`), the tensor identification `ofMulActionTensorIso`, and
the three differential-action formulas of `groupCohomology.DiagonalDifferential`.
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
noncomputable local instance fintypeOfFiniteComposite : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

variable {H}

-- Keep the heavy self-duality iso opaque during the `mixedNegIso`↔`termIso`
-- reconciliation (`mixedNegIso_conj_d_single`): without this, `whnf`/`rfl`
-- unfolds it and blows the heartbeat budget (cf. `DiagonalDifferentialNeg`).
attribute [local irreducible] TateCohomology.dualStandardComplex_xIso

/-- **Core transport of `phiPosNeg` on a domain basis single tuple.**

Evaluating the mixed diagonal family `φ_{p,-p-q}` (`p ≥ 0`, `q ≥ 1`) on the basis
single `single σ 1` of the domain permutation module `k[H^q]` — transported into
`X_{-q}` via `mixedDomainIso` — yields the explicit `τ`-sum

`Σ_{t : H^p} (front(σ,t)) ⊗ (back(t,σ))`,

with `front(σ,t) = (σ₁, τ₁,…,τ_p)` (a `Fin (p+1)`-tuple, transported into `X_p`
via `mixedPosIso`) and `back(t,σ) = (τ_p,…,τ₁, σ₁,…,σ_q)` (a `Fin (p+q)`-tuple,
transported into `X_{-p-q}` via `mixedNegIso`).

This is the manifest unfolding of `phiPosNeg = mixedDomainIso.hom ≫ freeHom
(phiPosNeg_f) ≫ ofMulActionTensorIso.inv ≫ (mixedPosIso.inv ⊗ mixedNegIso.inv)`
on a single, distributing `ofMulActionTensorIso.inv` and the factorwise
identifications over the `τ`-sum defining `phiPosNeg_f`.

blueprint.tex `cup:tate` (proof, `φ_{p,-p-q}` formula, line ~2041). -/
theorem phiPosNeg_hom_mixedDomainIso_inv_single (p q : ℕ) [NeZero q] (σ : Fin q → H) :
    (phiPosNeg k H p q).hom ((mixedDomainIso k H q).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = ∑ t : Fin p → H,
          ((mixedPosIso k H p).inv.hom (MonoidAlgebra.single (Fin.cons (σ 0) t) (1 : k)))
            ⊗ₜ[k] ((mixedNegIso k H p q).inv.hom
              (MonoidAlgebra.single (Fin.append (fun j => t j.rev) σ) (1 : k))) := by
  simp only [phiPosNeg, Rep.hom_comp, Rep.hom_tensorHom,
    Representation.IntertwiningMap.comp_apply]
  rw [Rep.hom_inv_apply, freeHom_hom_single, one_smul, phiPosNeg_f, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [ofMulActionTensorIso_inv_single, Representation.IntertwiningMap.tensor_apply]

/-- **Basis-single unfolding of the negative diagonal family `φneg`.**

Evaluating `φneg a b` (the negative-diagonal formula `φ_{-p,-q}` for
`p = a+1 ≥ 1`, `q = b+1 ≥ 1`) on the basis single `single σ 1` of the domain
permutation module — transported into `X_{-(a+b+2)}` via `termIso` (so the
leading `termIso.hom` of `φneg` cancels) — yields the single tensor of the
front/back split `negSplitFun a b σ = (front σ, back σ)`, each transported back
into `X_{-p}` and `X_{-q}` through `termIso`.

This is the manifest unfolding of `φneg = termIso.hom ≫ freeHom (negSplitFun) ≫
ofMulActionTensorIso.inv ≫ (termIso ⊗ termIso).inv` on a single, and is the
negative-degree analogue of `phiPosNeg_hom_mixedDomainIso_inv_single`.

blueprint.tex `cup:tate` (proof, negative degree formula, `p,q ≥ 1` line). -/
theorem φneg_hom_termIso_hom_single (a b : ℕ) (σ : Fin (a + b + 2) → H) :
    (φneg k H a b).hom
        ((termIso k H (-(↑(a + b + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = ((termIso k H (-(↑(a + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single (negSplitFun a b σ).1 (1 : k)))
        ⊗ₜ[k] ((termIso k H (-(↑(b + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single (negSplitFun a b σ).2 (1 : k))) := by
  simp only [φneg, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [Rep.hom_inv_apply, freeHom_hom_single, one_smul]
  -- Name the front/back split as a literal pair, so the tensor identification
  -- `ofMulActionTensorIso_inv_single` (stated on `single (s, t) 1`) matches syntactically,
  -- and read the factor-wise `tensorIso` inverse through `tensorIso_inv`/`hom_tensorHom`.
  generalize negSplitFun a b σ = p
  obtain ⟨x, y⟩ := p
  rw [ofMulActionTensorIso_inv_single, MonoidalCategory.tensorIso_inv, Rep.hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply]

/-- **General-scalar form of `φneg_hom_termIso_hom_single`.**  The same
basis-tuple expansion of `φneg a b`, but with an arbitrary scalar `r` on the
domain single.  Since `MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ 1` and every
map in sight (`termIso.inv.hom`, `φneg.hom`) is `k`-linear, this follows from
`φneg_hom_termIso_hom_single` by `map_smul`.  Provided as a convenience for the
negative-range chain identity cases (`cup-12-1-2-2-4 … cup-12-1-2-2-7`), which
feed general-scalar singles through `φneg`.

blueprint.tex `cup:tate` (proof, negative degree formula, `p,q ≥ 1` line). -/
theorem φneg_hom_termIso_hom_single' (a b : ℕ) (σ : Fin (a + b + 2) → H) (r : k) :
    (φneg k H a b).hom
        ((termIso k H (-(↑(a + b + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ r))
      = r • (((termIso k H (-(↑(a + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single (negSplitFun a b σ).1 (1 : k)))
        ⊗ₜ[k] ((termIso k H (-(↑(b + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single (negSplitFun a b σ).2 (1 : k)))) := by
  -- BUMP (A.1/B.1): pull the scalar out as a term (`rw` cannot re-unify the
  -- `termEntries` carrier of the domain single).
  have hsingle : MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : k) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  have t1 : (termIso k H (-(↑(a + b + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ r)
      = r • (termIso k H (-(↑(a + b + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ (1 : k)) :=
    (congrArg (termIso k H (-(↑(a + b + 2) : ℤ))).inv.hom hsingle).trans (map_smul _ r _)
  rw [t1, map_smul, φneg_hom_termIso_hom_single]


/-- `φneg_hom_termIso_hom_single'` with the domain tuple typed by `termEntries`, the form produced
by `eqToHom_termIso_inv_single_smul` at the target degree `-↑(a+b+2)`: consumers rewrite with it
after an element-level degree transport instead of retyping the tuple. -/
theorem φneg_hom_termIso_inv_single_of_termEntries (a b : ℕ)
    (σ : Fin (termEntries (-(↑(a + b + 2) : ℤ))) → H) (r : k) :
    (φneg k H a b).hom
        ((termIso k H (-(↑(a + b + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ r))
      = r • (((termIso k H (-(↑(a + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single (negSplitFun a b σ).1 (1 : k)))
        ⊗ₜ[k] ((termIso k H (-(↑(b + 1) : ℤ))).inv.hom
            (MonoidAlgebra.single (negSplitFun a b σ).2 (1 : k)))) :=
  φneg_hom_termIso_hom_single' k a b σ r
/-- **Composite `φ_{p+1,-p-1-q} ≫ (X.d (p+1) p ⊗ 𝟙)` on a domain basis single.**

Post-composing the mixed diagonal family `phiPosNeg (p+1) q` with the
differential on the *left* (positive-degree) tensor factor `X_{p+1}` evaluates,
on a domain basis single `single σ 1` (transported through `mixedDomainIso`), as
the explicit `τ`-sum whose left factor is the Alexander–Whitney positive face
sum of `termIso_d_ofNat` applied to the front block `front(σ,t) = (σ₁,τ₁,…,τ_{p+1})`,
tensored with the (unchanged) back block transported through `mixedNegIso`.

Combines the core transport `phiPosNeg_hom_mixedDomainIso_inv_single` with the
positive-half differential formula `termIso_d_ofNat` (from `cup-12-1-2-7`).

blueprint.tex `cup:tate` (proof, mixed degree formula, positive-face term). -/
theorem phiPosNeg_comp_dTensorOne_mixedIso_inv_single (p q : ℕ) [NeZero q]
    (σ : Fin q → H) :
    (MonoidalCategory.tensorHom ((X).d ((p + 1 : ℕ) : ℤ) (p : ℤ))
        (𝟙 ((X).X (-((p + 1 : ℕ) : ℤ) - (q : ℤ))))).hom
      ((phiPosNeg k H (p + 1) q).hom
        ((mixedDomainIso k H q).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin (p + 1) → H,
          ((termIso k H (p : ℤ)).inv.hom
              (Finset.univ.sum fun i : Fin (p + 1 + 1) =>
                MonoidAlgebra.single (Fin.cons (σ 0) t ∘ i.succAbove)
                  ((1 : k) * (-1 : k) ^ (i : ℕ))))
            ⊗ₜ[k] ((mixedNegIso k H (p + 1) q).inv.hom
              (MonoidAlgebra.single (Fin.append (fun j => t j.rev) σ) (1 : k))) := by
  rw [phiPosNeg_hom_mixedDomainIso_inv_single k (p + 1) q σ, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  have hd := termIso_d_ofNat k H p (Fin.cons (σ 0) t) (1 : k)
  have h2 := congrArg (fun x => (termIso k H (p : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- `termIso` at two equal degrees differ only by the `eqToIso` transports of
the (`X.X`) domain and (`ofMulAction`) codomain along the degree equality. -/
lemma termIso_eqToIso (D D' : ℤ) (h : D = D') :
    termIso k H D = eqToIso (by rw [h]) ≪≫ termIso k H D' ≪≫ eqToIso (by rw [h]) := by
  subst h; simp

/-- A differential of a homological complex, re-indexed across degree identities `a = a'`,
`b = b'`: `K.d a b` is `K.d a' b'` conjugated by the two `eqToHom` degree casts.  (Extracted
from the proofs of `mixedNegIso_conj_d_single` and `phiPosNeg_caseD_rhs2_bridge`.) -/
lemma d_eq_eqToHom_comp_d_comp_eqToHom {ι V : Type*} [Category V] [Limits.HasZeroMorphisms V]
    {c : ComplexShape ι} (K : HomologicalComplex V c) {a b a' b' : ι} (ha : a = a')
    (hb : b = b') :
    K.d a b = eqToHom (congrArg K.X ha) ≫ K.d a' b' ≫ eqToHom (congrArg K.X hb.symm) := by
  subst ha hb; simp

/-- The tensor product of two `eqToHom`s is an `eqToHom`.  (Extracted from the proofs of
`phiPosNeg_caseD_rhs1_bridge` and `phiPosNeg_caseD_rhs2_bridge`.) -/
lemma tensorHom_eqToHom_eqToHom {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' : C} (h1 : A = A') (h2 : B = B') :
    MonoidalCategory.tensorHom (eqToHom h1) (eqToHom h2) = eqToHom (by rw [h1, h2]) := by
  subst h1 h2; simp

section ElementTransport

/-! Element-level degree transport of `termIso` basis singles (moved from
`CFT/Cup/DiagonalMixedBridge.lean`, task port-cup-l08-1-1-1): consumers rewrite `eqToHom`
frames and differentials at their own `ℤ` degrees instead of collapsing `eqToHom` frames at the
morphism level. -/

variable {k}

/-- **Degree transport of a basis single.**  An `eqToHom : X_a ⟶ X_b` (any proof `e` of the
object equality, so it matches every `reindexDiag`/degree-cast frame) applied to a `termIso a`
basis single `single c r` is the `termIso b` basis single of the `finCongr`-recast tuple.  The
scalar-general, `ℤ`-degree form of `eqToHom_termIso_inv_single'` (`CFT/Cup/Diagonal.lean`). -/
lemma eqToHom_termIso_inv_single_smul {a b : ℤ} (h : a = b) (e : (X).X a = (X).X b)
    (c : Fin (termEntries a) → H) (r : k) :
    (eqToHom e).hom ((termIso k H a).inv.hom (MonoidAlgebra.single c r))
      = (termIso k H b).inv.hom
          (MonoidAlgebra.single (fun i => c (finCongr (congrArg termEntries h).symm i)) r) := by
  subst h; simp

omit [Finite H] [DecidableEq H] in
/-- A tensor product of `Rep` morphisms on a pure tensor (definitional). -/
lemma tensorHom_apply_tmul {W₁ W₂ Y₁ Y₂ : Rep k H} (f : W₁ ⟶ Y₁) (g : W₂ ⟶ Y₂) (a : W₁)
    (b : W₂) : (f ⊗ₘ g) (a ⊗ₜ[k] b) = f a ⊗ₜ[k] g b :=
  rfl

omit [Finite H] [DecidableEq H] in
/-- A left-factor morphism `f ⊗ 𝟙` after a pair of degree frames `eqToHom ⊗ eqToHom` whose left
frame is trivial: the right frame commutes past `f ⊗ 𝟙` (element-level form, so a consumer can
reach an `f ⊗ 𝟙` normal form without folding composites). -/
lemma tensorHom_id_apply_tensorHom_eqToHom {A B Z Z' : Rep k H} (f : A ⟶ B) (hA : A = A)
    (hZ : Z = Z') (y : (A ⊗ Z : Rep k H)) :
    (f ⊗ₘ 𝟙 Z').hom ((eqToHom hA ⊗ₘ eqToHom hZ).hom y)
      = (𝟙 B ⊗ₘ eqToHom hZ).hom ((f ⊗ₘ 𝟙 Z).hom y) := by
  subst hZ
  simp

/-- **The strictly-negative differential on a basis single, at arbitrary `ℤ` degrees.**  For
`a = negSucc (n-1)`, `b = negSucc n` (`1 ≤ n`), `X.d a b` sends the `termIso a` basis single
`single f r` to the `termIso b` image of the co-face insertion sum over `pos : Fin (n+1)`, `σ : H`,
the tuples recast by `finCongr`.  The degree-frame form of `termIso_d_negSucc_single`
(`CFT/Cup/DiagonalMixedRHS.lean`; proved here from `termIso_conj_d_negSucc_single`): consumers
rewrite with it at their own degrees instead of first normalising `X.d` by `eqToHom`
conjugation. -/
lemma d_termIso_inv_single_of_eq_negSucc {a b : ℤ} (n : ℕ) (hn : 1 ≤ n)
    (ha : a = Int.negSucc (n - 1)) (hb : b = Int.negSucc n)
    (f : Fin (termEntries a) → H) (r : k) :
    ((X).d a b).hom ((termIso k H a).inv.hom (MonoidAlgebra.single f r))
      = (termIso k H b).inv.hom (∑ pos : Fin (n + 1), ∑ σ : H,
          MonoidAlgebra.single
            (Fin.insertNth pos σ (f ∘ finCongr (by rw [ha, termEntries_negSucc]; omega)) ∘
              finCongr (by rw [hb, termEntries_negSucc]))
            (r * (-1 : k) ^ (pos : ℕ))) := by
  obtain ⟨R, rfl⟩ : ∃ R, n = R + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ha
  subst ha hb
  have h := termIso_conj_d_negSucc_single k H R f r
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
  rw [← Rep.inv_hom_apply (e := termIso k H _) (x := ((X).d _ _).hom _), h]
  rfl

/-- **The seam differential on a basis single, at an arbitrary source degree.**  For `a = 0`,
`X.d a (-1)` sends the `termIso a` basis single `single f r` to the `termIso (-1)` image of the
norm sum `∑_h single (fun _ => h) r`.  The degree-frame form of `termIso_d_seam`
(`CFT/Cup/DiagonalDifferential.lean`). -/
lemma d_termIso_inv_single_of_eq_seam {a : ℤ} (ha : a = 0)
    (f : Fin (termEntries a) → H) (r : k) :
    ((X).d a (-1)).hom ((termIso k H a).inv.hom (MonoidAlgebra.single f r))
      = (termIso k H (-1)).inv.hom (∑ h : H, MonoidAlgebra.single (fun _ : Fin 1 => h) r) := by
  subst ha
  rw [← Rep.inv_hom_apply (e := termIso k H _) (x := ((X).d _ _).hom _), termIso_d_seam k H f r]

/-- **The nonnegative differential on a basis single, at arbitrary `ℤ` degrees.**  For
`a = ↑n + 1`, `b = ↑n`, `X.d a b` sends the `termIso a` basis single `single f r` to the
`termIso b` image of the alternating face sum over `i : Fin (n+2)`, the tuples recast by
`finCongr`.  The degree-frame form of `termIso_d_ofNat` (`CFT/Cup/DiagonalDifferential.lean`). -/
lemma d_termIso_inv_single_of_eq_ofNat {a b : ℤ} (n : ℕ)
    (ha : a = (n : ℤ) + 1) (hb : b = n)
    (f : Fin (termEntries a) → H) (r : k) :
    ((X).d a b).hom ((termIso k H a).inv.hom (MonoidAlgebra.single f r))
      = (termIso k H b).inv.hom (∑ i : Fin (n + 1 + 1),
          MonoidAlgebra.single
            (fun x => f (finCongr (by
                rw [ha, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, termEntries_ofNat])
              (i.succAbove (finCongr (by rw [hb, termEntries_ofNat]) x))))
            (r * (-1 : k) ^ (i : ℕ))) := by
  subst ha hb
  rw [← Rep.inv_hom_apply (e := termIso k H _) (x := ((X).d _ _).hom _), termIso_d_ofNat k H n f r]
  rfl

/-- `Fin.append` is insensitive to a `Fin.cast` reindexing of its left block (pointwise, at
indices with equal values). -/
lemma append_cast_left_apply {α : Type*} {n n' m : ℕ} (h : n' = n) (xs : Fin n → α)
    (ys : Fin m → α) (j : Fin (n' + m)) (j' : Fin (n + m)) (hj : (j : ℕ) = j') :
    Fin.append (fun y => xs (Fin.cast h y)) ys j = Fin.append xs ys j' := by
  subst h
  obtain rfl := Fin.ext hj
  simp only [Fin.cast_eq_self]

/-- `Fin.append` is insensitive to a `Fin.cast` reindexing of its right block (pointwise, at
indices with equal values); the recast block `ys'` is given by its values. -/
lemma append_cast_right_apply {α : Type*} {n m m' : ℕ} (h : m' = m) (xs : Fin n → α)
    (ys : Fin m → α) (ys' : Fin m' → α) (hys : ∀ y, ys' y = ys (Fin.cast h y))
    (j : Fin (n + m')) (j' : Fin (n + m)) (hj : (j : ℕ) = j') :
    Fin.append xs ys' j = Fin.append xs ys j' := by
  subst h
  obtain rfl := Fin.ext hj
  simp only [Fin.cast_eq_self] at hys
  rw [funext hys]

end ElementTransport

/-- **The negative differential on the right (`mixedNegIso`) tensor factor.**

For `q ≥ 1`, the complete-standard differential
`X.d (-p-q) (-p-(q+1)) : X_{-p-q} ⟶ X_{-p-(q+1)}` (a step of the strictly-negative
half, since `-p-q ≤ -1`), conjugated on the *right* mixed identification
`mixedNegIso`, is the co-face / insertion sum on basis tuples: on `single c r`
(`c : Fin (p+q) → H`) it is
`∑_{pos : Fin (p+q+1)} ∑_{τ : H} (-1)^pos · single (insertNth pos τ c) r`.

This is the negative-degree analogue of `termIso_d_ofNat` for the mixed
identification.  The differential's codomain degree is written in the `ℕ`-cast
form `-(p:ℤ) - ((q+1:ℕ):ℤ)` (`= -p-q-1`) so that it matches, definitionally, the
domain object `X_{-p-(q+1)}` of the neighbour identification `mixedNegIso p (q+1)`.

Note: since the right factor lives in degree `-p-q ≤ -1`, its differential is
*always* a step of the strictly-negative half (`termIso_d_negSucc`/`negDiff`
regime) — the norm seam `X.d 0 (-1)` never occurs here (the seam is the domain
differential handled by the sibling task `cup-12-1-2-8-1`).  Hence a single
uniform formula covers all `q ≥ 1`, including the boundary `p + q = 1`.

Reuse: the transpose kernel `termIso_conj_d_negSucc_single`
(`groupCohomology.DiagonalDifferentialNeg`, from `cup-12-1-2-7`), bridged across the
`mixedNegIso = termIso ≪≫ eqToIso` module reindex and the degree identity
`-p-q = Int.negSucc (p+q-1)`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negative-face term). -/
theorem mixedNegIso_conj_d_single (p q : ℕ) [NeZero q] (c : Fin (p + q) → H) (r : k) :
    (mixedNegIso k H p (q + 1)).hom.hom
        (((completeStandardComplex k H).d (-(p : ℤ) - (q : ℤ))
              (-(p : ℤ) - ((q + 1 : ℕ) : ℤ))).hom
          ((mixedNegIso k H p q).inv.hom (MonoidAlgebra.single c r)))
      = ∑ pos : Fin (p + q + 1), ∑ τ : H,
          MonoidAlgebra.single (Fin.insertNth pos τ c) (r * (-1 : k) ^ (pos : ℕ)) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 :=
    ⟨q - 1, by have := Nat.pos_of_ne_zero (NeZero.ne q); omega⟩
  -- The two degree identities bridging the `ℕ`-cast forms to `Int.negSucc`.
  have hd1 : (-(p : ℤ) - ((q' + 1 : ℕ) : ℤ)) = Int.negSucc (p + q') := by
    rw [Int.negSucc_eq]; push_cast; ring
  have hd2 : (-(p : ℤ) - ((q' + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (p + q' + 1) := by
    rw [Int.negSucc_eq]; push_cast; ring
  -- The transpose kernel (co-face insertion sum) at `n = p + q'`.
  -- Morphism-level reduction of the `mixedNegIso` composite to the `termIso
  -- (negSucc _)` composite.
  have hmor :
      (mixedNegIso k H p (q' + 1)).inv ≫
          (completeStandardComplex k H).d (-(p : ℤ) - ((q' + 1 : ℕ) : ℤ))
            (-(p : ℤ) - ((q' + 1 + 1 : ℕ) : ℤ)) ≫
          (mixedNegIso k H p (q' + 1 + 1)).hom
        = (termIso k H (Int.negSucc (p + q'))).inv ≫
            (completeStandardComplex k H).d (Int.negSucc (p + q'))
              (Int.negSucc (p + q' + 1)) ≫
            (termIso k H (Int.negSucc (p + q' + 1))).hom := by
    rw [mixedNegIso, mixedNegIso,
      termIso_eqToIso k (-(p : ℤ) - ((q' + 1 : ℕ) : ℤ)) (Int.negSucc (p + q')) hd1,
      termIso_eqToIso k (-(p : ℤ) - ((q' + 1 + 1 : ℕ) : ℤ)) (Int.negSucc (p + q' + 1)) hd2,
      d_eq_eqToHom_comp_d_comp_eqToHom _ hd1 hd2]
    simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc]
    rfl
  have key := termIso_conj_d_negSucc_single k H (p + q') c r
  rw [← hmor] at key
  rw [← Rep.comp_apply, ← Rep.comp_apply]
  exact key

/-- **Composite `φ_{p,-p-q} ≫ (𝟙 ⊗ X.d (-p-q) (-p-(q+1)))` on a domain basis single.**

Post-composing the mixed diagonal family `phiPosNeg p q` (`p ≥ 0`, `q ≥ 1`) with
the differential on the *right* (negative-degree) tensor factor `X_{-p-q}`
evaluates, on a domain basis single `single σ 1` (transported through
`mixedDomainIso`), as the explicit `τ`-sum whose *left* factor is the unchanged
front block `front(σ,t)` (through `mixedPosIso`) and whose *right* factor is the
co-face insertion sum of `mixedNegIso_conj_d_single` applied to the back block
`back(t,σ) = (τ_p,…,τ₁, σ₁,…,σ_q)` (through `mixedNegIso p (q+1)`).

This is the negative, right-factor analogue of
`phiPosNeg_comp_dTensorOne_mixedIso_inv_single`.  Combines the core transport
`phiPosNeg_hom_mixedDomainIso_inv_single` with `mixedNegIso_conj_d_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negative-face term). -/
theorem phiPosNeg_comp_oneTensorD_mixedIso_inv_single (p q : ℕ) [NeZero q]
    (σ : Fin q → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (p : ℤ)))
        ((X).d (-(p : ℤ) - (q : ℤ)) (-(p : ℤ) - ((q + 1 : ℕ) : ℤ)))).hom
      ((phiPosNeg k H p q).hom
        ((mixedDomainIso k H q).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin p → H,
          ((mixedPosIso k H p).inv.hom (MonoidAlgebra.single (Fin.cons (σ 0) t) (1 : k)))
            ⊗ₜ[k] ((mixedNegIso k H p (q + 1)).inv.hom
              (∑ pos : Fin (p + q + 1), ∑ τ : H,
                MonoidAlgebra.single
                  (Fin.insertNth pos τ (Fin.append (fun j => t j.rev) σ))
                  ((1 : k) * (-1 : k) ^ (pos : ℕ)))) := by
  rw [phiPosNeg_hom_mixedDomainIso_inv_single k p q σ, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  have hd := mixedNegIso_conj_d_single k p q (Fin.append (fun j => t j.rev) σ) (1 : k)
  have h2 := congrArg (fun x => (mixedNegIso k H p (q + 1)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **LHS composite `X.d (-(q-1)) (-q) ≫ φ_{p,-p-q}` — interior regime `q ≥ 2`.**

Pre-composing the mixed diagonal family `phiPosNeg p (n+2)` with the
negative-half differential on its domain `X_{-(n+2)}` (feeding in from
`X_{-(n+1)} = X_{Int.negSucc n}`) evaluates, on a domain basis single
`single σ 1` (`σ : Fin (n+1) → H`, transported through `termIso`), as the
alternating co-face insertion sum `termIso_conj_d_negSucc_single` run through the
core transport `phiPosNeg_hom_mixedDomainIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, negative-domain term). -/
theorem phiPosNeg_comp_dcomp_negSucc_single (p n : ℕ) (σ : Fin (n + 1) → H) :
    (phiPosNeg k H p (n + 2)).hom
        (((X).d (Int.negSucc n) (Int.negSucc (n + 1))).hom
          ((termIso k H (Int.negSucc n)).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ pos : Fin (n + 2), ∑ τ : H, ∑ t : Fin p → H,
          (-1 : k) ^ (pos : ℕ) •
            (((mixedPosIso k H p).inv.hom
                (MonoidAlgebra.single
                  (Fin.cons ((Fin.insertNth pos τ σ : Fin (n + 2) → H) 0) t) (1 : k)))
              ⊗ₜ[k] ((mixedNegIso k H p (n + 2)).inv.hom
                (MonoidAlgebra.single
                  (Fin.append (fun j => t j.rev) (Fin.insertNth pos τ σ)) (1 : k)))) := by
  -- Rewrite the differential on the domain via `termIso_conj_d_negSucc_single`.
  have hd := termIso_conj_d_negSucc_single k H n σ (1 : k)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (Int.negSucc (n + 1))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  -- Bridge `termIso (negSucc (n+1)).inv` to `mixedDomainIso (n+2).inv` (defeq cast).
  have hbridge : ((X).d (Int.negSucc n) (Int.negSucc (n + 1))).hom
        ((termIso k H (Int.negSucc n)).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = (mixedDomainIso k H (n + 2)).inv.hom
          (∑ pos : Fin (n + 2), ∑ τ : H,
            MonoidAlgebra.single (Fin.insertNth pos τ σ) ((1 : k) * (-1 : k) ^ (pos : ℕ))) := by
    rw [h2]; rfl
  rw [hbridge]
  -- Distribute over the double sum, then the core transport.
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun pos _ => ?_)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  have hsingle : MonoidAlgebra.single (Fin.insertNth pos τ σ : Fin (n + 2) → H)
        ((1 : k) * (-1 : k) ^ (pos : ℕ))
      = (-1 : k) ^ (pos : ℕ)
          • MonoidAlgebra.single (Fin.insertNth pos τ σ : Fin (n + 2) → H) (1 : k) := by
    rw [MonoidAlgebra.smul_single', mul_one, one_mul]
  rw [hsingle, map_smul, map_smul,
    phiPosNeg_hom_mixedDomainIso_inv_single k p (n + 2) (Fin.insertNth pos τ σ), Finset.smul_sum]

/-- **LHS composite `X.d 0 (-1) ≫ φ_{p,-p-1}` — seam regime `q = 1`.**

Pre-composing `phiPosNeg p 1` with the norm-seam differential `X.d 0 (-1)` on its
domain `X_{-1}` (feeding in from `X_0`) evaluates, on a domain basis single
`single σ 1` (`σ : Fin 1 → H`, transported through `termIso`), as the norm sum
`termIso_seam_hom_single` run through the core transport
`phiPosNeg_hom_mixedDomainIso_inv_single`.  The seam collapses `σ` and spreads
over the whole `H`-orbit `d : Fin 1 → H`, so there is no `(-1)^i` sign.

blueprint.tex `cup:tate` (proof, the norm seam `∂₀ = ε ≫ μ`). -/
theorem phiPosNeg_comp_dcomp_seam_single (p : ℕ) (σ : Fin 1 → H) :
    (phiPosNeg k H p 1).hom
        (((X).d 0 (-1)).hom
          ((termIso k H 0).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ d : Fin 1 → H, ∑ t : Fin p → H,
          (((mixedPosIso k H p).inv.hom
              (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
            ⊗ₜ[k] ((mixedNegIso k H p 1).inv.hom
              (MonoidAlgebra.single (Fin.append (fun j => t j.rev) d) (1 : k)))) := by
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
  rw [phiPosNeg_hom_mixedDomainIso_inv_single k p 1 d]

/-- **RHS neighbour composite `φ_{0,-1} ≫ (X.d 0 (-1) ⊗ 𝟙)` — corner seam.**

At the corner `p = -1, q = -1` the `(p+1,q) = (0,-1)` neighbour term of the
negative chain identity is `phiPosNeg 0 1` post-composed with the norm-seam
differential on its *left* (positive-degree) tensor factor `X_0`.  Evaluated on a
domain basis single `single σ 1` (`σ : Fin 1 → H`, transported through
`mixedDomainIso`), the left factor `front(σ,t) = (σ₀)` is collapsed by the seam
`X.d 0 (-1)` (augmentation `ε` then coaugmentation `μ`) into the norm element
`seamNorm = ∑_d single d 1` of `X_{-1}`, spread over the whole `H`-orbit, tensored
with the unchanged back block `back(t,σ)` transported through `mixedNegIso 0 1`.

This is the seam analogue of `phiPosNeg_comp_dTensorOne_mixedIso_inv_single`
(which handles the positive-half differential `X.d (p+1) p`): here the left factor
lives in degree `0`, so its differential is the norm seam `X.d 0 (-1)` and there
is no `(-1)^i` face sign.  Combines the core transport
`phiPosNeg_hom_mixedDomainIso_inv_single` with the seam formula
`termIso_seam_hom_single` (from `cup-12-1-2-2-1-3-1`); `mixedPosIso 0 = termIso 0`.

blueprint.tex `cup:tate` (proof, mixed formula `φ_{p,-p-q}`; seam `∂₀ = ε ≫ μ`). -/
theorem phiPosNeg_comp_dTensorOne_seam_single (σ : Fin 1 → H) :
    (MonoidalCategory.tensorHom ((X).d (0 : ℤ) (-1 : ℤ))
        (𝟙 ((X).X (-(0 : ℤ) - ((1 : ℕ) : ℤ))))).hom
      ((phiPosNeg k H 0 1).hom
        ((mixedDomainIso k H 1).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin 0 → H,
          ((termIso k H (-1 : ℤ)).inv.hom (seamNorm k H))
            ⊗ₜ[k] ((mixedNegIso k H 0 1).inv.hom
              (MonoidAlgebra.single (Fin.append (fun j => t j.rev) σ) (1 : k))) := by
  rw [phiPosNeg_hom_mixedDomainIso_inv_single k 0 1 σ, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  -- `mixedPosIso 0 = termIso 0`; the seam collapses the front single onto the norm.
  change ((X).d (0 : ℤ) (-1 : ℤ)).hom
      ((termIso k H ((0 : ℕ) : ℤ)).inv.hom (MonoidAlgebra.single (Fin.cons (σ 0) t) (1 : k)))
    = (termIso k H (-1 : ℤ)).inv.hom (seamNorm k H)
  have hd := termIso_seam_hom_single k H (Fin.cons (σ 0) t)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (-1 : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **RHS composite `φ_{0,q} ≫ (X.d 0 (-1) ⊗ 𝟙)` — norm seam on the LEFT factor,
general `q`.**

This is the first RHS term of the `p = -1, q ≤ -2` case of
`diagonalφ_chain_neg`, where the `(p+1,q) = (0,q)` neighbour has crossed into the
`phiPosNeg` branch and the differential `X.d (p+1) p = X.d 0 (-1)` is the norm
**seam** (not a face map) acting on the *left* tensor factor `X_0` (transported
via `mixedPosIso 0 = termIso 0`).

Post-composing the core transport `phiPosNeg_hom_mixedDomainIso_inv_single` at
`p = 0` with the seam on the first factor evaluates, on a domain basis single
`single σ 1` (`σ : Fin q → H`, transported through `mixedDomainIso`), by feeding
the front block `Fin.cons (σ 0) t` through the seam lemma
`termIso_seam_hom_single` (`cup-12-1-2-2-1-3-1`): the seam collapses the front
block and spreads it over the whole `H`-orbit `d : Fin 1 → H` as `seamNorm`, so
there is no `(-1)^i` sign.  This is the general-`q` analogue of the `q = 0`
corner `phiNonneg00_comp_seamTensorOne_termIso_inv_single_corner`, but on the
`phiPosNeg` branch (the `p+q → p+q+1 = 0` boundary crossing).

blueprint.tex `cup:tate` (proof, the norm seam `∂₀ = ε ≫ μ`). -/
theorem phiPosNeg_comp_seamTensorOne_mixedIso_inv_single (q : ℕ) [NeZero q]
    (σ : Fin q → H) :
    (MonoidalCategory.tensorHom ((X).d 0 (-1))
        (𝟙 ((X).X (-(0 : ℤ) - (q : ℤ))))).hom
      ((phiPosNeg k H 0 q).hom
        ((mixedDomainIso k H q).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ t : Fin 0 → H,
          ((termIso k H (-1 : ℤ)).inv.hom (seamNorm k H))
            ⊗ₜ[k] ((mixedNegIso k H 0 q).inv.hom
              (MonoidAlgebra.single (Fin.append (fun j => t j.rev) σ) (1 : k))) := by
  rw [phiPosNeg_hom_mixedDomainIso_inv_single k 0 q σ, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  have hd := termIso_seam_hom_single k H (Fin.cons (σ 0) t)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (-1 : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **LHS of the seam corner `(p,q) = (-1,-1)` on a domain basis single.**

This is the negative-corner analogue of the interior LHS composite
`phiPosNeg_comp_dcomp_negSucc_single`, specialised to the fully-negative diagonal
`φneg 0 0 : X_{-2} ⟶ X_{-1} ⊗ X_{-1}` post-composed onto the boundary
differential `X.d (-1) (-2) = X.d (Int.negSucc 0) (Int.negSucc 1)`.

On a domain basis single `single c 1` (`c : Fin 1 → H`, transported into `X_{-1}`
through `termIso`), the boundary differential runs the alternating co-face
insertion sum `termIso_conj_d_negSucc_single`
(`single c 1 ↦ ∑_{pos:Fin 2} ∑_{τ:H} (-1)^pos • single (insertNth pos τ c) 1`),
and `φneg 0 0` then splits each resulting length-`2` tuple into its first ⊗ its
last entry (`negSplitFun 0 0`), realised `k`-linearly through
`freeHom_hom_single` and `ofMulActionTensorIso_inv_single` and transported back
to `X_{-1} ⊗ X_{-1}` through `termIso` on each factor.

Feeds the corner case `cup-12-1-2-2-4` of `diagonalφ_chain_neg`.

blueprint.tex `cup:tate` (proof, negative degree formula, `X_{-i} ≅ X_{i-1}`). -/
theorem φneg_zero_hom_single (σ : Fin (0 + 0 + 2) → H) (r : k) :
    (φneg k H 0 0).hom
        ((termIso k H (-((0 + 0 + 2 : ℕ) : ℤ))).inv.hom (MonoidAlgebra.single σ r))
      = r •
          (((termIso k H (-((0 + 1 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single (negSplitFun 0 0 σ).1 (1 : k)))
            ⊗ₜ[k] ((termIso k H (-((0 + 1 : ℕ) : ℤ))).inv.hom
              (MonoidAlgebra.single (negSplitFun 0 0 σ).2 (1 : k)))) := by
  -- Unfold `φneg 0 0`; all degrees match φneg's own identifications verbatim, so
  -- `termIso.hom ∘ termIso.inv` cancels and the transport pieces evaluate directly.
  rw [φneg,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_inv_apply,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [freeHom_hom_single]
  rw [Rep.hom_comp]
  rw [Representation.IntertwiningMap.comp_apply]
  rw [map_smul, map_smul]
  refine congrArg (fun z => r • z) ?_
  rw [tensorIso_inv]
  rw [ofMulActionTensorIso_inv_single k H (negSplitFun 0 0 σ).1 (negSplitFun 0 0 σ).2,
    Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]

/-- **LHS of the seam corner `(p,q) = (-1,-1)` on a domain basis single.** -/
theorem φneg_zero_comp_d_negSucc_single (c : Fin 1 → H) :
    (φneg k H 0 0).hom
        (((X).d (Int.negSucc 0) (Int.negSucc 1)).hom
          ((termIso k H (Int.negSucc 0)).inv.hom (MonoidAlgebra.single c (1 : k))))
      = ∑ pos : Fin 2, ∑ τ : H,
          (-1 : k) ^ (pos : ℕ) •
            (((termIso k H (Int.negSucc 0)).inv.hom
                (MonoidAlgebra.single (negSplitFun 0 0 (Fin.insertNth pos τ c)).1 (1 : k)))
              ⊗ₜ[k] ((termIso k H (Int.negSucc 0)).inv.hom
                (MonoidAlgebra.single (negSplitFun 0 0 (Fin.insertNth pos τ c)).2 (1 : k)))) := by
  -- Run the boundary differential via the co-face insertion sum.
  have hd := termIso_conj_d_negSucc_single k H 0 c (1 : k)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (Int.negSucc 1)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  rw [h2]
  rw [← Rep.comp_apply, map_sum]
  refine Finset.sum_congr rfl (fun pos _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  -- `φneg 0 0` on the inserted length-`2` tuple, via the clean basis-single lemma
  -- (the `Int.negSucc 1` codomain degree is defeq to `φneg`'s `-(0+0+2)`).
  rw [Rep.comp_apply]
  rw [show (1 : k) * (-1 : k) ^ (pos : ℕ) = (-1 : k) ^ (pos : ℕ) from one_mul _]
  exact φneg_zero_hom_single k (H := H) (Fin.insertNth pos τ c) ((-1 : k) ^ (pos : ℕ))

/-- **Composite `φ_{0,0} ≫ (𝟙 ⊗ X.d 0 (-1))` on a basis single** (norm seam on
the *second* factor; `(0,0)` corner).

This is the mirror of `phiNonneg00_comp_seamTensorOne_termIso_inv_single_corner`
with the norm seam `X.d 0 (-1) : X_0 ⟶ X_{-1}` acting on the *right* (back)
tensor factor instead of the left.  On a basis single `single σ 1` (transported
through `termIso 0`), the back truncation is collapsed and spread over the whole
`H`-orbit `h : H` through `(termIso (-1)).inv`, tensored with the (unchanged)
front truncation through `(termIso 0).inv`.  As with the seamTensorOne mirror
there is no `(-1)^i` sign.

Combines the core transport `phiNonneg_hom_termIso_inv_single` (splitting
`φ_{0,0}` into its two `phiNonnegBasis 0 0 σ` factors) with the norm-seam
differential formula `termIso_d_seam` pushed through the *second* factor.

Needed by `diagonalφ_chain_posNeg` case A (`cup-12-1-2-4-1`, the `p = 0, q = -1`
corner).

blueprint.tex `cup:tate` (proof, mixed degree formula, RHS term seam on right). -/
theorem phiNonneg00_comp_oneTensorSeam_termIso_inv_single_corner (σ : Fin 1 → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (0 : ℤ))) ((X).d 0 (-1))).hom
        ((phiNonneg k H 0 0).hom
          ((termIso k H (0 : ℤ)).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (0 : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (-1 : ℤ)).inv.hom
            (∑ h : H, MonoidAlgebra.single (fun _ : Fin 1 => h) (1 : k))) := by
  have key : (phiNonneg k H 0 0).hom
      ((termIso k H (0 : ℤ)).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = ((termIso k H (0 : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (0 : ℤ)).inv.hom
            (MonoidAlgebra.single (phiNonnegBasis (H := H) 0 0 σ).2 (1 : k))) :=
    phiNonneg_hom_termIso_inv_single k H 0 0 σ
  rw [key, Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  have hd := termIso_d_seam k H (phiNonnegBasis (H := H) 0 0 σ).2 (1 : k)
  have h2 := congrArg (fun x => (termIso k H (-1 : ℤ)).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2

/-- **Composite `φ_{-(a'+1),-(b+1)} ≫ (X.d ⊗ 𝟙)` on a domain basis single**
(interior neg regime, front factor).

Post-composing the fully-negative diagonal family `φneg a' b` with the
negative-half differential on its *front* (left) tensor factor `X_{-(a'+1)}`
(feeding out into `X_{-(a'+2)}`) evaluates, on a domain basis single
`single σ 1` (`σ : Fin (a'+b+2) → H`, transported through `termIso`), as the
single tensor whose left factor is the co-face insertion sum
`termIso_conj_d_negSucc_single` (`cup-12-1-2-2-1-2`) applied to the front block
`(negSplitFun a' b σ).1`, and whose right (back) factor is unchanged.

Both tensor factors of `φneg` sit in strictly negative degree, so the front
differential is the negative co-face insertion sum — the front-only analogue of
`phiPosNeg_comp_dTensorOne_mixedIso_inv_single` (whose left factor used the
*positive* face sum `termIso_d_ofNat`).  Combines the core transport
`φneg_hom_termIso_hom_single` (`cup-12-1-2-2-7-1`) with
`termIso_conj_d_negSucc_single`.

blueprint.tex `cup:tate` (proof, negative degree formula, front-face term). -/
theorem φneg_comp_dTensorOne_termIso_inv_single (a' b : ℕ)
    (σ : Fin (a' + b + 2) → H) :
    (MonoidalCategory.tensorHom
        ((X).d (Int.negSucc a') (Int.negSucc (a' + 1)))
        (𝟙 ((X).X (Int.negSucc b)))).hom
      ((φneg k H a' b).hom
        ((termIso k H (-(↑(a' + b + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (Int.negSucc (a' + 1))).inv.hom
            (∑ pos : Fin (a' + 2), ∑ τ : H,
              MonoidAlgebra.single (Fin.insertNth pos τ (negSplitFun a' b σ).1)
                ((1 : k) * (-1 : k) ^ (pos : ℕ))))
        ⊗ₜ[k] ((termIso k H (Int.negSucc b)).inv.hom
            (MonoidAlgebra.single (negSplitFun a' b σ).2 (1 : k))) := by
  -- Bridge the raw `φneg` output (`termIso` at `-↑(k+1)`, whose `termEntries`
  -- index does not reduce at `instances` transparency) into the `Int.negSucc`
  -- spelling, where the index reduces definitionally so the tensor factors are
  -- consumable by `tensor_apply`.
  have keyf :
      (φneg k H a' b).hom
          ((termIso k H (-(↑(a' + b + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ (1 : k)))
        = ((termIso k H (Int.negSucc a')).inv.hom
              (MonoidAlgebra.single (negSplitFun a' b σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (Int.negSucc b)).inv.hom
              (MonoidAlgebra.single (negSplitFun a' b σ).2 (1 : k))) :=
    φneg_hom_termIso_hom_single k a' b σ
  rw [keyf, Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) ?_ rfl
  have hd := termIso_conj_d_negSucc_single k H a' (negSplitFun a' b σ).1 (1 : k)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (Int.negSucc (a' + 1))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2


/-- `φneg_comp_dTensorOne_termIso_inv_single` at the spelling its `reindexDiag` consumer
carries after `subst`: domain tuple typed `Fin (termEntries (-↑(a'+b+2)))`, differential
`X.d (-↑(a'+1)) (-↑(a'+2)) ⊗ 𝟙 X_{-(b+1)}` (the `Int.neg` spellings of `φneg`'s
codomain degrees).  Lets `reindexDiag_φneg_comp_dTensorOne_termIso_inv_single` rewrite with
plain `rw`. -/
theorem φneg_comp_dTensorOne_termIso_inv_single_of_termEntries (a' b : ℕ)
    (σ : Fin (termEntries (-(↑(a' + b + 2) : ℤ))) → H) :
    (MonoidalCategory.tensorHom ((X).d (-(↑(a' + 1) : ℤ)) (-(↑(a' + 2) : ℤ)))
        (𝟙 ((X).X (-(↑(b + 1) : ℤ))))).hom
      ((φneg k H a' b).hom
        ((termIso k H (-(↑(a' + b + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (Int.negSucc (a' + 1))).inv.hom
            (∑ pos : Fin (a' + 2), ∑ τ : H,
              MonoidAlgebra.single
                (Fin.insertNth pos τ
                  (negSplitFun a' b (fun i => σ (finCongr
                    (termEntries_neg (a' + b + 2)).symm i))).1)
                ((1 : k) * (-1 : k) ^ (pos : ℕ))))
        ⊗ₜ[k] ((termIso k H (Int.negSucc b)).inv.hom
            (MonoidAlgebra.single (negSplitFun a' b (fun i => σ (finCongr
              (termEntries_neg (a' + b + 2)).symm i))).2 (1 : k))) :=
  φneg_comp_dTensorOne_termIso_inv_single k a' b σ
/-- **Composite `φ_{-(a+1),-(b'+1)} ≫ (𝟙 ⊗ X.d)` on a domain basis single**
(interior neg regime, back factor).

Post-composing the fully-negative diagonal family `φneg a b'` with the
negative-half differential on its *back* (right) tensor factor `X_{-(b'+1)}`
(feeding out into `X_{-(b'+2)}`) evaluates, on a domain basis single
`single σ 1` (`σ : Fin (a+b'+2) → H`, transported through `termIso`), as the
single tensor whose left (front) factor is unchanged and whose right factor is
the co-face insertion sum `termIso_conj_d_negSucc_single` (`cup-12-1-2-2-1-2`)
applied to the back block `(negSplitFun a b' σ).2`.

The back, negative-degree analogue of `φneg_comp_dTensorOne_termIso_inv_single`
(and the fully-negative counterpart of
`phiPosNeg_comp_oneTensorD_mixedIso_inv_single`).  Combines the core transport
`φneg_hom_termIso_hom_single` (`cup-12-1-2-2-7-1`) with
`termIso_conj_d_negSucc_single`.

blueprint.tex `cup:tate` (proof, negative degree formula, back-face term). -/
theorem φneg_comp_oneTensorD_termIso_inv_single (a b' : ℕ)
    (σ : Fin (a + b' + 2) → H) :
    (MonoidalCategory.tensorHom
        (𝟙 ((X).X (Int.negSucc a)))
        ((X).d (Int.negSucc b') (Int.negSucc (b' + 1)))).hom
      ((φneg k H a b').hom
        ((termIso k H (-(↑(a + b' + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (Int.negSucc a)).inv.hom
            (MonoidAlgebra.single (negSplitFun a b' σ).1 (1 : k)))
        ⊗ₜ[k] ((termIso k H (Int.negSucc (b' + 1))).inv.hom
            (∑ pos : Fin (b' + 2), ∑ τ : H,
              MonoidAlgebra.single (Fin.insertNth pos τ (negSplitFun a b' σ).2)
                ((1 : k) * (-1 : k) ^ (pos : ℕ)))) := by
  -- Bridge the raw `φneg` output into the `Int.negSucc` spelling (see the
  -- companion front-factor lemma above).
  have keyf :
      (φneg k H a b').hom
          ((termIso k H (-(↑(a + b' + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ (1 : k)))
        = ((termIso k H (Int.negSucc a)).inv.hom
              (MonoidAlgebra.single (negSplitFun a b' σ).1 (1 : k)))
          ⊗ₜ[k] ((termIso k H (Int.negSucc b')).inv.hom
              (MonoidAlgebra.single (negSplitFun a b' σ).2 (1 : k))) :=
    φneg_hom_termIso_hom_single k a b' σ
  rw [keyf, Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congr_arg₂ (· ⊗ₜ[k] ·) rfl ?_
  have hd := termIso_conj_d_negSucc_single k H b' (negSplitFun a b' σ).2 (1 : k)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (Int.negSucc (b' + 1))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  exact h2


/-- `φneg_comp_oneTensorD_termIso_inv_single` at the spelling its `reindexDiag` consumer
carries after `subst`: domain tuple typed `Fin (termEntries (-↑(a+b+2)))`, factors at the
`Int.neg` spellings `X_{-(a+1)}`, `X.d (-↑(b+1)) (-↑(b+2))` of `φneg`'s codomain degrees.
Lets `reindexDiag_φneg_comp_oneTensorD_termIso_inv_single` rewrite with plain `rw`. -/
theorem φneg_comp_oneTensorD_termIso_inv_single_of_termEntries (a b : ℕ)
    (σ : Fin (termEntries (-(↑(a + b + 2) : ℤ))) → H) :
    (MonoidalCategory.tensorHom (𝟙 ((X).X (-(↑(a + 1) : ℤ))))
        ((X).d (-(↑(b + 1) : ℤ)) (-(↑(b + 2) : ℤ)))).hom
      ((φneg k H a b).hom
        ((termIso k H (-(↑(a + b + 2) : ℤ))).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ((termIso k H (Int.negSucc a)).inv.hom
            (MonoidAlgebra.single (negSplitFun a b (fun i => σ (finCongr
              (termEntries_neg (a + b + 2)).symm i))).1 (1 : k)))
        ⊗ₜ[k] ((termIso k H (Int.negSucc (b + 1))).inv.hom
            (∑ pos : Fin (b + 2), ∑ τ : H,
              MonoidAlgebra.single
                (Fin.insertNth pos τ
                  (negSplitFun a b (fun i => σ (finCongr
                    (termEntries_neg (a + b + 2)).symm i))).2)
                ((1 : k) * (-1 : k) ^ (pos : ℕ)))) :=
  φneg_comp_oneTensorD_termIso_inv_single k a b σ
/-- **LHS composite `X.d (-(a+b+1)) (-(a+b+2)) ≫ φneg a b` on a basis single.**

Pre-composing the negative diagonal family `φneg a b` (`= φ_{-(a+1),-(b+1)}`)
with the negative-half differential on its domain `X_{-(a+b+2)}` (feeding in from
`X_{-(a+b+1)} = X_{Int.negSucc (a+b)}`) evaluates, on a domain basis single
`single τ 1` (`τ : Fin (a+b+1) → H`, transported through `termIso`), as the
alternating co-face insertion sum `termIso_conj_d_negSucc_single`
(`cup-12-1-2-2-1-2`) run through the negative core transport
`φneg_hom_termIso_hom_single` (`cup-12-1-2-2-7-1`): for each insertion position
`pos : Fin (a+b+2)` and inserted coordinate `t ∈ H`, the front/back split
`negSplitFun a b (insertNth pos t τ)` transported back into `X_{-(a+1)}` and
`X_{-(b+1)}`, with alternating sign `(-1)^pos`.

This is the left-hand side that the interior negative chain assembly
(`cup-12-1-2-2-7`) consumes.

blueprint.tex `cup:tate` (proof, `X_{-i} ≅ X_{i-1}` transpose, negative formula). -/
theorem φneg_comp_dcomp_negSucc_single (a b : ℕ) (τ : Fin (a + b + 1) → H) :
    (φneg k H a b).hom
        (((X).d (Int.negSucc (a + b)) (Int.negSucc (a + b + 1))).hom
          ((termIso k H (Int.negSucc (a + b))).inv.hom (MonoidAlgebra.single τ (1 : k))))
      = ∑ pos : Fin (a + b + 2), ∑ t : H,
          (-1 : k) ^ (pos : ℕ) •
            (((termIso k H (-(↑(a + 1) : ℤ))).inv.hom
                (MonoidAlgebra.single (negSplitFun a b (Fin.insertNth pos t τ)).1 (1 : k)))
              ⊗ₜ[k] ((termIso k H (-(↑(b + 1) : ℤ))).inv.hom
                (MonoidAlgebra.single (negSplitFun a b (Fin.insertNth pos t τ)).2 (1 : k)))) := by
  -- Rewrite the differential on the domain via `termIso_conj_d_negSucc_single`.
  have hd := termIso_conj_d_negSucc_single k H (a + b) τ (1 : k)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  have h2 := congrArg (fun x => (termIso k H (Int.negSucc (a + b + 1))).inv.hom x) hd
  rw [Rep.inv_hom_apply] at h2
  -- Bridge `termIso (negSucc (a+b+1)).inv` to `termIso (-(a+b+2)).inv` (defeq cast),
  -- the leading identification of `φneg`.
  have hbridge : ((X).d (Int.negSucc (a + b)) (Int.negSucc (a + b + 1))).hom
        ((termIso k H (Int.negSucc (a + b))).inv.hom (MonoidAlgebra.single τ (1 : k)))
      = (termIso k H (-(↑(a + b + 2) : ℤ))).inv.hom
          (∑ pos : Fin (a + b + 2), ∑ t : H,
            MonoidAlgebra.single (Fin.insertNth pos t τ) ((1 : k) * (-1 : k) ^ (pos : ℕ))) := by
    rw [h2]; rfl
  rw [hbridge, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun pos _ => ?_)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  -- Convert the coefficient `1 * (-1)^pos` into the scalar-multiple form
  -- `(-1)^pos • single _ 1`, then pull the scalar through both linear maps.
  rw [one_mul]
  exact φneg_hom_termIso_hom_single' k a b (Fin.insertNth pos t τ) _


/-- **Degree bookkeeping** `termEntries (i+1) + 1 = (-i).toNat` for `i ≤ -2`. -/
lemma termEntries_add_one_eq (i : ℤ) (hi : i ≤ -2) :
    termEntries (i + 1) + 1 = (-i).toNat := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = Int.negSucc (m + 1) := ⟨(-i).toNat - 2, by omega⟩
  rfl

/-- `phiPosNeg_comp_dcomp_negSucc_single` with the differential's target written
`-(↑(n + 2))` (the frame `phiPosNeg_comp_dcomp_negInt_single` reaches after `rw`). -/
theorem phiPosNeg_comp_dcomp_negSucc_single' (p n : ℕ) (σ : Fin (n + 1) → H) :
    (phiPosNeg k H p (n + 2)).hom
        (((X).d (Int.negSucc n) (-(↑(n + 2) : ℤ))).hom
          ((termIso k H (Int.negSucc n)).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = ∑ pos : Fin (n + 2), ∑ τ : H, ∑ t : Fin p → H,
          (-1 : k) ^ (pos : ℕ) •
            (((mixedPosIso k H p).inv.hom
                (MonoidAlgebra.single
                  (Fin.cons ((Fin.insertNth pos τ σ : Fin (n + 2) → H) 0) t) (1 : k)))
              ⊗ₜ[k] ((mixedNegIso k H p (n + 2)).inv.hom
                (MonoidAlgebra.single
                  (Fin.append (fun j => t j.rev) (Fin.insertNth pos τ σ)) (1 : k)))) :=
  phiPosNeg_comp_dcomp_negSucc_single k p n σ

/-- **Integer-frame LHS composite `X.d (i+1) i ≫ φ_{P,-P+i}` on a basis single.**

For a degree `i ≤ -2` (so `i + 1 ≤ -1` is still strict-negative), pre-composing
`phiPosNeg P (-i).toNat` with the negative-half differential `X.d (i+1) i` on its
domain (bridged by the `eqToHom : X_i → X_{-(-i).toNat}` degree cast that
identifies `X_i` with `phiPosNeg`'s domain) evaluates, on a domain basis single
`single c 1` (`c : Fin (termEntries (i+1)) → H`, transported through `termIso`),
as the alternating co-face insertion `τ`-sum of
`phiPosNeg_comp_dcomp_negSucc_single`.

This is the integer-index spelling of `phiPosNeg_comp_dcomp_negSucc_single`,
obtained by `subst`-ing the `negSucc` witness `i = Int.negSucc (n+1)` (a genuine
variable, so the substitution reaches every dependent degree position) so that
`X.d`, `termIso`, `phiPosNeg` and the bridging `eqToHom` all collapse to their
`negSucc`/`ℕ` forms *definitionally*.  It is the reusable inner kernel of the
case-D LHS bridge `diagonalφ_posNeg_lhs_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg interior LHS). -/
theorem phiPosNeg_comp_dcomp_negInt_single (P : ℕ) (i : ℤ) (hi : i ≤ -2)
    [NeZero (-i).toNat] (c : Fin (termEntries (i + 1)) → H) :
    (phiPosNeg k H P (-i).toNat).hom
        ((eqToHom (congrArg (completeStandardComplex k H).X
            (show i = -(((-i).toNat : ℕ) : ℤ) by omega))).hom
          (((X).d (i + 1) i).hom
            ((termIso k H (i + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = ∑ pos : Fin (termEntries (i + 1) + 1), ∑ τ : H, ∑ t : Fin P → H,
          (-1 : k) ^ (pos : ℕ) •
            (((mixedPosIso k H P).inv.hom
                (MonoidAlgebra.single
                  (Fin.cons
                    ((Fin.insertNth pos τ c : Fin (termEntries (i + 1) + 1) → H) 0) t)
                    (1 : k)))
              ⊗ₜ[k] ((mixedNegIso k H P (-i).toNat).inv.hom
                (MonoidAlgebra.single
                  (fun x : Fin (P + (-i).toNat) =>
                    Fin.append (fun j => t j.rev)
                      (Fin.insertNth pos τ c : Fin (termEntries (i + 1) + 1) → H)
                      (finCongr (by rw [termEntries_add_one_eq i hi]) x))
                    (1 : k)))) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(↑(n + 2) : ℤ) := ⟨(-i).toNat - 2, by omega⟩
  -- `i = -(n+2)`: rewrite the degrees `i + 1 = negSucc n` and `(-i).toNat = n + 2` (the
  -- dependent proofs and the instance are generalised first so `rw` can move them), so the
  -- bridging `eqToHom` and the `finCongr` become identities and the goal is the
  -- `negSucc` kernel `phiPosNeg_comp_dcomp_negSucc_single'`.
  revert ‹NeZero (-(-(↑(n + 2) : ℤ))).toNat›
  generalize_proofs h₁ h₂ h₃ h₄
  revert h₁ h₂ h₃ h₄ c
  rw [show -(↑(n + 2) : ℤ) + 1 = Int.negSucc n by omega, neg_neg, Int.toNat_natCast]
  intro c _ _ _ _ _
  simp only [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply,
    finCongr_refl, Equiv.refl_apply]
  rw [phiPosNeg_comp_dcomp_negSucc_single' k P n c]
  rfl

/-- **Interior `posNeg` LHS on a single basis tuple (case D transport bridge).**

In the strict-negative interior regime `0 ≤ p`, `q ≤ -1`, `p + q ≤ -2`, the
left-hand side of the case-D goal of `diagonalφ_chain_posNeg`

  `X.d (p+q+1) (p+q) ≫ reindexDiag (phiPosNeg k H p.toNat (-(p+q)).toNat)`

evaluated on a domain basis single `single c 1` (`c : Fin (termEntries (p+q+1)) → H`,
transported through `termIso`) expands into the explicit `τ`-sum produced by
`phiPosNeg_comp_dcomp_negSucc_single`, still wrapped by the trailing `reindexDiag`
tensor transports `tensorHom (eqToHom …) (eqToHom …)` (the output degree
bookkeeping `↑p.toNat = p`, `-↑p.toNat - ↑(-(p+q)).toNat = q`, both `omega`).

The crux transport reconciliation is factored into the reusable integer-frame
kernel `phiPosNeg_comp_dcomp_negInt_single` (which `subst`s the `negSucc` witness
on the *free* degree variable `i = p+q`, reducing every dependent degree position
to its `negSucc`/`ℕ` form definitionally).  Here we only `obtain ⟨P, rfl⟩` for
`p = ↑P`, unfold `reindexDiag`, and rewrite the inner
`phiPosNeg ∘ eqToHom ∘ X.d ∘ termIso.inv` on the single by that kernel; the trailing
`reindexDiag` codomain `eqToHom` on the negative tensor factor (`X_{-p-q} → X_q`)
survives as the explicit output transport that the combinatorial task
`cup-12-1-2-4-4-2` absorbs.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg interior LHS). -/
theorem diagonalφ_posNeg_lhs_single (p q : ℤ) (hp : 0 ≤ p) (hs2 : p + q ≤ -2)
    [NeZero (-(p + q)).toNat] (c : Fin (termEntries (p + q + 1)) → H) :
    ((X).d (p + q + 1) (p + q) ≫
        reindexDiag k H (by omega) (by omega) (by omega)
          (phiPosNeg k H p.toNat (-(p + q)).toNat)).hom
      ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X ((p.toNat : ℤ)) = (X).X p by congr 1; omega))
            (eqToHom (show (X).X (-((p.toNat : ℤ)) - (((-(p + q)).toNat : ℕ) : ℤ))
                        = (X).X q by congr 1; omega))).hom
          (∑ pos : Fin (termEntries (p + q + 1) + 1), ∑ τ : H, ∑ t : Fin p.toNat → H,
            (-1 : k) ^ (pos : ℕ) •
              (((mixedPosIso k H p.toNat).inv.hom
                  (MonoidAlgebra.single
                    (Fin.cons
                      ((Fin.insertNth pos τ c : Fin (termEntries (p + q + 1) + 1) → H) 0) t)
                      (1 : k)))
                ⊗ₜ[k] ((mixedNegIso k H p.toNat (-(p + q)).toNat).inv.hom
                  (MonoidAlgebra.single
                    (fun x : Fin (p.toNat + (-(p + q)).toNat) =>
                      Fin.append (fun j => t j.rev)
                        (Fin.insertNth pos τ c : Fin (termEntries (p + q + 1) + 1) → H)
                        (finCongr (by rw [termEntries_add_one_eq (p + q) hs2]) x))
                      (1 : k))))) := by
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = (P : ℤ) := ⟨p.toNat, by omega⟩
  -- Unfold the composite and `reindexDiag`, exposing the leading domain `eqToHom`
  -- and the trailing `tensorHom (eqToHom) (eqToHom)` codomain transports.
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, reindexDiag]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_tensorHom]
  -- The inner `phiPosNeg ∘ eqToHom ∘ X.d ∘ termIso.inv` on the single is exactly the
  -- integer-frame kernel once `(↑P).toNat` is normalized to `P` (cast proofs generalized
  -- first, so `rw`'s motive stays type-correct); the trailing tensor transports then
  -- coincide on both sides (proof-irrelevant `eqToHom`s between the same objects).
  generalize_proofs h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  revert h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [Int.toNat_natCast]
  intro _ _ _ _ _ _ _ _
  rw [phiPosNeg_comp_dcomp_negInt_single k P ((P : ℤ) + q) (by omega) c]

/-- **Seam `posNeg` LHS on a single basis tuple (case B transport bridge).**

The seam analogue of `diagonalφ_posNeg_lhs_single`.  In the seam regime
`0 ≤ p`, `q ≤ -1`, `p + q = -1` (so `p + q + 1 = 0`, `-(p+q) = 1`), the
left-hand side of the case-B goal of `diagonalφ_chain_posNeg`

  `X.d (p+q+1) (p+q) ≫ reindexDiag (phiPosNeg k H p.toNat (-(p+q)).toNat)`

evaluated on a domain basis single `single c 1` (`c : Fin (termEntries (p+q+1)) → H`,
transported through `termIso`) expands into the explicit norm sum produced by
`phiPosNeg_comp_dcomp_seam_single` (the norm seam `X.d 0 (-1)` collapses the
domain single and spreads it over the whole `H`-orbit `d : Fin 1 → H`, so there is
no `(-1)^i` face sign), still wrapped by the trailing `reindexDiag` tensor
transports `tensorHom (eqToHom …) (eqToHom …)` (output degree bookkeeping
`↑p.toNat = p`, `-↑p.toNat - ↑1 = q`, both `omega`).

Here `p = ↑P` and `q = Int.negSucc P` are `obtain`-ed so every dependent degree
position (`X.d 0 (-1)`, `termIso 0`, `phiPosNeg P 1`, and the leading domain
`eqToHom` of `reindexDiag`) reduces to its seam/`ℕ` form definitionally, letting
the inner `phiPosNeg ∘ X.d 0 (-1) ∘ termIso.inv` on the single be rewritten by
`phiPosNeg_comp_dcomp_seam_single k P` and the trailing tensor transports close
by `rfl`.

This is the integer-index spelling of `phiPosNeg_comp_dcomp_seam_single` (the
seam analogue of `phiPosNeg_comp_dcomp_negInt_single`): the degree `i = p + q`
is kept as a free variable pinned to `-1`, so `subst`-ing `hi : i = -1` collapses
`X.d (i+1) i`, `termIso (i+1)`, `phiPosNeg P (-i).toNat` and the bridging
`eqToHom` to their seam (`0`/`-1`, `q = 1`) forms definitionally, matching the
literal seam kernel up to that defeq.

blueprint.tex `cup:tate` (proof, the norm seam `∂₀ = ε ≫ μ`). -/
theorem phiPosNeg_comp_dcomp_seamInt_single (P : ℕ) (i : ℤ) (hi : i = -1)
    [NeZero (-i).toNat] (c : Fin (termEntries (i + 1)) → H) :
    (phiPosNeg k H P (-i).toNat).hom
        ((eqToHom (congrArg (completeStandardComplex k H).X
            (show i = -(((-i).toNat : ℕ) : ℤ) by omega))).hom
          (((X).d (i + 1) i).hom
            ((termIso k H (i + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = ∑ d : Fin 1 → H, ∑ t : Fin P → H,
          (((mixedPosIso k H P).inv.hom
              (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
            ⊗ₜ[k] ((mixedNegIso k H P (-i).toNat).inv.hom
              (MonoidAlgebra.single
                (fun x : Fin (P + (-i).toNat) =>
                  Fin.append (fun j => t j.rev) d
                    (finCongr (show P + 1 = P + (-i).toNat by omega).symm x))
                  (1 : k)))) := by
  subst hi
  -- Normalize `-1 + 1` and `(-(-1)).toNat` to the seam kernel's literals `0`, `1`; the
  -- instance and the cast proofs mentioning them are generalized and reverted first, so
  -- that `rw`'s motive stays type-correct.
  revert c
  rw [show (-1 : ℤ) + 1 = 0 by norm_num]
  intro c
  revert ‹NeZero (-(-1 : ℤ)).toNat›
  generalize_proofs h₁ h₂ h₃ h₄
  revert h₁ h₂ h₃ h₄
  rw [show (-(-1 : ℤ)).toNat = 1 by norm_num]
  intro _ _ _ _ _
  simp only [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply,
    finCongr_refl, Equiv.refl_apply]
  rw [phiPosNeg_comp_dcomp_seam_single k P c]

/-- **Seam `posNeg` LHS on a single basis tuple (case B transport bridge).**

The seam analogue of `diagonalφ_posNeg_lhs_single`.  In the seam regime
`0 ≤ p`, `q ≤ -1`, `p + q = -1` (so `p + q + 1 = 0`, `-(p+q) = 1`), the
left-hand side of the case-B goal of `diagonalφ_chain_posNeg`

  `X.d (p+q+1) (p+q) ≫ reindexDiag (phiPosNeg k H p.toNat (-(p+q)).toNat)`

evaluated on a domain basis single `single c 1` (`c : Fin (termEntries (p+q+1)) → H`,
transported through `termIso`) expands into the explicit norm sum produced by
`phiPosNeg_comp_dcomp_seam_single` (the norm seam `X.d 0 (-1)` collapses the
domain single and spreads it over the whole `H`-orbit `d : Fin 1 → H`, so there is
no `(-1)^i` face sign), still wrapped by the trailing `reindexDiag` tensor
transports `tensorHom (eqToHom …) (eqToHom …)` (output degree bookkeeping
`↑p.toNat = p`, `-↑p.toNat - ↑(-(p+q)).toNat = q`, both `omega`).

The crux transport reconciliation is factored into the integer-frame kernel
`phiPosNeg_comp_dcomp_seamInt_single` (which `subst`s the pin `i = p+q = -1`);
here we only `obtain ⟨P, rfl⟩` for `p = ↑P`, unfold `reindexDiag`, rewrite the
inner `phiPosNeg ∘ eqToHom ∘ X.d ∘ termIso.inv` on the single by that kernel, and
close the trailing `reindexDiag` tensor transports by `rfl`.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg seam LHS). -/
theorem diagonalφ_posNeg_lhs_seam_single (p q : ℤ) (hp : 0 ≤ p) (hc : p + q = -1)
    [NeZero (-(p + q)).toNat] (c : Fin (termEntries (p + q + 1)) → H) :
    ((X).d (p + q + 1) (p + q) ≫
        reindexDiag k H (by omega) (by omega) (by omega)
          (phiPosNeg k H p.toNat (-(p + q)).toNat)).hom
      ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X ((p.toNat : ℤ)) = (X).X p by congr 1; omega))
            (eqToHom (show (X).X (-((p.toNat : ℤ)) - (((-(p + q)).toNat : ℕ) : ℤ))
                        = (X).X q by congr 1; omega))).hom
          (∑ d : Fin 1 → H, ∑ t : Fin p.toNat → H,
            (((mixedPosIso k H p.toNat).inv.hom
                (MonoidAlgebra.single (Fin.cons (d 0) t) (1 : k)))
              ⊗ₜ[k] ((mixedNegIso k H p.toNat (-(p + q)).toNat).inv.hom
                (MonoidAlgebra.single
                  (fun x : Fin (p.toNat + (-(p + q)).toNat) =>
                    Fin.append (fun j => t j.rev) d
                      (finCongr (show p.toNat + 1 = p.toNat + (-(p + q)).toNat
                        by omega).symm x))
                    (1 : k))))) := by
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = (P : ℤ) := ⟨p.toNat, by omega⟩
  -- Unfold the composite and `reindexDiag`, exposing the leading domain `eqToHom`
  -- and the trailing `tensorHom (eqToHom) (eqToHom)` codomain transports.
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, reindexDiag]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_tensorHom]
  -- The inner `phiPosNeg ∘ eqToHom ∘ X.d ∘ termIso.inv` on the single is exactly
  -- the integer-frame seam kernel once `(↑P).toNat` is normalized to `P` (cast proofs
  -- generalized first); the trailing tensor transports then coincide.
  generalize_proofs h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  revert h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [Int.toNat_natCast]
  intro _ _ _ _ _ _ _ _
  rw [phiPosNeg_comp_dcomp_seamInt_single k P ((P : ℤ) + q) (by omega) c]

omit [Finite H] [DecidableEq H] in
/-- Transport of a basis `single` along an `eqToHom` between permutation modules
`k[H^a] = k[H^b]` (from `a = b`) reindexes the tuple by `finCongr`. -/
lemma eqToHom_ofMulAction_single {a b : ℕ} (h : a = b) (c : Fin a → H) :
    (eqToHom (by rw [h] :
        Rep.ofMulAction k H (Fin a → H) = Rep.ofMulAction k H (Fin b → H))).hom
        (MonoidAlgebra.single c (1 : k))
      = MonoidAlgebra.single (fun i => c (finCongr h.symm i)) (1 : k) := by
  subst h; simp

/-- Domain-transport reconciliation: the leading `eqToHom : X_D ≅ X_{-Q}`
(`D = -↑Q`) composed with `termIso D` inverse on a basis `single c` equals the
`mixedDomainIso Q` inverse on the `finCongr`-reindexed tuple.  This bridges the
ℤ-frame domain single of the chain identity to the ℕ-frame domain expected by the
`phiPosNeg` composite-expansion lemmas. -/
lemma eqToHom_termIso_inv_single (D : ℤ) (Q : ℕ) [NeZero Q] (h : D = -(Q : ℤ))
    (hobj : (X).X D = (X).X (-(Q : ℤ)))
    (hE : termEntries D = Q) (c : Fin (termEntries D) → H) :
    (eqToHom hobj).hom
        ((termIso k H D).inv.hom (MonoidAlgebra.single c (1 : k)))
      = (mixedDomainIso k H Q).inv.hom
          (MonoidAlgebra.single (fun i => c (finCongr hE.symm i)) (1 : k)) := by
  subst h
  rw [Subsingleton.elim hobj rfl]
  simp only [eqToHom_refl]
  rw [show (𝟙 ((X).X (-(Q : ℤ)))).hom = Representation.IntertwiningMap.id _ from rfl,
    Representation.IntertwiningMap.id_apply]
  simp only [mixedDomainIso, Iso.trans_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, eqToIso.inv]
  congr 1
  have hre := eqToHom_ofMulAction_single (k := k) (H := H)
    (a := Q) (b := termEntries (-(Q : ℤ))) hE.symm
    (fun i => c (finCongr hE.symm i))
  rw [hre]
  congr 1

/-- **Degree bookkeeping** `termEntries (p+q+1) = (-(p+1)-1).toNat + (-q-1).toNat + 2`
for `p ≤ -2`, `q ≤ -2`. -/
lemma termEntries_neg_split (p q : ℤ) (hp : p ≤ -2) (hq : q ≤ -2) :
    termEntries (p + q + 1)
      = (-(p + 1) - 1).toNat + (-q - 1).toNat + 2 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, p + q + 1 = Int.negSucc j :=
    ⟨(-(p + q) - 2).toNat, by omega⟩
  rw [hj, termEntries_negSucc]
  omega

omit [Finite H] [DecidableEq H] in
/-- **A leading degree-cast absorbs into the `reindexDiag` domain transport.**
Composing an `eqToHom` object cast `X_{A''} ≅ X_{A'}` before
`reindexDiag … (A' = A)` is the same `reindexDiag` with the merged domain
equality `A'' = A`.  `hobj` is an explicit argument so `rw` unifies it against
the ambient `eqToHom`. -/
lemma eqToHom_comp_reindexDiag {A A' A'' B B' C C' : ℤ}
    (hobj : (X).X A'' = (X).X A') (hA : A' = A) (hB : B = B') (hC : C = C')
    (hA' : A'' = A) (f : (X).X A ⟶ (X).X B ⊗ (X).X C) :
    eqToHom hobj ≫ reindexDiag k H hA hB hC f = reindexDiag k H hA' hB hC f := by
  simp only [reindexDiag, ← Category.assoc, eqToHom_trans]

/-- **`reindexDiag`-transport of the `φneg` front-leg composite (`∂ ⊗ 1`).**

Front-factor analogue of `reindexDiag_φneg_comp_oneTensorD_termIso_inv_single`.
General degree-frame transport: `reindexDiag … (φneg a' b) ≫ (X.d B' Bd' ⊗ 𝟙)`,
evaluated on a domain basis single (`c : Fin (termEntries A') → H`, transported
through `termIso`), expands into the explicit tensor-single co-face insertion
`pos`/`τ`-sum produced by `φneg_comp_dTensorOne_termIso_inv_single` (front block),
transported through the two codomain factor `eqToHom`s.  `subst`s the four
reindexing equalities, collapses via `reindexDiag_rfl`, then rewrites by the `ℕ`-frame
composite at its `termEntries` spelling.

blueprint.tex `cup:tate` (proof, negative degree formula, interior RHS front). -/
lemma reindexDiag_φneg_comp_dTensorOne_termIso_inv_single (a' b : ℕ)
    (A' B' Bd' C' : ℤ) (hA : A' = -(↑(a' + b + 2) : ℤ)) (hB : -(↑(a' + 1) : ℤ) = B')
    (hBd : -(↑(a' + 2) : ℤ) = Bd') (hC : -(↑(b + 1) : ℤ) = C')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (φneg k H a' b)
        ≫ MonoidalCategory.tensorHom ((X).d B' Bd') (𝟙 ((X).X C'))).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (X).X hBd))
            (eqToHom (congrArg (X).X hC))).hom
          (((termIso k H (Int.negSucc (a' + 1))).inv.hom
                (∑ pos : Fin (a' + 2), ∑ τ : H,
                  MonoidAlgebra.single
                    (Fin.insertNth pos τ
                      (negSplitFun a' b
                          (fun i => c (finCongr
                            (show a' + b + 2 = termEntries A' by rw [hA]; rfl) i))).1)
                    ((1 : k) * (-1 : k) ^ (pos : ℕ))))
              ⊗ₜ[k] ((termIso k H (Int.negSucc b)).inv.hom
                (MonoidAlgebra.single
                  (negSplitFun a' b
                      (fun i => c (finCongr
                        (show a' + b + 2 = termEntries A' by rw [hA]; rfl) i))).2
                  (1 : k)))) := by
  subst hA hB hBd hC
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, reindexDiag_rfl]
  simp only [eqToHom_refl, MonoidalCategory.id_tensorHom_id, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]
  rw [φneg_comp_dTensorOne_termIso_inv_single_of_termEntries k a' b]

/-- **Integer-frame RHS front-leg bridge for the fully-negative interior case.**

In the interior case `p ≤ -2, q ≤ -2` of `diagonalφ_chain_neg`
(`CFT/Cup/Diagonal.lean`), after reduction to a domain basis single, the front
(`d ⊗ 1`) RHS leg is `X.d (p+1) p ⊗ 𝟙 X_q` applied to `reindexDiag (φneg …)`
applied to the leading chain `eqToHom` degree cast, applied to
`(termIso (p+q+1)).inv.hom (single c 1)`.  This bridges that integer-frame leg to
the ℕ/`Int.negSucc`-frame composite `φneg_comp_dTensorOne_termIso_inv_single`
(front block a co-face insertion `pos`/`τ`-sum, back block unchanged).

Proof strategy (front-factor mirror of `diagonalφ_neg_rhs_back_single`): invoke
the general degree-frame transport `reindexDiag_φneg_comp_dTensorOne_termIso_inv_single`,
absorb the leading domain degree-cast into `reindexDiag` at the morphism level via
`eqToHom_comp_reindexDiag`, then apply both sides at the domain basis single; the
remaining `finCongr`/`eqToHom` residues are defeq (proof irrelevance).

blueprint.tex `cup:tate` (proof, negative degree formula, interior RHS front). -/
theorem diagonalφ_neg_rhs_front_single (p q : ℤ) (hp : p ≤ -2) (hq : q ≤ -2)
    (c : Fin (termEntries (p + q + 1)) → H) :
    (MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))).hom
      ((reindexDiag k H (by omega) (by omega) (by omega)
          (φneg k H (-(p + 1) - 1).toNat (-q - 1).toNat)).hom
        ((eqToHom (show (X).X (p + q + 1) = (X).X ((p + 1) + q) by
              congr 1; ring)).hom
          ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (Int.negSucc ((-(p + 1) - 1).toNat + 1)) = (X).X p by
                congr 1; omega))
            (eqToHom (show (X).X (Int.negSucc (-q - 1).toNat) = (X).X q by
                congr 1; omega))).hom
          (((termIso k H (Int.negSucc ((-(p + 1) - 1).toNat + 1))).inv.hom
              (∑ pos : Fin ((-(p + 1) - 1).toNat + 2), ∑ τ : H,
                MonoidAlgebra.single
                  (Fin.insertNth pos τ
                    (negSplitFun (-(p + 1) - 1).toNat (-q - 1).toNat
                      (c ∘ finCongr (termEntries_neg_split p q hp hq).symm)).1)
                  ((1 : k) * (-1 : k) ^ (pos : ℕ))))
            ⊗ₜ[k] ((termIso k H (Int.negSucc (-q - 1).toNat)).inv.hom
              (MonoidAlgebra.single
                (negSplitFun (-(p + 1) - 1).toNat (-q - 1).toNat
                  (c ∘ finCongr (termEntries_neg_split p q hp hq).symm)).2 (1 : k)))) := by
  -- The transport bridge on the leading-`eqToHom`-free composite (front factor).
  have key := reindexDiag_φneg_comp_dTensorOne_termIso_inv_single k
      (-(p + 1) - 1).toNat ((-q - 1).toNat) (p + q + 1) (p + 1) p q
      (by omega) (by omega) (by omega) (by omega) c
  -- Absorb the leading degree-cast into `reindexDiag`, at the morphism level.
  have hmor := congrArg
    (· ≫ MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q)))
    (eqToHom_comp_reindexDiag k
      (hobj := show (X).X (p + q + 1) = (X).X ((p + 1) + q) by
        rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring])
      (hA := by omega) (hB := by omega) (hC := by omega)
      (hA' := show (p + q + 1 : ℤ)
          = -(↑((-(p + 1) - 1).toNat + ((-q - 1).toNat) + 2) : ℤ) by omega)
      (f := φneg k H (-(p + 1) - 1).toNat ((-q - 1).toNat)))
  exact (congrArg (fun mor => (Rep.Hom.hom mor)
      ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))) hmor).trans key

omit [Finite H] [DecidableEq H] in
/-- **Transport square for `d ⊗ 𝟙` in the identity (second) tensor factor.**
Moving the identity object along a degree equality `b' = b` and conjugating the
composite by the corresponding `eqToHom` leaves the `d ⊗ 𝟙` operator unchanged up
to `HEq`.  Proved by `subst` on the degree equality (so both the transport and
the object degree collapse), reducing to reflexivity. -/
lemma dTensorId_transport_heq {A A₂ : Rep k H} (D : A ⟶ A₂) {b b' : ℤ} (hbb : b' = b)
    (z : (A ⊗ (X).X b' : Rep k H)) :
    (eqToHom (show (A ⊗ (X).X b' : Rep k H) = (A ⊗ (X).X b) by rw [hbb])
          ≫ MonoidalCategory.tensorHom D (𝟙 ((X).X b))).hom z
      ≍ (MonoidalCategory.tensorHom D (𝟙 ((X).X b'))).hom z := by
  subst hbb
  simp

/-- **Interior `posNeg` RHS leg 1 (`d⊗1`, positive-face neighbour, no sign) on a
single basis tuple (case-D transport bridge).**

In the strict-negative interior regime `0 ≤ p`, `q ≤ -1`, `p + q ≤ -2`, the
first RHS neighbour leg of the case-D goal of `diagonalφ_chain_posNeg` — the
`(p+1,q)` positive-face composite
`(X.d (p+1) p ⊗ 𝟙) ∘ reindexDiag (phiPosNeg (p+1).toNat (-(p+1+q)).toNat) ∘ eqToHom`
— evaluated on a domain basis single `single c 1` transported through `termIso`,
expands into the explicit `τ`-sum produced by
`phiPosNeg_comp_dTensorOne_mixedIso_inv_single` (at `(p.toNat, (-(p+1+q)).toNat)`),
still wrapped by the trailing codomain transports
`tensorHom (eqToHom …) (eqToHom …)` (`X_{↑p.toNat} → X_p`,
`X_{-↑(p.toNat+1)-↑(-(p+1+q)).toNat} → X_q`), which the combinatorial task
`cup-12-1-2-4-4-2` absorbs.

The domain-transport reconciliation fuses the chain `eqToHom` with the leading
`reindexDiag` `eqToHom` into a single `X_{p+q+1} → X_{-↑Q1}` transport, rewritten
by `eqToHom_termIso_inv_single` into the `mixedDomainIso` frame; the outer tensor
legs are then fused past the differential (`tensorHom_comp_tensorHom` + a
differential domain cast) so the composite matches the frame of
`phiPosNeg_comp_dTensorOne_mixedIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg interior RHS leg 1). -/
-- Proof length (PORT_STANDARD rule 7, ~45 lines): necessary — the statement is a degree-frame
-- transport, and the proof is the three transport steps it needs (fuse the domain `eqToHom`s into
-- the `mixedDomainIso` frame, apply the ℕ-frame kernel `key`, peel the two codomain `eqToHom`
-- wrappers by `HEq`).  Extracted: `tensorHom_eqToHom_eqToHom` (was a local `have`, shared with
-- `phiPosNeg_caseD_rhs2_bridge`) and `dTensorId_transport_heq`.  Not circular: `key` is the
-- ℕ-frame lemma proved earlier.  The remaining length is the `hdom` frame statement, which is
-- specific to this degree frame; the construction to fix would be `reindexDiag`'s `eqToHom`
-- frames, which the sibling bridges share.
theorem phiPosNeg_caseD_rhs1_bridge (p q : ℤ) (hp : 0 ≤ p) (hs2 : p + q ≤ -2)
    [NeZero (-(p + 1 + q)).toNat]
    (hE : termEntries (p + q + 1) = (-(p + 1 + q)).toNat)
    (c : Fin (termEntries (p + q + 1)) → H) :
    (MonoidalCategory.tensorHom ((X).d (p + 1) p) (𝟙 ((X).X q))).hom
        ((reindexDiag k H (by omega) (by omega) (by omega)
            (phiPosNeg k H (p + 1).toNat (-(p + 1 + q)).toNat)).hom
          ((eqToHom (show (X).X (p + q + 1) = (X).X (p + 1 + q) by congr 1; omega)).hom
            ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X ((p.toNat : ℤ)) = (X).X p by congr 1; omega))
            (eqToHom (show (X).X (-(((p.toNat + 1 : ℕ)) : ℤ) - (((-(p + 1 + q)).toNat : ℕ) : ℤ))
                        = (X).X q by congr 1; omega))).hom
          (∑ t : Fin (p.toNat + 1) → H,
            ((termIso k H (p.toNat : ℤ)).inv.hom
                (Finset.univ.sum fun i : Fin (p.toNat + 1 + 1) =>
                  MonoidAlgebra.single
                    (Fin.cons ((fun j => c (finCongr hE.symm j)) 0) t ∘ i.succAbove)
                    ((1 : k) * (-1 : k) ^ (i : ℕ))))
              ⊗ₜ[k] ((mixedNegIso k H (p.toNat + 1) (-(p + 1 + q)).toNat).inv.hom
                (MonoidAlgebra.single
                  (Fin.append (fun j => t j.rev) (fun j => c (finCongr hE.symm j))) (1 : k)))) := by
  -- Write `p = ↑P` so all `Int.toNat` degree casts reduce definitionally; every
  -- `reindexDiag`/transport `eqToHom` is then between definitionally-equal objects.
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = (P : ℤ) := ⟨p.toNat, by omega⟩
  -- Normalise the two `Int.toNat` degree casts to their `ℕ` values so that every
  -- object degree is written in the same frame as `key`.
  simp only [Int.toNat_natCast]
  -- Unfold `reindexDiag`, distribute the composites down to the `phiPosNeg` core.
  rw [reindexDiag]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  -- Fuse the two inner domain `eqToHom`s (chain transport + reindexDiag leading)
  -- and bridge into the `mixedDomainIso` frame.
  have hdom :
      (eqToHom (show (X).X ((P : ℤ) + 1 + q) = (X).X (-((-((P : ℤ) + 1 + q)).toNat : ℤ))
          by congr 1; omega)).hom
          ((eqToHom (show (X).X ((P : ℤ) + q + 1) = (X).X ((P : ℤ) + 1 + q) by congr 1; omega)).hom
            ((termIso k H ((P : ℤ) + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k))))
        = (mixedDomainIso k H (-((P : ℤ) + 1 + q)).toNat).inv.hom
            (MonoidAlgebra.single (fun j => c (finCongr hE.symm j)) (1 : k)) := by
    rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, eqToHom_trans]
    exact eqToHom_termIso_inv_single k ((P : ℤ) + q + 1) (-((P : ℤ) + 1 + q)).toNat (by omega)
      _ hE c
  rw [hdom]
  -- Remaining: peel the two `tensorHom (eqToHom _) (eqToHom _)` transport wrappers
  -- (each an `eqToHom` between definitionally-equal objects, hence the identity up
  -- to `tensor_id`) and reduce to `key`, the composite-expansion lemma.  The goal
  -- is definitionally `key` modulo these wrappers; the mechanical peel is deferred.
  have key := phiPosNeg_comp_dTensorOne_mixedIso_inv_single k P (-((P : ℤ) + 1 + q)).toNat
        (fun j => c (finCongr hE.symm j))
  -- The two `tensorHom (eqToHom) (eqToHom)` transport wrappers act as the identity
  -- up to `HEq` (their factors are `eqToHom`s between definitionally-equal objects,
  -- so their tensor is a single `eqToHom` by `tensorHom_eqToHom_eqToHom`, hence
  -- `hom_eqToHom_apply`).
  -- Chain: LHS `≅` (D'⊗𝟙).hom W `= (key)` τ-sum `≅` RHS, then `eq_of_heq`.
  apply eq_of_heq
  refine HEq.trans ?_ (HEq.trans (heq_of_eq key) ?_)
  · -- LHS transport square (`HEq`): `(eqToHom wrapper₁ ≡≫ (X.d⊗𝟙)) ≅ (X.d'⊗𝟙')`
    -- applied to the (defeq) domain single.  Merge `wrapper₁` to a single `eqToHom`
    -- (`tensorHom_eqToHom_eqToHom`) and fold it into the operator via `comp_apply`; what
    -- remains is a
    -- pure degree-transport `HEq` between the two `X.d ⊗ 𝟙` operators (their
    -- identity factors carry the real degree identity `-↑(P+1) - ↑Q₁ = q`, `hs2`).
    rw [tensorHom_eqToHom_eqToHom, ← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp]
    have hbb : (-(((P + 1 : ℕ) : ℤ)) - (((-((P : ℤ) + 1 + q)).toNat : ℕ) : ℤ)) = q := by
      omega
    exact dTensorId_transport_heq k _ hbb _
  · -- RHS transport wrapper `wrapper₂` (`= eqToHom` by `tensorHom_eqToHom_eqToHom`) peels to the
    -- identity on the τ-sum (`hom_eqToHom_apply`, defeq objects).
    apply HEq.symm
    rw [tensorHom_eqToHom_eqToHom]
    exact TateCohomology.hom_eqToHom_apply _ _

/-- **`reindexDiag`-transport of the `φneg` back-leg composite (`1 ⊗ ∂`).**

General degree-frame transport: `reindexDiag … (φneg a b) ≫ (𝟙 ⊗ X.d C' Cd')`,
evaluated on a domain basis single (`c : Fin (termEntries A') → H`, transported
through `termIso`), expands into the explicit tensor-single `τ`-sum produced by
`φneg_comp_oneTensorD_termIso_inv_single`, transported through the two codomain
factor `eqToHom`s.  `subst`s the four reindexing equalities, collapses via
`reindexDiag_rfl`, then rewrites by the `ℕ`-frame composite (at its `termEntries`
spelling); the ℕ-frame analogue of
`reindexDiag_phiNegPos_comp_oneTensorD_termIso_inv_single`.

blueprint.tex `cup:tate` (proof, negative degree formula, interior RHS back). -/
lemma reindexDiag_φneg_comp_oneTensorD_termIso_inv_single (a b : ℕ)
    (A' B' C' Cd' : ℤ) (hA : A' = -(↑(a + b + 2) : ℤ)) (hB : -(↑(a + 1) : ℤ) = B')
    (hC : -(↑(b + 1) : ℤ) = C') (hCd : -(↑(b + 2) : ℤ) = Cd')
    (c : Fin (termEntries A') → H) :
    (reindexDiag k H hA hB hC (φneg k H a b)
        ≫ MonoidalCategory.tensorHom (𝟙 ((X).X B')) ((X).d C' Cd')).hom
        ((termIso k H A').inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom (eqToHom (congrArg (X).X hB))
            (eqToHom (congrArg (X).X hCd))).hom
          (((termIso k H (Int.negSucc a)).inv.hom
                (MonoidAlgebra.single
                  (negSplitFun a b
                      (fun i => c (finCongr
                        (show a + b + 2 = termEntries A' by rw [hA]; rfl) i))).1
                  (1 : k)))
              ⊗ₜ[k] ((termIso k H (Int.negSucc (b + 1))).inv.hom
                (∑ pos : Fin (b + 2), ∑ τ : H,
                  MonoidAlgebra.single
                    (Fin.insertNth pos τ
                      (negSplitFun a b
                          (fun i => c (finCongr
                            (show a + b + 2 = termEntries A' by rw [hA]; rfl) i))).2)
                    ((1 : k) * (-1 : k) ^ (pos : ℕ))))) := by
  subst hA hB hC hCd
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, reindexDiag_rfl]
  simp only [eqToHom_refl, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]
  rw [φneg_comp_oneTensorD_termIso_inv_single_of_termEntries k a b]

/-- **Interior `φneg` RHS back-leg bridge (case D, `1 ⊗ ∂`).**

In the fully-negative interior regime `p ≤ -2, q ≤ -2` the back neighbour leg of
`diagonalφ_chain_neg`

  `(Int.negOnePow p) • ((eqToHom _ ≫ reindexDiag … (φneg (-p-1).toNat (-(q+1)-1).toNat))
      ≫ (𝟙 X_p ⊗ X.d (q+1) q))`

evaluated on a domain basis single `single c 1` (`c : Fin (termEntries (p+q+1)) → H`,
transported through `termIso`) expands into the `Int.negOnePow p`-scaled explicit
tensor-single `τ`-sum produced by `φneg_comp_oneTensorD_termIso_inv_single` (front
block unchanged, back block the co-face insertion sum), wrapped by the residual
`reindexDiag` codomain `eqToHom` transports `X_{negSucc a} → X_p`,
`X_{negSucc (b'+1)} → X_q`.

Integer-frame analogue of `φneg_comp_oneTensorD_termIso_inv_single`, mirroring the
`posNeg` transport bridges (`diagonalφ_posNeg_lhs_single`): `subst` the two
`negSucc` witnesses `p = negSucc (A+1)`, `q = negSucc (B+1)` (so every dependent
degree position — the `φneg` indices, the differential frames, the `eqToHom`
degree-casts, and the `reindexDiag` transports — reduces to its `negSucc`/`ℕ`
form definitionally), push the morphism-level `Int.negOnePow p •` onto the
argument (`Action.zsmul_hom` + `Representation.IntertwiningMap.smul_apply`),
collapse `reindexDiag`, rewrite by the `ℕ`-frame composite, and `rfl`.

blueprint.tex `cup:tate` (proof, negative degree formula, interior RHS back). -/
theorem diagonalφ_neg_rhs_back_single (p q : ℤ) (hp : p ≤ -2) (hq : q ≤ -2)
    (c : Fin (termEntries (p + q + 1)) → H) :
    (Int.negOnePow p : ℤ) •
      ((eqToHom (show (X).X (p + q + 1) = (X).X (p + (q + 1)) by
            rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring])
          ≫ reindexDiag k H (by omega) (by omega) (by omega)
              (φneg k H (-p - 1).toNat (-(q + 1) - 1).toNat))
        ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)).hom
        ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = (Int.negOnePow p : ℤ) •
          (MonoidalCategory.tensorHom
              (eqToHom (show (X).X (Int.negSucc (-p - 1).toNat) = (X).X p by
                congr 1; omega))
              (eqToHom (show (X).X (Int.negSucc ((-(q + 1) - 1).toNat + 1)) = (X).X q by
                congr 1; omega))).hom
            (((termIso k H (Int.negSucc (-p - 1).toNat)).inv.hom
                  (MonoidAlgebra.single
                    (negSplitFun (-p - 1).toNat (-(q + 1) - 1).toNat
                        (fun i => c (finCongr
                          (show (-p - 1).toNat + (-(q + 1) - 1).toNat + 2
                              = termEntries (p + q + 1) by
                            obtain ⟨n, hn⟩ : ∃ n : ℕ, p + q + 1 = Int.negSucc n :=
                              ⟨(-(p + q + 1)).toNat - 1, by omega⟩
                            rw [hn, termEntries_negSucc]; omega) i))).1
                    (1 : k)))
                ⊗ₜ[k] ((termIso k H (Int.negSucc ((-(q + 1) - 1).toNat + 1))).inv.hom
                  (∑ pos : Fin ((-(q + 1) - 1).toNat + 2), ∑ τ : H,
                    MonoidAlgebra.single
                      (Fin.insertNth pos τ
                        (negSplitFun (-p - 1).toNat (-(q + 1) - 1).toNat
                            (fun i => c (finCongr
                              (show (-p - 1).toNat + (-(q + 1) - 1).toNat + 2
                                  = termEntries (p + q + 1) by
                                obtain ⟨n, hn⟩ : ∃ n : ℕ, p + q + 1 = Int.negSucc n :=
                                  ⟨(-(p + q + 1)).toNat - 1, by omega⟩
                                rw [hn, termEntries_negSucc]; omega) i))).2)
                      ((1 : k) * (-1 : k) ^ (pos : ℕ))))) := by
  -- The transport bridge on the leading-`eqToHom`-free composite.
  have key := reindexDiag_φneg_comp_oneTensorD_termIso_inv_single k (-p - 1).toNat
      ((-(q + 1) - 1).toNat) (p + q + 1) p (q + 1) q (by omega) (by omega) (by omega)
      (by omega) c
  -- Absorb the leading degree-cast into `reindexDiag`, at the morphism level
  -- (avoids reconstructing the goal motive, which stalls on `termEntries` at
  -- `instances` transparency).
  have hmor := congrArg
    (· ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q))
    (eqToHom_comp_reindexDiag k
      (hobj := show (X).X (p + q + 1) = (X).X (p + (q + 1)) by
        rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring])
      (hA := by omega) (hB := by omega) (hC := by omega)
      (hA' := show (p + q + 1 : ℤ)
          = -(↑((-p - 1).toNat + ((-(q + 1) - 1).toNat) + 2) : ℤ) by omega)
      (f := φneg k H (-p - 1).toNat ((-(q + 1) - 1).toNat)))
  -- Push the morphism-level `Int.negOnePow p •`, absorb the cast, apply the bridge.
  exact congrArg (fun z => (Int.negOnePow p : ℤ) • z)
    ((congrArg (fun mor => (Rep.Hom.hom mor)
        ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))) hmor).trans key)

/-- `φneg_comp_dcomp_negSucc_single` with the differential's target written
`-(↑(a + b + 2))` (the frame `φneg_comp_dcomp_negInt_single` reaches after `rw`). -/
theorem φneg_comp_dcomp_negSucc_single' (a b : ℕ) (τ : Fin (a + b + 1) → H) :
    (φneg k H a b).hom
        (((X).d (Int.negSucc (a + b)) (-(↑(a + b + 2) : ℤ))).hom
          ((termIso k H (Int.negSucc (a + b))).inv.hom (MonoidAlgebra.single τ (1 : k))))
      = ∑ pos : Fin (a + b + 2), ∑ t : H,
          (-1 : k) ^ (pos : ℕ) •
            (((termIso k H (-(↑(a + 1) : ℤ))).inv.hom
                (MonoidAlgebra.single (negSplitFun a b (Fin.insertNth pos t τ)).1 (1 : k)))
              ⊗ₜ[k] ((termIso k H (-(↑(b + 1) : ℤ))).inv.hom
                (MonoidAlgebra.single (negSplitFun a b (Fin.insertNth pos t τ)).2 (1 : k)))) :=
  φneg_comp_dcomp_negSucc_single k a b τ

/-- **Integer-frame LHS composite `X.d (i+1) i ≫ φneg a b` on a basis single.**

The fully-negative interior analogue of `phiPosNeg_comp_dcomp_negInt_single`.
For a degree `i = -(a+b+2)` (`≤ -2`), pre-composing `φneg a b`
(`= φ_{-(a+1),-(b+1)}`) with the negative-half differential `X.d (i+1) i` on its
domain (bridged by the `eqToHom : X_i → X_{-(a+b+2)}` degree cast that identifies
`X_i` with `φneg`'s domain) evaluates, on a domain basis single `single c 1`
(`c : Fin (termEntries (i+1)) → H`, transported through `termIso`), as the
alternating co-face insertion `t`-sum of `φneg_comp_dcomp_negSucc_single`.

This is the integer-index spelling of `φneg_comp_dcomp_negSucc_single`, obtained
by `subst`-ing the witness `i = -(a+b+2)` so that `X.d`, `termIso`, `φneg` and the
bridging `eqToHom` all collapse to their `negSucc`/`ℕ` forms *definitionally*.
It is the reusable inner kernel of the interior-negative LHS bridge
`diagonalφ_neg_lhs_single`.

blueprint.tex `cup:tate` (proof, negative degree formula, interior LHS). -/
theorem φneg_comp_dcomp_negInt_single (a b : ℕ) (i : ℤ)
    (hi : i = -(↑(a + b + 2) : ℤ)) (c : Fin (termEntries (i + 1)) → H) :
    (φneg k H a b).hom
        ((eqToHom (congrArg (X).X hi)).hom
          (((X).d (i + 1) i).hom
            ((termIso k H (i + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))))
      = ∑ pos : Fin (termEntries (i + 1) + 1), ∑ t : H,
          (-1 : k) ^ (pos : ℕ) •
            (((termIso k H (-(↑(a + 1) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (negSplitFun a b
                    (fun x => (Fin.insertNth pos t c :
                        Fin (termEntries (i + 1) + 1) → H)
                      (finCongr (show termEntries (i + 1) + 1 = a + b + 2 by
                          rw [termEntries_add_one_eq i (by omega)]; omega).symm x))).1
                    (1 : k)))
              ⊗ₜ[k] ((termIso k H (-(↑(b + 1) : ℤ))).inv.hom
                (MonoidAlgebra.single
                  (negSplitFun a b
                    (fun x => (Fin.insertNth pos t c :
                        Fin (termEntries (i + 1) + 1) → H)
                      (finCongr (show termEntries (i + 1) + 1 = a + b + 2 by
                          rw [termEntries_add_one_eq i (by omega)]; omega).symm x))).2
                    (1 : k)))) := by
  subst hi
  -- `i = -(a+b+2)`: the bridging `eqToHom` is now the identity; rewrite the domain degree
  -- `i + 1 = negSucc (a+b)` (dependent proofs generalised first so `rw` can move them), so
  -- the goal is the `negSucc` kernel `φneg_comp_dcomp_negSucc_single'` up to the identity
  -- `finCongr`s.
  simp only [eqToHom_refl, Rep.hom_id, Representation.IntertwiningMap.id_apply]
  generalize_proofs h₁ h₂
  revert h₁ h₂ c
  rw [show -(↑(a + b + 2) : ℤ) + 1 = Int.negSucc (a + b) by omega]
  intro c _ _
  rw [φneg_comp_dcomp_negSucc_single' k a b c]
  simp only [finCongr_refl, Equiv.refl_apply]
  rfl

/-- **Interior `neg` LHS on a single basis tuple.**

In the fully-negative interior regime `p ≤ -2`, `q ≤ -2`, the left-hand side of
the interior case of `diagonalφ_chain_neg`

  `X.d (p+q+1) (p+q) ≫ reindexDiag (φneg k H (-p-1).toNat (-q-1).toNat)`

evaluated on a domain basis single `single c 1` (`c : Fin (termEntries (p+q+1)) → H`,
transported through `termIso`) expands into the explicit `t`-sum produced by
`φneg_comp_dcomp_negSucc_single`, still wrapped by the trailing `reindexDiag`
tensor transports `tensorHom (eqToHom …) (eqToHom …)` (output degree bookkeeping
`-(↑(-p-1).toNat + 1) = p`, `-(↑(-q-1).toNat + 1) = q`, both `omega`).

The crux transport reconciliation is factored into the reusable integer-frame
kernel `φneg_comp_dcomp_negInt_single`.  Here we only unfold `reindexDiag` and
rewrite the inner `φneg ∘ eqToHom ∘ X.d ∘ termIso.inv` on the single by that
kernel; the trailing `reindexDiag` codomain `eqToHom`s survive as the explicit
output transports that the combinatorial assembly task absorbs.

This is the φneg analogue of `diagonalφ_posNeg_lhs_single`.

blueprint.tex `cup:tate` (proof, negative degree formula, interior LHS). -/
theorem diagonalφ_neg_lhs_single (p q : ℤ) (hp : p ≤ -2) (hq : q ≤ -2)
    (c : Fin (termEntries (p + q + 1)) → H) :
    ((X).d (p + q + 1) (p + q) ≫
        reindexDiag k H (by omega) (by omega) (by omega)
          (φneg k H (-p - 1).toNat (-q - 1).toNat)).hom
      ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = (MonoidalCategory.tensorHom
            (eqToHom (show (X).X (-(↑((-p - 1).toNat + 1) : ℤ)) = (X).X p by
              congr 1; omega))
            (eqToHom (show (X).X (-(↑((-q - 1).toNat + 1) : ℤ)) = (X).X q by
              congr 1; omega))).hom
          (∑ pos : Fin (termEntries (p + q + 1) + 1), ∑ t : H,
            (-1 : k) ^ (pos : ℕ) •
              (((termIso k H (-(↑((-p - 1).toNat + 1) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (negSplitFun (-p - 1).toNat (-q - 1).toNat
                      (fun x => (Fin.insertNth pos t c :
                          Fin (termEntries (p + q + 1) + 1) → H)
                        (finCongr (show termEntries (p + q + 1) + 1
                            = (-p - 1).toNat + (-q - 1).toNat + 2 by
                          rw [termEntries_add_one_eq (p + q) (by omega)]; omega).symm
                          x))).1
                      (1 : k)))
                ⊗ₜ[k] ((termIso k H (-(↑((-q - 1).toNat + 1) : ℤ))).inv.hom
                  (MonoidAlgebra.single
                    (negSplitFun (-p - 1).toNat (-q - 1).toNat
                      (fun x => (Fin.insertNth pos t c :
                          Fin (termEntries (p + q + 1) + 1) → H)
                        (finCongr (show termEntries (p + q + 1) + 1
                            = (-p - 1).toNat + (-q - 1).toNat + 2 by
                          rw [termEntries_add_one_eq (p + q) (by omega)]; omega).symm
                          x))).2
                      (1 : k))))) := by
  -- Unfold the composite and `reindexDiag`, exposing the leading domain `eqToHom`
  -- and the trailing `tensorHom (eqToHom) (eqToHom)` codomain transports.
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, reindexDiag]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.hom_tensorHom]
  -- The inner `φneg ∘ eqToHom ∘ X.d ∘ termIso.inv` on the single is exactly the
  -- integer-frame kernel; the trailing tensor transports then coincide on both
  -- sides (proof-irrelevant `eqToHom`s between the same objects).
  rw [φneg_comp_dcomp_negInt_single k (-p - 1).toNat (-q - 1).toNat (p + q) (by omega) c]

/-- **Interior `posNeg` RHS leg 2 (`1⊗d`, co-face neighbour, `negOnePow` sign) on a
single basis tuple (case-D transport bridge).**

In the strict-negative interior regime `0 ≤ p`, `q ≤ -1`, `p + q ≤ -2`, the
second RHS neighbour leg of the case-D goal of `diagonalφ_chain_posNeg` — the
`(p,q+1)` co-face composite
`↑p.negOnePow • ((eqToHom ≫ reindexDiag (phiPosNeg p.toNat (-(p+(q+1))).toNat))
  ≫ (𝟙 ⊗ X.d (q+1) q))`
— evaluated on a domain basis single `single c 1` transported through `termIso`,
expands into the `↑p.negOnePow`-scaled explicit `τ`-sum produced by
`phiPosNeg_comp_oneTensorD_mixedIso_inv_single` (at `(p.toNat, (-(p+(q+1))).toNat)`),
still wrapped by the trailing codomain transports
`tensorHom (eqToHom …) (eqToHom …)` (`X_{↑p.toNat} → X_p`,
`X_{-↑p.toNat - ↑((-(p+(q+1))).toNat + 1)} → X_q`), which the combinatorial task
`cup-12-1-2-4-4-2` absorbs.

The morphism-level `↑p.negOnePow •` is pushed onto the argument
(`Rep.zsmul_hom` + `Representation.IntertwiningMap.coe_zsmul` + `Pi.smul_apply`)
and factored out (`congrArg`); the unsigned core then mirrors
`phiPosNeg_caseD_rhs1_bridge`: the domain `eqToHom`s fuse via
`eqToHom_termIso_inv_single` into the `mixedDomainIso` frame, and the outer
co-face leg `(eqToHom ⊗ eqToHom) ≫ (𝟙 ⊗ X.d (q+1) q)` is fused past the
differential (`tensorHom_comp_tensorHom` + a differential domain/codomain cast) to
match the frame of `phiPosNeg_comp_oneTensorD_mixedIso_inv_single`.

blueprint.tex `cup:tate` (proof, mixed degree formula, posNeg interior RHS leg 2). -/
-- Proof length (PORT_STANDARD rule 7, ~50 lines): necessary — as for
-- `phiPosNeg_caseD_rhs1_bridge`, three transport steps (domain frame `hdom`, ℕ-frame kernel `key`,
-- codomain legs fused past the differential `hmor`); most lines are the frame statements of `hdom`,
-- `hdcast`, `hmor`, which are specific to this degree frame.  Extracted:
-- `d_eq_eqToHom_comp_d_comp_eqToHom` (was a local `have`, shared with `mixedNegIso_conj_d_single`).
-- Not circular: `key` is the ℕ-frame lemma proved earlier.
theorem phiPosNeg_caseD_rhs2_bridge (p q : ℤ) (hp : 0 ≤ p) (hs2 : p + q ≤ -2)
    [NeZero (-(p + (q + 1))).toNat]
    (hE : termEntries (p + q + 1) = (-(p + (q + 1))).toNat)
    (c : Fin (termEntries (p + q + 1)) → H) :
    ((Int.negOnePow p : ℤ) •
      ((eqToHom (show (X).X (p + q + 1) = (X).X (p + (q + 1)) by congr 1; omega)
          ≫ reindexDiag k H (by omega) (by omega) (by omega)
              (phiPosNeg k H p.toNat (-(p + (q + 1))).toNat))
        ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q))).hom
        ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k)))
      = (Int.negOnePow p : ℤ) •
          (MonoidalCategory.tensorHom
              (eqToHom (show (X).X ((p.toNat : ℤ)) = (X).X p by congr 1; omega))
              (eqToHom (show (X).X (-((p.toNat : ℤ)) - (((-(p + (q + 1))).toNat + 1 : ℕ) : ℤ))
                          = (X).X q by congr 1; omega))).hom
            (∑ t : Fin p.toNat → H,
              ((mixedPosIso k H p.toNat).inv.hom
                  (MonoidAlgebra.single
                    (Fin.cons ((fun j => c (finCongr hE.symm j)) 0) t) (1 : k)))
                ⊗ₜ[k] ((mixedNegIso k H p.toNat ((-(p + (q + 1))).toNat + 1)).inv.hom
                  (∑ pos : Fin (p.toNat + (-(p + (q + 1))).toNat + 1), ∑ τ : H,
                    MonoidAlgebra.single
                      (Fin.insertNth pos τ
                        (Fin.append (fun j => t j.rev) (fun j => c (finCongr hE.symm j))))
                      ((1 : k) * (-1 : k) ^ (pos : ℕ))))) := by
  -- Push the morphism-level `↑p.negOnePow •` onto the argument, then factor it out.
  rw [Rep.zsmul_hom, Representation.IntertwiningMap.coe_zsmul, Pi.smul_apply]
  refine congrArg (fun z => (Int.negOnePow p : ℤ) • z) ?_
  -- Unfold `reindexDiag`, distribute the composites down to the `phiPosNeg` core.
  -- (All degree casts stay in `p.toNat`/`(-(p+(q+1))).toNat` form, kept coherent.)
  rw [reindexDiag]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  -- Fuse the two inner domain `eqToHom`s (chain transport + reindexDiag leading)
  -- and bridge into the `mixedDomainIso` frame.
  have hdom :
      (eqToHom (show (X).X (p + (q + 1)) = (X).X (-((-(p + (q + 1))).toNat : ℤ))
          by congr 1; omega)).hom
          ((eqToHom (show (X).X (p + q + 1) = (X).X (p + (q + 1)) by congr 1; omega)).hom
            ((termIso k H (p + q + 1)).inv.hom (MonoidAlgebra.single c (1 : k))))
        = (mixedDomainIso k H (-(p + (q + 1))).toNat).inv.hom
            (MonoidAlgebra.single (fun j => c (finCongr hE.symm j)) (1 : k)) := by
    rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, eqToHom_trans]
    exact eqToHom_termIso_inv_single k (p + q + 1) (-(p + (q + 1))).toNat (by omega)
      _ hE c
  rw [hdom]
  -- The composite-expansion lemma at `(p.toNat, (-(p+(q+1))).toNat)`.
  have key := phiPosNeg_comp_oneTensorD_mixedIso_inv_single k p.toNat (-(p + (q + 1))).toNat
      (fun j => c (finCongr hE.symm j))
  rw [← key]
  -- The differential domain/codomain cast on the right (co-face) factor.
  have hdcast :
      eqToHom (show (X).X (-((p.toNat : ℤ)) - ((-(p + (q + 1))).toNat : ℤ)) = (X).X (q + 1)
          by congr 1; omega)
          ≫ (X).d (q + 1) q
        = (X).d (-((p.toNat : ℤ)) - ((-(p + (q + 1))).toNat : ℤ))
            (-((p.toNat : ℤ)) - (((-(p + (q + 1))).toNat + 1 : ℕ) : ℤ))
          ≫ eqToHom (show (X).X (-((p.toNat : ℤ)) - (((-(p + (q + 1))).toNat + 1 : ℕ) : ℤ))
              = (X).X q by congr 1; omega) := by
    rw [d_eq_eqToHom_comp_d_comp_eqToHom (X)
      (a' := -((p.toNat : ℤ)) - ((-(p + (q + 1))).toNat : ℤ))
      (b' := -((p.toNat : ℤ)) - (((-(p + (q + 1))).toNat + 1 : ℕ) : ℤ)) (by omega) (by omega)]
    simp
  -- Morphism-level identity of the two co-face composites (the outer tensor legs
  -- fused past the differential via `tensorHom_comp_tensorHom` and `hdcast`).
  have hmor :
      MonoidalCategory.tensorHom
          (eqToHom (show (X).X (p.toNat : ℤ) = (X).X p by congr 1; omega))
          (eqToHom (show (X).X (-((p.toNat : ℤ)) - ((-(p + (q + 1))).toNat : ℤ)) = (X).X (q + 1)
            by congr 1; omega))
        ≫ MonoidalCategory.tensorHom (𝟙 ((X).X p)) ((X).d (q + 1) q)
      = MonoidalCategory.tensorHom (𝟙 ((X).X (p.toNat : ℤ)))
            ((X).d (-((p.toNat : ℤ)) - ((-(p + (q + 1))).toNat : ℤ))
              (-((p.toNat : ℤ)) - (((-(p + (q + 1))).toNat + 1 : ℕ) : ℤ)))
        ≫ MonoidalCategory.tensorHom
            (eqToHom (show (X).X ((p.toNat : ℤ)) = (X).X p by congr 1; omega))
            (eqToHom (show (X).X (-((p.toNat : ℤ)) - (((-(p + (q + 1))).toNat + 1 : ℕ) : ℤ))
              = (X).X q by congr 1; omega)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, hdcast]
  -- Merge each side into a single category composite, apply `hmor`.
  rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp]
  conv_rhs => rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp]
  rw [hmor]

end groupCohomology
