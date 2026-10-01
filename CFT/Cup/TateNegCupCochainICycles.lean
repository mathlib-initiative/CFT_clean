/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.TateNegChainRepr
import CFT.Cup.TateCocycleICycles
import CFT.Cup.DiagonalChain

/-!
# Cochain-identity for the negative-degree `q = 0` Tate cup (piece (3a))

This file supplies piece **(3a)** of the δ-free, crux-free discharge of
`tateCup_explicit_pNeg_q0` (F1): the underlying degree-`0` cochain of the
chain-level cocycle cup `cyclesCup D φ (Int.negSucc n) (n+1) (za ⊗ₜ zb)` — with

* `za = tateNegClassHomCochainCycle A n x hx` (first-slot negative rep, …-4-1),
* `zb = tateCocycleClassHomCochainCycleGen B (n+1) y hy` (second-slot rep, …-4-2),

extracted via `(homCochainComplex C).iCycles (Int.negSucc n + (n+1))` — equals, as
a morphism `(X).X 0 ⟶ C` (after the degree cast `Int.negSucc n + (n+1) = 0`,
re-read as an inhomogeneous `0`-cochain), the image under `Phi C 0` of
`tateNegCupCochain A B C φ (n+1) 0 x (Psi B (n+1) y)`.

## Route

`cyclesCup` (`CochainDescent.lean`) is `liftCycles` of
`(iCycles ⊗ iCycles) ≫ cochainCupMap D φ p q`; so `iCycles` of the cocycle cup is
the cochain-level cup `cochainCup D φ p q` of the two underlying representatives
(`iCycles_cyclesCup_cochainCup`).  The two underlying representatives are computed
by the P1/P2 prerequisites `iCycles_tateNegClassHomCochainCycle` (…-4-3-1-1) and
`tateCocycleClassHomCochainCycleGen_iCycles` (…-4-3-1-2).  The remaining
combinatorial content — expanding the concrete diagonal `diagonalφ (Int.negSucc n)
(n+1)` (the `phiMinusPlus 0 (n+1)` branch, `diagonalφ_minusPlus`) and contracting
the double sum into the single `τ`-sum of `tateNegCupCochain` — is isolated in the
prerequisite `cochainCup_componentNeg_diagonalHomEquiv_eq` (…-4-3-1-3).

The concrete diagonal approximation `diagApprox` (`⟨diagonalφ, diagonalφ_chain,
diagonalφ_aug⟩`) is used — **not** `exists_diagonalApprox.some`, whose `.φ` is
opaque (`Classical.choice`) — so the branch-value lemmas apply.  Because
`tateCup_homologyπ_tmul` holds for *any* diagonal approximation, the final
assembly `…-4-4` must instantiate the same `diagApprox`.

blueprint.tex `cup:tate-explicit` (Prop. 2.14, case `p ≤ -2`, target degree `0`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` on the section variable instead — the same `Fintype.ofFinite`
-- datum, `local` so it does not leak downstream (as `CFT/Cup/TateNegTwoFirstFactor.lean` does).
noncomputable local instance fintypeOfFiniteTateNegCupCochainICycles : Fintype G :=
  Fintype.ofFinite G

open CFT.Foundations

local notation3 "X" => completeStandardComplex k G

/-- **The concrete diagonal approximation** `⟨diagonalφ, diagonalφ_chain,
diagonalφ_aug⟩` on the complete standard resolution.  Unlike
`(exists_diagonalApprox).some` (whose `.φ` is opaque `Classical.choice`), this has
`(diagApprox k G).φ = diagonalφ k G` *definitionally*, so the branch-value lemmas
(`diagonalφ_minusPlus`, `phiMinusPlus_hom_termIso_inv_single'`, …) apply. -/
-- blueprint.tex cup:tate (eq. cup-diag-chain, cup-diag-aug) — the concrete diagonal
noncomputable def diagApprox (k G : Type u) [CommRing k] [Group G] [Finite G]
    [DecidableEq G] : DiagonalApprox k G :=
  { φ := diagonalφ k G
    chain := diagonalφ_chain k G
    aug := diagonalφ_aug k G }

@[simp] lemma diagApprox_φ (p q : ℤ) : (diagApprox k G).φ p q = diagonalφ k G p q := rfl

omit [DecidableEq G] in
/-- **`iCycles` of a cocycle cup is the cochain-level cup of the reps.**  For any
diagonal approximation `D` and cocycles `za`, `zb`, the underlying cochain of the
chain-level cocycle cup `cyclesCup D φ p q (za ⊗ₜ zb)` is the cochain-level cup
`cochainCup D φ p q` of the underlying cochains `iCycles za`, `iCycles zb`.  This
is the `liftCycles` characterisation of `cyclesCup` evaluated on a pure tensor. -/
-- blueprint.tex cup:tate (proof) — iCycles of the cocycle cup = cochain cup of reps
lemma iCycles_cyclesCup_cochainCup (D : DiagonalApprox k G) {A B C : Rep k G}
    (φ : A ⊗ B ⟶ C) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q) :
    ((homCochainComplex C).iCycles (p + q)).hom ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb))
      = cochainCup D φ p q
          (((homCochainComplex A).iCycles p).hom za)
          (((homCochainComplex B).iCycles q).hom zb) := by
  rw [← ModuleCat.comp_apply]
  simp only [cyclesCup, HomologicalComplex.liftCycles_i, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  rfl

/-- **Seam single identity.**  The `termIso (Int.negSucc n)`-basis single and the
native `dualStandardComplex_xIso`-basis single are the *same element* (the seam
`(X).X (Int.negSucc n) = (dualStandardComplex).X n` is `rfl`, so the two `inv.hom`s
differ only by an `eqToHom` transport that collapses to the identity: `rfl`).  Owning
this identity as a named rewrite lets the negative-degree pairing land the first
tensor factor at the *native* `(dualStandardComplex).X n` domain, where the
intertwining tensor pairing evaluates cheaply. -/
-- blueprint.tex cup:tate (negative half) — seam single: termIso.inv = dualStandardComplex_xIso.inv
lemma termIso_negSucc_inv_hom_single (n : ℕ) (u : Fin (n + 1) → G) :
    (Rep.Hom.hom (termIso k G (Int.negSucc n)).inv) (MonoidAlgebra.single u 1)
      = (Rep.Hom.hom (CFT.Foundations.dualStandardComplex_xIso k G n).inv)
          (MonoidAlgebra.single u 1) := rfl

-- **Native first-slot value on the `dualStandardComplex_xIso` single** lives in the
-- home module `CFT/Cup/TateComparison.lean` as
-- `tateComplexIsoLinearYoneda.componentNegEquiv_reduce_dsx_inv_single`.  It cannot be
-- restated here: elaborating its type juxtaposes `componentNegEquiv` (domain
-- `(completeStandardComplex).X (Int.negSucc n)`) against `dualStandardComplex_xIso.inv`
-- single (type `(dualStandardComplex).X n`), and verifying that seam defeq with the
-- complex opaque `isDefEq`-diverges (deterministic 200000 hb timeout).  Downstream
-- sites use the fully-qualified home lemma directly.

/-- **Seam transport of a `termIso (Int.negSucc n)` single across `eqToHom ⊗ 𝟙`.**
The `eqToHom (X_negSucc) ⊗ₘ 𝟙` codomain relabel turns the seam-typed first tensor
factor `termIso (Int.negSucc n).inv (single u 1)` into the native
`dualStandardComplex_xIso.inv (single u 1)`, without ever running the seam
`tensor_apply` at whnf (the `eqToHom` collapses to `𝟙` first, via `obtain rfl`). -/
-- blueprint.tex cup:tate (negative half) — seam transport of first factor onto native domain
lemma eqToHom_id_tensor_termIso_inv_single (n : ℕ)
    (h : (completeStandardComplex k G).X (Int.negSucc n)
      = (CFT.Foundations.dualStandardComplex k G).X n)
    (u : Fin (n + 1) → G)
    (b : (completeStandardComplex k G).X ((n + 1 : ℕ) : ℤ)) :
    (Rep.Hom.hom (MonoidalCategory.tensorHom (eqToHom h)
        (𝟙 ((completeStandardComplex k G).X ((n + 1 : ℕ) : ℤ)))))
        ((Rep.Hom.hom (termIso k G (Int.negSucc n)).inv (MonoidAlgebra.single u 1)) ⊗ₜ[k] b)
      = (Rep.Hom.hom (CFT.Foundations.dualStandardComplex_xIso k G n).inv
          (MonoidAlgebra.single u 1)) ⊗ₜ[k] b := by
  obtain rfl : h = rfl := Subsingleton.elim _ _
  exact congrArg (· ⊗ₜ[k] b) (termIso_negSucc_inv_hom_single n u)

/-- **Native tensor-pairing bridge for the negative-degree first slot (route B).**

The reduced `τ`-sum of `cochainCup_componentNeg_diagonalHomEquiv_eq` pairs, per
summand, the seam-typed first factor `componentNegEquiv A n (reduce A n x)`
(forced by `cochainCup` to the domain `(completeStandardComplex k G).X (Int.negSucc n)`,
which is only *definitionally* `(dualStandardComplex k G).X n`) against a
`termIso (Int.negSucc n)`-basis single, tensored with a second factor `g b`.

Stating the bridge at the **`Rep.Hom.hom (f ⊗ₘ g)`** level (i.e. *before* the
`Rep.hom_tensorHom`/`tensor_apply` decomposition) is what makes it consumable at
the parent site: the parent's summand is syntactically `Rep.Hom.hom (f ⊗ₘ g) (a ⊗ₜ b)`
with `f` seam-typed, and this lemma's LHS carries the identical seam ascription, so
`simp only`/`rw` matches without ever unifying a native-`f` `.tensor` against a
seam-`f` `.tensor` — the isDefEq step that `whnf`-diverges through
`completeStandardComplexConnectData`.

The proof owns the seam once: it splits `f ⊗ₘ g = (eqToHom (X_negSucc) ⊗ₘ 𝟙) ≫
(f_native ⊗ₘ g)` at the morphism level (`hsplit`), routes the `eqToHom ⊗ 𝟙`
transport onto the first factor via `eqToHom_id_tensor_termIso_inv_single` (which
collapses the `eqToHom` before any tensor pairing), and then evaluates the *native*
tensor `f_native ⊗ₘ g` (cheap `tensor_apply`) using the native value lemma
`componentNegEquiv_reduce_dsx_inv_single`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree 0) — first-slot pairing
lemma componentNeg_reduce_tensor_termIso_single
    (A : Rep k G) {B' : Rep k G} (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (g : (completeStandardComplex k G).X ((n + 1 : ℕ) : ℤ) ⟶ B')
    (u : Fin (n + 1) → G)
    (b : (completeStandardComplex k G).X ((n + 1 : ℕ) : ℤ)) :
    (Rep.Hom.hom (MonoidalCategory.tensorHom
        (show (completeStandardComplex k G).X (Int.negSucc n) ⟶ A from
          tateComplexIsoLinearYoneda.componentNegEquiv A n (CFT.Foundations.reduce A n x)) g))
      ((Rep.Hom.hom (termIso k G (Int.negSucc n)).inv (MonoidAlgebra.single u 1)) ⊗ₜ[k] b)
      = A.ρ (u 0) ((x : (Fin (n + 1) → G) → A)
            (Fin.partialProd (fun i : Fin n => (u i.castSucc)⁻¹ * u i.succ)))
        ⊗ₜ[k] (Rep.Hom.hom g) b := by
  -- ROUTE B glue.  The seam `(X).X (negSucc n) = (dualStandardComplex).X n` is owned
  -- once at the morphism level: split `cNE ⊗ₘ g = (eqToHom heq ⊗ₘ 𝟙) ≫ (cNE_native ⊗ₘ g)`,
  -- strip the `eqToHom ⊗ 𝟙` frame off the first tensor factor with
  -- `eqToHom_id_tensor_termIso_inv_single` (landing `dualStandardComplex_xIso.inv`),
  -- and evaluate the native tensor via `componentNegEquiv_reduce_dsx_inv_single`.
  have heq : (completeStandardComplex k G).X (Int.negSucc n)
      = (CFT.Foundations.dualStandardComplex k G).X n :=
    CFT.Foundations.completeStandardComplex.X_negSucc k G n
  -- Split the seam tensor morphism at the morphism level: the `eqToHom heq ⊗ₘ 𝟙`
  -- frame relabels the first factor from the seam domain onto the native
  -- `(dualStandardComplex).X n` domain, leaving the *native* tensor to evaluate.
  have hsplit : (MonoidalCategory.tensorHom
        (show (completeStandardComplex k G).X (Int.negSucc n) ⟶ A from
          tateComplexIsoLinearYoneda.componentNegEquiv A n (CFT.Foundations.reduce A n x)) g)
      = (MonoidalCategory.tensorHom (eqToHom heq)
            (𝟙 ((completeStandardComplex k G).X ((n + 1 : ℕ) : ℤ))))
          ≫ (MonoidalCategory.tensorHom
              (tateComplexIsoLinearYoneda.componentNegEquiv A n
                (CFT.Foundations.reduce A n x)) g) := by
    obtain rfl : heq = rfl := Subsingleton.elim _ _
    simp
  rw [hsplit, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    eqToHom_id_tensor_termIso_inv_single (n := n) heq]
  -- Native tensor evaluation: `hom_tensorHom`/`tensor_apply` decompose the native
  -- tensor into the pure tensor `cNE (dsx.inv single) ⊗ₜ g b`; the first factor is the
  -- dsx native value lemma.  It is consumed via `congrArg` + `convert` (rather than a
  -- forward `rw`) because the home lemma's statement carries a `Classical.propDecidable`
  -- `DecidableEq G` on `reduce` (its home section lacks `[DecidableEq G]`), whereas the
  -- goal here carries the ambient instance; `convert … <;> congr!` closes the residual
  -- subsingleton `DecidableEq` mismatch on the `reduce`/`dualStandardComplex_xIso` leaves.
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congrArg (· ⊗ₜ[k] (Rep.Hom.hom g) b) ?_
  convert tateComplexIsoLinearYoneda.componentNegEquiv_reduce_dsx_inv_single A n x u using 4 <;>
    congr!

/-- **Second-degree-general seam transport** (analogue of
`eqToHom_id_tensor_termIso_inv_single` with the *second* tensor factor at an
arbitrary degree `d`).  Needed for the general target degree `q`, where the
second cup factor lands at degree `d = (n+1)+q` rather than `n+1`.  The proof is
identical: the `eqToHom h ⊗ₘ 𝟙` collapses before any tensor pairing. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, target degree q) — seam transport general
lemma eqToHom_id_tensor_termIso_inv_single_gen (n : ℕ) (d : ℤ)
    (h : (completeStandardComplex k G).X (Int.negSucc n)
      = (CFT.Foundations.dualStandardComplex k G).X n)
    (u : Fin (n + 1) → G)
    (b : (completeStandardComplex k G).X d) :
    (Rep.Hom.hom (MonoidalCategory.tensorHom (eqToHom h)
        (𝟙 ((completeStandardComplex k G).X d))))
        ((Rep.Hom.hom (termIso k G (Int.negSucc n)).inv (MonoidAlgebra.single u 1)) ⊗ₜ[k] b)
      = (Rep.Hom.hom (CFT.Foundations.dualStandardComplex_xIso k G n).inv
          (MonoidAlgebra.single u 1)) ⊗ₜ[k] b := by
  obtain rfl : h = rfl := Subsingleton.elim _ _
  exact congrArg (· ⊗ₜ[k] b) (termIso_negSucc_inv_hom_single n u)

/-- **Second-degree-general first-slot pairing** (analogue of
`componentNeg_reduce_tensor_termIso_single` with the *second* tensor factor at an
arbitrary degree `d`).  Only the first factor (the seam/`componentNegEquiv`
evaluation) is touched; the second factor `g b` passes through unchanged.  Needed
for the general target degree `q`, where the second cup factor lands at degree
`d = (n+1)+q`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, target degree q) — first-slot pairing,
-- general
lemma componentNeg_reduce_tensor_termIso_single_gen
    (A : Rep k G) {B' : Rep k G} (n : ℕ) (d : ℤ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (g : (completeStandardComplex k G).X d ⟶ B')
    (u : Fin (n + 1) → G)
    (b : (completeStandardComplex k G).X d) :
    (Rep.Hom.hom (MonoidalCategory.tensorHom
        (show (completeStandardComplex k G).X (Int.negSucc n) ⟶ A from
          tateComplexIsoLinearYoneda.componentNegEquiv A n (CFT.Foundations.reduce A n x)) g))
      ((Rep.Hom.hom (termIso k G (Int.negSucc n)).inv (MonoidAlgebra.single u 1)) ⊗ₜ[k] b)
      = A.ρ (u 0) ((x : (Fin (n + 1) → G) → A)
            (Fin.partialProd (fun i : Fin n => (u i.castSucc)⁻¹ * u i.succ)))
        ⊗ₜ[k] (Rep.Hom.hom g) b := by
  have heq : (completeStandardComplex k G).X (Int.negSucc n)
      = (CFT.Foundations.dualStandardComplex k G).X n :=
    CFT.Foundations.completeStandardComplex.X_negSucc k G n
  have hsplit : (MonoidalCategory.tensorHom
        (show (completeStandardComplex k G).X (Int.negSucc n) ⟶ A from
          tateComplexIsoLinearYoneda.componentNegEquiv A n (CFT.Foundations.reduce A n x)) g)
      = (MonoidalCategory.tensorHom (eqToHom heq)
            (𝟙 ((completeStandardComplex k G).X d)))
          ≫ (MonoidalCategory.tensorHom
              (tateComplexIsoLinearYoneda.componentNegEquiv A n
                (CFT.Foundations.reduce A n x)) g) := by
    obtain rfl : heq = rfl := Subsingleton.elim _ _
    simp
  rw [hsplit, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    eqToHom_id_tensor_termIso_inv_single_gen (n := n) (d := d) heq]
  rw [Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply]
  refine congrArg (· ⊗ₜ[k] (Rep.Hom.hom g) b) ?_
  convert tateComplexIsoLinearYoneda.componentNegEquiv_reduce_dsx_inv_single A n x u using 4 <;>
    congr!

omit [Finite G] [DecidableEq G] in
/-- **First-factor equivariant collapse.**  The negative-degree first factor value
`A.ρ (u 0) (x (partialProd …))` collapses, using the equivariance of `x` and
`Fin.partialProd_left_inv`, to `x u`.  Used in the (3a) contraction. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, target degree 0) — first-factor collapse
lemma equivariantValueFun_rho_partialProd (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) (u : Fin (n + 1) → G) :
    (A.ρ (u 0)) ((x : (Fin (n + 1) → G) → A)
        (Fin.partialProd fun i : Fin n => (u i.castSucc)⁻¹ * u i.succ))
      = (x : (Fin (n + 1) → G) → A) u := by
  rw [← Rep.EquivariantValueFun.apply_smul x (u 0)
      (Fin.partialProd fun i : Fin n => (u i.castSucc)⁻¹ * u i.succ),
    Fin.partialProd_left_inv]

/-- **Second-factor evaluation.**  The positive-degree second factor
`(diagonalHomEquiv (n+1) B).symm y` on the `termIso ((n+1):ℤ)` basis single
evaluates to `Psi B (n+1) y` of the tuple (the `termIso` single being defeq to the
`Rep.diagonal` single).  Used in the (3a) contraction. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, target degree 0) — second-factor value
lemma diagonalHomEquiv_symm_termIso_inv_single (B : Rep k G) (m : ℕ)
    (y : (Fin m → G) → B) (g : Fin (m + 1) → G) :
    (Rep.Hom.hom ((Rep.diagonalHomEquiv k G m B).symm y))
        ((Rep.Hom.hom (termIso k G (m : ℤ)).inv) (MonoidAlgebra.single g 1))
      = Psi B m y g := by
  change ((Rep.diagonalHomEquiv k G m B).symm y).hom (MonoidAlgebra.single g 1) = _
  rw [diagonalHomEquiv_symm_apply]
  rfl

omit [Finite G] [DecidableEq G] in
/-- **`Psi`-cochain equivariance.**  `B.ρ g (Psi B m y h) = Psi B m y (g • h)` where
`g • h = fun i => g * h i` is the diagonal action.  Used in the (3a) contraction to
absorb the `C.ρ (c 0)` frame from the RHS into the summation tuple. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2) — Psi equivariance
lemma Psi_rho (B : Rep k G) (m : ℕ) (y : (Fin m → G) → B) (g : G)
    (h : Fin (m + 1) → G) :
    B.ρ g (Psi B m y h) = Psi B m y (fun i => g * h i) := by
  change B.ρ g (B.ρ (h 0) _) = B.ρ (g * h 0) _
  rw [← Module.End.mul_apply, ← map_mul]
  refine congrArg (B.ρ (g * h 0)) (congrArg y (funext fun i => ?_))
  group

/-- **RHS evaluation for the (3a) contraction.**  The degree-`0` value
`(diagonalHomEquiv 0 C).symm (Phi C 0 (tateNegCupCochain … (Psi B (n+1) y)))` on the
`termIso 0` basis single `c'` equals the `τ`-sum of `φ`-paired tensors
`x σ ⊗ Psi B (n+1) y (append σ.rev (fun _ => c' 0))`.  The `C.ρ (c' 0)` equivariance
frame is absorbed into the summation tuple by `φ`-intertwining, `x`-equivariance and
`Psi`-equivariance, then the `τ`-sum is reindexed by `τ ↦ c' 0 • τ`. -/
private instance : NeZero (termEntries (0 : ℤ)) := ⟨by decide⟩

-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, target degree 0) — RHS evaluation
lemma rhs_eval (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) (y : (Fin (n + 1) → G) → B)
    (c' : Fin (termEntries (0 : ℤ)) → G) :
    (Rep.Hom.hom ((Rep.diagonalHomEquiv k G 0 C).symm
        (Phi C 0 (tateNegCupCochain A B C φ (n + 1) 0 (x : (Fin (n + 1) → G) → A)
          (Psi B (n + 1) y)))))
        ((Rep.Hom.hom (termIso k G (0 : ℤ)).inv) (MonoidAlgebra.single c' 1))
      = ∑ σ : Fin (n + 1) → G, (Rep.Hom.hom φ) ((x : (Fin (n + 1) → G) → A) σ ⊗ₜ[k]
          Psi B (n + 1) y (Fin.append (fun j => σ j.rev) (fun i : Fin 1 => c' i))) := by
  change ((Rep.diagonalHomEquiv k G 0 C).symm
      (Phi C 0 (tateNegCupCochain A B C φ (n + 1) 0 (x : (Fin (n + 1) → G) → A)
        (Psi B (n + 1) y)))).hom (MonoidAlgebra.single c' 1) = _
  rw [diagonalHomEquiv_symm_apply]
  change C.ρ (c' 0) (tateNegCupCochain A B C φ (n + 1) 0 (x : (Fin (n + 1) → G) → A)
        (Psi B (n + 1) y)
        (Fin.partialProd (fun i : Fin 0 => (c' i.castSucc)⁻¹ * c' i.succ))) = _
  have hpp : (Fin.partialProd (fun i : Fin 0 => (c' i.castSucc)⁻¹ * c' i.succ) : Fin 1 → G)
      = fun _ => (1 : G) := by
    funext j; rw [Fin.fin_one_eq_zero j, Fin.partialProd_zero]
  rw [hpp, tateNegCupCochain_apply, map_sum]
  conv_rhs =>
    rw [← Equiv.sum_comp (Equiv.piCongrRight (fun _ : Fin (n + 1) => Equiv.mulLeft (c' 0)))]
  refine Finset.sum_congr rfl (fun τ' _ => ?_)
  have htmul : (A ⊗ B).ρ (c' 0)
        ((x : (Fin (n + 1) → G) → A) τ' ⊗ₜ[k]
          Psi B (n + 1) y (Fin.append (fun i => τ' i.rev) (fun _ : Fin 1 => (1 : G))))
      = A.ρ (c' 0) ((x : (Fin (n + 1) → G) → A) τ') ⊗ₜ[k]
          B.ρ (c' 0)
            (Psi B (n + 1) y (Fin.append (fun i => τ' i.rev) (fun _ : Fin 1 => (1 : G)))) := by
    rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
  rw [← Rep.hom_comm_apply φ (c' 0), htmul, ← Rep.EquivariantValueFun.apply_smul x (c' 0) τ',
    Psi_rho]
  refine congrArg (Rep.Hom.hom φ) (congrArg₂ (· ⊗ₜ[k] ·) rfl ?_)
  refine congrArg (Psi B (n + 1) y) (funext fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left, Equiv.piCongrRight, Equiv.mulLeft]
  · simp [Fin.append_right, Equiv.piCongrRight, Equiv.mulLeft, Fin.fin_one_eq_zero]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Diagonal contraction (piece (3a) combinatorial core, prerequisite …-4-3-1-3).**
With the two underlying representatives substituted, the cochain-level cup of the
concrete diagonal `diagApprox` contracts, after the degree cast
`Int.negSucc n + (n+1) = 0`, to the `Phi C 0`-image of `tateNegCupCochain`.  The
content is: expand `diagonalφ (Int.negSucc n) (n+1)` via the `phiMinusPlus 0 (n+1)`
branch (`diagonalφ_minusPlus`, `phiMinusPlus_hom_termIso_inv_single'`) on the
degree-`0` permutation-basis single, pair against the two representatives, and
contract the `(τ, basis)` double sum into the single `τ`-sum of
`tateNegCupCochain`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree 0) — contraction
lemma cochainCup_componentNeg_diagonalHomEquiv_eq (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (y : (Fin (n + 1) → G) → B)
    (hdeg : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0) :
    cochainCup (diagApprox k G) φ (Int.negSucc n) ((n + 1 : ℕ) : ℤ)
        (tateComplexIsoLinearYoneda.componentNegEquiv A n (CFT.Foundations.reduce A n x))
        ((Rep.diagonalHomEquiv k G (n + 1) B).symm y)
      = eqToHom (congrArg (fun d => (X).X d) hdeg)
          ≫ (Rep.diagonalHomEquiv k G 0 C).symm
              (Phi C 0 (tateNegCupCochain A B C φ (n + 1) 0 x (Psi B (n + 1) y))) := by
  -- Length (rule 6): necessary — a basis-single computation (expand the `phiMinusPlus` branch,
  -- pair the two representatives, contract the `(τ, basis)` double sum).  The reusable steps
  -- (`componentNeg_reduce_tensor_termIso_single`, `rhs_eval`, `Psi_rho`) are already separate
  -- lemmas; the `_qgen` twin below shares them.  Not circular: only earlier lemmas are used.
  rw [cochainCup_def, diagApprox_φ, diagonalφ_minusPlus k G (Int.negSucc n) ((n + 1 : ℕ) : ℤ)
    (by omega) (by positivity) (by rw [hdeg])]
  rw [← cancel_epi (termIso k G (Int.negSucc n + ((n + 1 : ℕ) : ℤ))).inv]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply MonoidAlgebra.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  rw [reindexDiag_phiMinusPlus_termIso_inv_single k G
    (Int.negSucc n + ((n + 1 : ℕ) : ℤ)).toNat (-Int.negSucc n).toNat (by omega)
    (Int.negSucc n + ((n + 1 : ℕ) : ℤ)) (Int.negSucc n) ((n + 1 : ℕ) : ℤ)
    (by omega) (by omega) (by omega) c 1]
  rw [phiMinusPlus_hom_termIso_inv_single' k G (Int.negSucc n + ((n + 1 : ℕ) : ℤ)).toNat
    (-Int.negSucc n).toNat (by omega) _]
  simp only [map_sum]
  simp only [eqToHom_tensor_termIso_inv_single (k := k) (H := G)
    (-((-Int.negSucc n).toNat : ℤ)) (Int.negSucc n)
    (((Int.negSucc n + ((n + 1 : ℕ) : ℤ)).toNat : ℤ) + ((-Int.negSucc n).toNat : ℤ))
    ((n + 1 : ℕ) : ℤ) (by omega) (by omega)]
  simp only [componentNeg_reduce_tensor_termIso_single A]
  -- REDUCED GOAL (diagonal fully expanded, machine-checked): the residual
  -- representation-pairing / equivariant contraction of the explicit diagonal
  -- τ-sum against the two underlying representatives.  On the summand `τ` the
  -- first factor `componentNegEquiv A n (reduce A n x)` evaluates (through
  -- `componentNegEquiv_eq` + `reduce_apply_single_sum` + `dualStandardComplex_xIso`)
  -- to the value dictated by `x τ`, the second factor
  -- `(diagonalHomEquiv (n+1) B).symm y` evaluates (through
  -- `diagonalHomEquiv_symm_apply`, the `termIso (n+1)` single being defeq to the
  -- `Rep.diagonal` single) to `Psi B (n+1) y`; the RHS `(diagonalHomEquiv 0 C).symm`
  -- value carries the `C.ρ (c 0)` equivariance frame.  Contracting the `τ`-sum of
  -- pure tensors and applying `φ` gives
  -- `Phi C 0 (tateNegCupCochain A B C φ (n+1) 0 x (Psi B (n+1) y))` at the unique
  -- degree-0 argument.
  simp only [finCongr_apply]
  rw [eqToHom_termIso_inv_single' k G (Int.negSucc n + ((n + 1 : ℕ) : ℤ)) 0 hdeg c]
  refine Eq.trans ?_ (rhs_eval A B C φ n x y _).symm
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  refine congrArg (Rep.Hom.hom φ) (congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_)
  · exact equivariantValueFun_rho_partialProd A n x τ
  · refine Eq.trans (diagonalHomEquiv_symm_termIso_inv_single B (n + 1) y _) ?_
    refine congrArg (Psi B (n + 1) y) (funext fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (Fin.append_left _ _ _).trans (Fin.append_left (fun j => τ j.rev) _ j).symm
    · rw [Fin.fin_one_eq_zero j, Fin.append_right]
      simp only [Fin.append, Fin.addCases, Fin.natAdd, Fin.subNat, Fin.cast]
      rw [dite_eq_right (by simp only [Fin.val_zero]; omega)]
      have hidx : n + 1 + 0 - (-Int.negSucc n).toNat = 0 := by omega
      simp only [Fin.val_zero, eqRec_eq_cast, hidx, cast_eq]

/-- **Piece (3a): the degree-`0` cochain identity for the negative-degree `q = 0`
Tate cup.**  The underlying degree-`0` cochain of the chain-level cocycle cup of
the two representatives `za = tateNegClassHomCochainCycle A n x hx`,
`zb = tateCocycleClassHomCochainCycleGen B (n+1) y hy`, extracted via
`(homCochainComplex C).iCycles (Int.negSucc n + (n+1))`, equals — after the degree
cast `Int.negSucc n + (n+1) = 0`, re-read as an inhomogeneous `0`-cochain — the
image under `Phi C 0` of `tateNegCupCochain A B C φ (n+1) 0 x (Psi B (n+1) y)`.

The concrete diagonal `diagApprox` is used throughout.  Proof: reduce the
`iCycles` of the cocycle cup to the cochain-level cup `cochainCup` of the two
underlying reps (`iCycles_cyclesCup_cochainCup`); substitute the P1/P2 underlying
cochains (`iCycles_tateNegClassHomCochainCycle`,
`tateCocycleClassHomCochainCycleGen_iCycles`); finish with the diagonal
contraction `cochainCup_componentNeg_diagonalHomEquiv_eq`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree 0) — piece (3a)
theorem iCycles_cyclesCup_tateNeg_q0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x)
    (y : (Fin (n + 1) → G) → B) (hy : inhomogeneousCochains.d B (n + 1) y = 0)
    (hdeg : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0) :
    ((homCochainComplex C).iCycles (Int.negSucc n + ((n + 1 : ℕ) : ℤ))).hom
        ((cyclesCup (diagApprox k G) φ (Int.negSucc n) ((n + 1 : ℕ) : ℤ)).hom
          ((tateNegClassHomCochainCycle A n x hx) ⊗ₜ[k]
            (tateCocycleClassHomCochainCycleGen B (n + 1) y hy)))
      = eqToHom (congrArg (fun d => (X).X d) hdeg)
          ≫ (Rep.diagonalHomEquiv k G 0 C).symm
              (Phi C 0 (tateNegCupCochain A B C φ (n + 1) 0 x (Psi B (n + 1) y))) := by
  rw [iCycles_cyclesCup_cochainCup, iCycles_tateNegClassHomCochainCycle,
    tateCocycleClassHomCochainCycleGen_iCycles,
    cochainCup_componentNeg_diagonalHomEquiv_eq A B C φ n x y hdeg]

/-- **`NeZero (termEntries (q : ℤ))`.**  `termEntries (q : ℤ) = q + 1` definitionally
(`termEntries_ofNat` is `rfl`), so it is never zero; this lets `c' 0` typecheck at the
general target degree `q`. -/
instance instNeZeroTermEntriesOfNat (q : ℕ) : NeZero (termEntries (q : ℤ)) :=
  ⟨Nat.succ_ne_zero q⟩

-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, target degree q) — RHS evaluation general
lemma rhs_eval_qgen (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) (q : ℕ)
    (y : (Fin ((n + 1) + q) → G) → B)
    (c' : Fin (termEntries (q : ℤ)) → G) :
    (Rep.Hom.hom ((Rep.diagonalHomEquiv k G q C).symm
        (Phi C q (tateNegCupCochain A B C φ (n + 1) q (x : (Fin (n + 1) → G) → A)
          (Psi B ((n + 1) + q) y)))))
        ((Rep.Hom.hom (termIso k G (q : ℤ)).inv) (MonoidAlgebra.single c' 1))
      = ∑ σ : Fin (n + 1) → G, (Rep.Hom.hom φ) ((x : (Fin (n + 1) → G) → A) σ ⊗ₜ[k]
          Psi B ((n + 1) + q) y (Fin.append (m := n + 1) (n := q + 1)
            (fun j => σ j.rev) c')) := by
  change ((Rep.diagonalHomEquiv k G q C).symm
      (Phi C q (tateNegCupCochain A B C φ (n + 1) q (x : (Fin (n + 1) → G) → A)
        (Psi B ((n + 1) + q) y)))).hom (MonoidAlgebra.single c' 1) = _
  rw [diagonalHomEquiv_symm_apply]
  change C.ρ (c' 0) (tateNegCupCochain A B C φ (n + 1) q (x : (Fin (n + 1) → G) → A)
        (Psi B ((n + 1) + q) y)
        (Fin.partialProd (fun i : Fin q => (c' i.castSucc)⁻¹ * c' i.succ))) = _
  rw [tateNegCupCochain_apply, map_sum]
  conv_rhs =>
    rw [← Equiv.sum_comp (Equiv.piCongrRight (fun _ : Fin (n + 1) => Equiv.mulLeft (c' 0)))]
  refine Finset.sum_congr rfl (fun τ' _ => ?_)
  set pp := Fin.partialProd (fun i : Fin q => (c' i.castSucc)⁻¹ * c' i.succ) with hpp_def
  have htmul : (A ⊗ B : Rep k G).ρ (c' 0)
        ((x : (Fin (n + 1) → G) → A) τ' ⊗ₜ[k]
          Psi B ((n + 1) + q) y (Fin.append (m := n + 1) (n := q + 1)
            (fun i => τ' i.rev) pp))
      = A.ρ (c' 0) ((x : (Fin (n + 1) → G) → A) τ') ⊗ₜ[k]
          B.ρ (c' 0) (Psi B ((n + 1) + q) y
            (Fin.append (m := n + 1) (n := q + 1) (fun i => τ' i.rev) pp)) := by
    rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
  rw [← Rep.hom_comm_apply φ (c' 0), htmul, ← Rep.EquivariantValueFun.apply_smul x (c' 0) τ',
    Psi_rho]
  refine congrArg (Rep.Hom.hom φ) (congrArg₂ (· ⊗ₜ[k] ·) rfl ?_)
  refine congrArg (Psi B ((n + 1) + q) y) (funext fun i => ?_)
  refine Fin.addCases (m := n + 1) (n := q + 1) (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left, Equiv.piCongrRight, Equiv.mulLeft]
  · simp only [Fin.append_right, hpp_def]
    have hli := congrFun (Fin.partialProd_left_inv c') j
    rw [Pi.smul_apply, smul_eq_mul] at hli
    exact hli

set_option backward.isDefEq.respectTransparency.types false in
/-- **Diagonal contraction (piece (3a) combinatorial core, general target degree
`q ≥ 1`).**  The general-`q` analogue of `cochainCup_componentNeg_diagonalHomEquiv_eq`,
one Tate degree up: with the two underlying representatives substituted, the
cochain-level cup of the concrete diagonal `diagApprox` contracts, after the degree
cast `Int.negSucc n + ((n+1)+q) = q`, to the `Phi C q`-image of `tateNegCupCochain`.
The content is: expand `diagonalφ (Int.negSucc n) ((n+1)+q)` via the
`phiMinusPlus (Int.negSucc n) ((n+1)+q)` branch (`diagonalφ_minusPlus`, general
`p q : ℤ`) on the degree-`q` permutation-basis single at the `(-j)→q` corner,
pair against the two representatives, and contract the `(τ, basis)` double sum into
the single `τ`-sum of `tateNegCupCochain … q`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree q) — contraction general
lemma cochainCup_componentNeg_diagonalHomEquiv_eq_qgen (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (q : ℕ) [NeZero q]
    (y : (Fin ((n + 1) + q) → G) → B)
    (hdeg : Int.negSucc n + (((n + 1) + q : ℕ) : ℤ) = (q : ℤ)) :
    cochainCup (diagApprox k G) φ (Int.negSucc n) (((n + 1) + q : ℕ) : ℤ)
        (tateComplexIsoLinearYoneda.componentNegEquiv A n (CFT.Foundations.reduce A n x))
        ((Rep.diagonalHomEquiv k G ((n + 1) + q) B).symm y)
      = eqToHom (congrArg (fun d => (X).X d) hdeg)
          ≫ (Rep.diagonalHomEquiv k G q C).symm
              (Phi C q (tateNegCupCochain A B C φ (n + 1) q x (Psi B ((n + 1) + q) y))) := by
  rw [cochainCup_def, diagApprox_φ,
    diagonalφ_minusPlus k G (Int.negSucc n) (((n + 1) + q : ℕ) : ℤ)
      (by omega) (by positivity) (by omega)]
  rw [← cancel_epi (termIso k G (Int.negSucc n + (((n + 1) + q : ℕ) : ℤ))).inv]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply MonoidAlgebra.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  rw [reindexDiag_phiMinusPlus_termIso_inv_single k G
    (Int.negSucc n + (((n + 1) + q : ℕ) : ℤ)).toNat (-Int.negSucc n).toNat (by omega)
    (Int.negSucc n + (((n + 1) + q : ℕ) : ℤ)) (Int.negSucc n) (((n + 1) + q : ℕ) : ℤ)
    (by omega) (by omega) (by omega) c 1]
  rw [phiMinusPlus_hom_termIso_inv_single' k G
    (Int.negSucc n + (((n + 1) + q : ℕ) : ℤ)).toNat
    (-Int.negSucc n).toNat (by omega) _]
  simp only [map_sum]
  simp only [eqToHom_tensor_termIso_inv_single (k := k) (H := G)
    (-((-Int.negSucc n).toNat : ℤ)) (Int.negSucc n)
    (((Int.negSucc n + (((n + 1) + q : ℕ) : ℤ)).toNat : ℤ) + ((-Int.negSucc n).toNat : ℤ))
    (((n + 1) + q : ℕ) : ℤ) (by omega) (by omega)]
  simp only [componentNeg_reduce_tensor_termIso_single_gen A n (((n + 1) + q : ℕ) : ℤ)]
  simp only [finCongr_apply]
  rw [eqToHom_termIso_inv_single' k G (Int.negSucc n + (((n + 1) + q : ℕ) : ℤ)) (q : ℤ) hdeg c]
  refine Eq.trans ?_ (rhs_eval_qgen A B C φ n x q y _).symm
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  refine congrArg (Rep.Hom.hom φ) (congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_)
  · exact equivariantValueFun_rho_partialProd A n x τ
  · refine Eq.trans (diagonalHomEquiv_symm_termIso_inv_single B ((n + 1) + q) y _) ?_
    refine congrArg (Psi B ((n + 1) + q) y) (funext fun i => ?_)
    refine Fin.addCases (m := n + 1) (n := q + 1) (fun j => ?_) (fun j => ?_) i
    · exact (Fin.append_left _ _ _).trans (Fin.append_left (fun j => τ j.rev) _ j).symm
    · simp only [Fin.append, Fin.addCases, Fin.natAdd, Fin.subNat, Fin.cast]
      rw [dite_eq_right (by omega : ¬ n + 1 + (↑j : ℕ) < (-Int.negSucc n).toNat),
        dite_eq_right (by omega : ¬ n + 1 + (↑j : ℕ) < n + 1)]
      simp only [show (-Int.negSucc n).toNat = n + 1 from by omega, eqRec_eq_cast,
        cast_eq]

/-- **Piece (3a), general target degree `q ≥ 1`.**  The general-`q` analogue of
`iCycles_cyclesCup_tateNeg_q0`, one Tate degree up: the underlying degree-`q`
cochain of the chain-level cocycle cup of the two representatives
`za = tateNegClassHomCochainCycle A n x hx`,
`zb = tateCocycleClassHomCochainCycleGen B ((n+1)+q) y hy`, extracted via
`(homCochainComplex C).iCycles (Int.negSucc n + ((n+1)+q))`, equals — after the
degree cast `Int.negSucc n + ((n+1)+q) = q`, re-read as an inhomogeneous
`q`-cochain — the image under `Phi C q` of
`tateNegCupCochain A B C φ (n+1) q x (Psi B ((n+1)+q) y)`.

Proof route (mirror of the `q = 0` case): reduce the `iCycles` of the cocycle cup
to the cochain-level cup `cochainCup` of the two underlying reps
(`iCycles_cyclesCup_cochainCup`); substitute the P1/P2 underlying cochains
(`iCycles_tateNegClassHomCochainCycle`,
`tateCocycleClassHomCochainCycleGen_iCycles`); finish with the general-`q`
diagonal contraction (general-degree analogue of
`cochainCup_componentNeg_diagonalHomEquiv_eq`, expanding `diagonalφ_minusPlus`
at the `(-j)→q` corner instead of `(-j)→0`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree q) — piece (3a) general
theorem iCycles_cyclesCup_tateNeg_qgen (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x)
    (q : ℕ) [NeZero q]
    (y : (Fin ((n + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((n + 1) + q) y = 0)
    (hdeg : Int.negSucc n + (((n + 1) + q : ℕ) : ℤ) = (q : ℤ)) :
    ((homCochainComplex C).iCycles (Int.negSucc n + (((n + 1) + q : ℕ) : ℤ))).hom
        ((cyclesCup (diagApprox k G) φ (Int.negSucc n) (((n + 1) + q : ℕ) : ℤ)).hom
          ((tateNegClassHomCochainCycle A n x hx) ⊗ₜ[k]
            (tateCocycleClassHomCochainCycleGen B ((n + 1) + q) y hy)))
      = eqToHom (congrArg (fun d => (X).X d) hdeg)
          ≫ (Rep.diagonalHomEquiv k G q C).symm
              (Phi C q (tateNegCupCochain A B C φ (n + 1) q x (Psi B ((n + 1) + q) y))) := by
  rw [iCycles_cyclesCup_cochainCup, iCycles_tateNegClassHomCochainCycle,
    tateCocycleClassHomCochainCycleGen_iCycles,
    cochainCup_componentNeg_diagonalHomEquiv_eq_qgen A B C φ n x q y hdeg]

end CFT.Cup
