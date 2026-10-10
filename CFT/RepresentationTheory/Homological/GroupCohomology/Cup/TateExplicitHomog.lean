/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Properties

public import CFT.RepresentationTheory.Homological.TateCohomology.FinAppendContractNth


/-!
# Homogeneous-coordinate infrastructure for the negative Tate cup cocycle proof

This module collects the small, reusable bridging facts needed to attack the
residual x-side telescoping obligation of `groupCohomology.tateNegCupCochain_isCocycle`
(`CFT/Cup/TateExplicit.lean`, blueprint `cup:tate-explicit`, Prop. 2.14, case
`p ≤ -2`).

## Key observation

An equivariant value function `x : Rep.EquivariantValueFun A (Fin (n+1) → G)`
(the concrete complete-resolution cochain of `TateCohomology`) is, verbatim, a
*homogeneous* cochain in the sense of `groupCohomology.IsHomogeneous`: the diagonal
left-multiplication action `(g • s) i = g * s i` on the free basis tuples
`Fin (n+1) → G` is exactly the equivariance direction of `IsHomogeneous`.  This
was implicit in prior analyses of the residual goal but never recorded as a named
fact; it is the bridge that lets the project's homogeneous-cup machinery
(`groupCohomology.Phi`, `homogCup`, `Phi_homogCup`, `Phi_homogD`) act on the *first*
(complete-resolution) slot of the negative cup, not only the second slot.

Concretely, both slots of the negative Tate cup are homogeneous:
* the first slot `x` is homogeneous by `isHomogeneous_coe_equivariantValueFun`
  (below), and
* the second slot's homogeneous companion is `groupCohomology.Psi B N y` (which is
  homogeneous by `groupCohomology.isHomogeneous_Psi`).

This is the natural setting in which the boundary `C.ρ`/`B.ρ` actions that
obstruct a per-face reindex (see the parent task notes) telescope globally.
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct

namespace groupCohomology

-- Route P (p15-finite-refactor-2): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- PORT (PORT_STANDARD.md rule 1): the source enabled this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  The `[Finite G]`
-- hypothesis is per-declaration here (the `∑ h : G` sums of `sum_eq_sum_insertNth`,
-- `homog_rho_sum_insertNth`, `leadingFace_reindex` and `pairing_sum_insertNth_of_fiber_const`
-- need the enumeration already in the statement), so the same datum is declared as a named
-- `local instance` instead — `local`, so it does not leak downstream, and the same
-- `Fintype.ofFinite` enumeration everywhere in the file, as `CFT/Cup/DiagonalBasis.lean` does.
noncomputable local instance fintypeOfFiniteTateHomog (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G]

/-- **Equivariant value functions on basis tuples are homogeneous cochains.**

An element `x` of `Rep.EquivariantValueFun A (Fin (n+1) → G)` — a
`G`-equivariant function on the free `ℤ[G]`-basis tuples, i.e. the value-function
model of a complete-resolution cochain (`TateCohomology`) — satisfies the
homogeneous-cochain equivariance predicate `groupCohomology.IsHomogeneous A` directly.

The `G`-action on `Fin (n+1) → G` used by `Rep.ofMulAction`/`EquivariantValueFun`
is the diagonal left translation `(τ • s) i = τ * s i`, which is *definitionally*
the argument transformation `fun i => τ * s i` appearing in `IsHomogeneous`; so the
equivariance stored in `x.2` is literally `IsHomogeneous A (x : _)`.

This is the reindexing-free bridge that puts the first slot of the negative Tate
cup into the homogeneous framework alongside the second slot's `groupCohomology.Psi`.
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2); cup:homog-comparison (Lemma 2.2) -/
theorem isHomogeneous_coe_equivariantValueFun (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    IsHomogeneous A (n := n) (x : (Fin (n + 1) → G) → A) := by
  intro τ g
  have h := Rep.EquivariantValueFun.apply_smul x τ g
  -- `(τ • g) = fun i => τ * g i` holds pointwise by `rfl` (diagonal left action).
  rw [show (τ • g) = (fun i => τ * g i) from funext (fun _ => rfl)] at h
  exact h

omit [Group G] in
/-- **Insert-position reindexing of a sum over basis tuples.**

For any additive target `M`, any insert position `p : Fin (n+1)` and any
function `F` on the free basis tuples, the sum over all `τ : Fin (n+1) → G`
equals the double sum over an inserted coordinate `h : G` and a base tuple
`c : Fin n → G`, via `F (Fin.insertNth p h c)`.

This is exactly `Fin.insertNthEquiv (fun _ => G) p` (the bijection
`G × (Fin n → G) ≃ (Fin (n+1) → G)` that separates out the `p`-th coordinate)
transported through `Fintype.sum_prod_type`.  It is the reindexing that puts a
sum over `x`'s argument tuples into the `∑ p ∑ h`/`insertNth` shape consumed by
`TateCohomology.IsCompleteResolutionCocycle.insertNth_sum`, so it is the
reusable bridge between a face sum over `τ` and the complete-resolution
alternating `insertNth` sum.
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2) -/
theorem sum_eq_sum_insertNth {M : Type*} [AddCommMonoid M] [Finite G] (n : ℕ)
    (p : Fin (n + 1)) (F : (Fin (n + 1) → G) → M) :
    (∑ τ : Fin (n + 1) → G, F τ)
      = ∑ h : G, ∑ c : Fin n → G, F (Fin.insertNth p h c) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (n + 1) => G) p).sum_comp F,
    Fintype.sum_prod_type]
  rfl

omit [Group G] in
/-- **Constant tuple absorbs an `insertNth` of the same value.**

Inserting `a` at position `p` into the constant tuple `fun _ => a` is again the
constant tuple `fun _ => a`.  A small pointwise fact used to split an `insertNth`
of a scaled base through `Fin.insertNth_binop`. -/
theorem insertNth_const (n : ℕ) (p : Fin (n + 1)) (a : G) :
    (Fin.insertNth p a (fun _ : Fin n => a)) = fun _ => a := by
  funext j
  refine Fin.succAboveCases p ?_ ?_ j
  · rw [Fin.insertNth_apply_same]
  · intro k; rw [Fin.insertNth_apply_succAbove]

/-- **The boundary representation action factors out of an `insertNth` fiber sum.**

For a *homogeneous* cochain `f : (Fin (n+1) → G) → A` (`groupCohomology.IsHomogeneous`),
the left-translation of the base tuple `c` by a group element `g` is absorbed,
after summing over the inserted coordinate `h : G`, into the representation
action `A.ρ g`:

  `∑ h, f (insertNth p h (fun i => g * c i)) = A.ρ g (∑ h, f (insertNth p h c))`.

This is the precise "absorb the boundary `A.ρ`/`B.ρ` action into the degree-0
coordinate" step flagged in the parent task notes (`profinite-cup-1-1-1-1-3-1-3`,
RUN B): the reindex `h ↦ g * h` of the fiber, combined with homogeneity, turns a
translated `insertNth` fiber sum into `A.ρ g` applied to the untranslated fiber
sum.  Composed with `sum_eq_sum_insertNth` and
`TateCohomology.IsCompleteResolutionCocycle.insertNth_sum`, the alternating
`∑ p` combination then makes `A.ρ g` factor out of a vanishing sum.
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2) -/
theorem homog_rho_sum_insertNth (A : Rep k G) [Finite G] {n : ℕ}
    (f : (Fin (n + 1) → G) → A) (hf : IsHomogeneous A f)
    (g : G) (p : Fin (n + 1)) (c : Fin n → G) :
    (∑ h : G, f (Fin.insertNth p h (fun i => g * c i)))
      = A.ρ g (∑ h : G, f (Fin.insertNth p h c)) := by
  rw [map_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft g)
    (fun h : G => f (Fin.insertNth p h (fun i => g * c i)))]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  -- `insertNth p (g*h) (g•c) = fun j => g * insertNth p h c j` via `insertNth_binop`.
  have hbin : (Fin.insertNth p (g * h) (fun i => g * c i))
      = fun j => g * (Fin.insertNth (α := fun _ : Fin (n + 1) => G) p h c j) := by
    funext j
    refine Fin.succAboveCases p ?_ ?_ j
    · simp only [Fin.insertNth_apply_same]
    · intro k
      simp only [Fin.insertNth_apply_succAbove]
  simp only [Equiv.coe_mulLeft]
  rw [hbin, hf g (Fin.insertNth (α := fun _ : Fin (n + 1) => G) p h c)]

/-- **Seam/interior split of the alternating left-block contraction faces of an
appended cochain.**

The residual x-side goal of `tateNegCupCochain_isCocycle` (parent task
`profinite-cup-1-1-1-1-3-1-3`) contains the alternating sum of the `q`-differential's
left-block contraction faces
`∑_{a : Fin (j'+1)} (-1)^{a+1} • F (contractNth (castAdd (m+1) a) op (append b g))`,
where `b = τ.rev` is the length-`(n+1)` reversed cup index block (`j' = n`) and
`g` is the length-`(q+2)` argument tuple (`m = q+1`).  This face family does **not**
telescope per-face: the last index `a = Fin.last j'` is the *seam* face that merges
the last `b`-entry with the first `g`-entry (`contractNth_append_seam`), and only
that face carries the `g 0` boundary datum that combines with the leading
`C.ρ (g 0)` face of the differential; the remaining interior indices
`a = castSucc p` are pure `b`-block merges (`contractNth_append_left`).

This lemma performs exactly that separation, isolating the single seam face from
the `Fin j'`-indexed interior faces.  It is the reusable combinatorial step that
lets the parent match its leading `C.ρ (g 0)` face against the seam face and reduce
the interior faces to a homogeneous `insertNth` sum (via
`isHomogeneous_coe_equivariantValueFun`, `sum_eq_sum_insertNth`,
`homog_rho_sum_insertNth`, and
`TateCohomology.IsCompleteResolutionCocycle.insertNth_sum`).
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2) -/
theorem alternating_leftBlock_contraction_split {α : Type*} {M : Type*}
    [AddCommGroup M] [Module k M] {j' m : ℕ} (op : α → α → α)
    (b : Fin (j' + 1) → α) (g : Fin (m + 1) → α)
    (F : (Fin ((j' + 1) + m) → α) → M) :
    (∑ a : Fin (j' + 1), (-1 : k) ^ ((a : ℕ) + 1) •
        F (Fin.contractNth (Fin.castAdd (m + 1) a : Fin ((j' + 1) + (m + 1))) op
            (Fin.append b g : Fin ((j' + 1) + (m + 1)) → α)))
      = (∑ p : Fin j', (-1 : k) ^ ((p : ℕ) + 1) •
          F ((Fin.append (Fin.contractNth (Fin.castSucc p) op b) g) ∘
              (Fin.cast (show (j' + 1) + m = j' + (m + 1) by omega))))
        + (-1 : k) ^ (j' + 1) •
          F ((Fin.append (b ∘ Fin.castSucc)
              (Fin.cons (op (b (Fin.last j')) (g 0)) (fun i => g i.succ))) ∘
              (Fin.cast (show (j' + 1) + m = j' + (m + 1) by omega))) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [TateCohomology.contractNth_append_left, Fin.val_castSucc]
  · rw [Fin.val_last, TateCohomology.contractNth_append_seam]

/-- **Leading-face reindex for the negative Tate cup residual.**

The general-`n` analogue of the `hfirst` step in `tateNegOneCupCochain_isCocycle`
(the `j = 1` cup cocycle proof).  For a pairing `φ : A ⊗ B ⟶ C`, a *homogeneous*
first slot `x` (an equivariant value function, homogeneous by
`isHomogeneous_coe_equivariantValueFun`) and an arbitrary `B`-valued family `w`
indexed by the basis tuples, the boundary action `C.ρ g₀` on the τ-summed pairing
is absorbed — via `φ`-equivariance (`Rep.hom_comm_apply`, `Rep.tensor_ρ`) and the
homogeneity of `x` (turning `A.ρ g₀ (x τ)` into `x (g₀ • τ)`) followed by the
diagonal reindex `τ ↦ g₀ • τ` — into a `B.ρ g₀` action on `w` at the
inverse-translated tuple:

  `C.ρ g₀ (∑ τ, φ (x τ ⊗ w τ)) = ∑ τ, φ (x τ ⊗ B.ρ g₀ (w (fun i => g₀⁻¹ * τ i)))`.

This is the reusable step that lets the parent's residual match its leading
`C.ρ (g 0)` face against the seam / `B.ρ` boundary faces, all rewritten so that
the first slot `x` is evaluated on plain summation tuples `τ` (the shape on which
`sum_eq_sum_insertNth` + `IsCompleteResolutionCocycle.insertNth_sum` act).
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2) -/
theorem leadingFace_reindex (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) [Finite G] {n : ℕ}
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) (g0 : G)
    (w : (Fin (n + 1) → G) → B) :
    (C.ρ g0) (∑ τ : Fin (n + 1) → G, φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k] w τ))
      = ∑ τ : Fin (n + 1) → G,
          φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k] (B.ρ g0) (w (fun i => g0⁻¹ * τ i))) := by
  rw [map_sum]
  have hx := isHomogeneous_coe_equivariantValueFun A n x
  have step : ∀ τ : Fin (n + 1) → G,
      (C.ρ g0) (φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k] w τ))
        = φ.hom ((x : (Fin (n + 1) → G) → A) (fun i => g0 * τ i) ⊗ₜ[k] (B.ρ g0) (w τ)) := by
    intro τ
    rw [← Rep.hom_comm_apply]
    congr 1
    rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul, hx g0 τ]
  simp only [step]
  refine Fintype.sum_equiv
    (Equiv.piCongrRight (fun _ : Fin (n + 1) => Equiv.mulLeft g0)) _ _ (fun τ => ?_)
  have he : (fun i => g0⁻¹ *
      (Equiv.piCongrRight (fun _ : Fin (n + 1) => Equiv.mulLeft g0) τ) i) = τ := by
    funext i
    simp only [Equiv.piCongrRight_apply, Equiv.coe_mulLeft, Pi.map_apply]
    rw [inv_mul_cancel_left]
  rw [he]
  congr 2

/-- **Fiber-constant pairing collapse: pull the first slot out of an `insertNth` fiber sum.**

If, along the inserted coordinate `h : G` at position `p`, the `B`-valued second
slot `w (Fin.insertNth p h c)` is *independent of `h`* (equal to a fixed `wc`),
then summing the pairing `φ (x · ⊗ w ·)` over the fiber pulls the first slot out:

  `∑ h, φ (x (insertNth p h c) ⊗ w (insertNth p h c)) = φ ((∑ h, x (insertNth p h c)) ⊗ wc)`.

This is the endpoint step that connects the negative Tate cup residual to the
complete-resolution cocycle identity.  In the residual assembly (parent task
`profinite-cup-1-1-1-1-3-1-3`), each `contractNth`-merge face — after
`sum_eq_sum_insertNth` reindexes its `∑ τ` into `∑ h ∑ c` shape — has its
`y`-argument (the second slot) *contract away* the inserted coordinate `h` at the
merge position, so it is constant along the fiber; this lemma then extracts the
`∑ h, x (insertNth p h c)` factor, and the alternating `∑ p (-1)^p` combination of
those factors is exactly `IsCompleteResolutionCocycle.insertNth_sum A n x hx c = 0`
(so the whole alternating pairing vanishes without ever moving the merge onto `x`).
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2) -/
theorem pairing_sum_insertNth_of_fiber_const (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [Finite G] {n : ℕ} (x : (Fin (n + 1) → G) → A) (w : (Fin (n + 1) → G) → B)
    (p : Fin (n + 1)) (c : Fin n → G) (wc : B)
    (hw : ∀ h : G, w (Fin.insertNth p h c) = wc) :
    (∑ h : G, φ.hom (x (Fin.insertNth p h c) ⊗ₜ[k] w (Fin.insertNth p h c)))
      = φ.hom ((∑ h : G, x (Fin.insertNth p h c)) ⊗ₜ[k] wc) := by
  simp only [hw]
  rw [← map_sum, ← TensorProduct.sum_tmul]

/-- **Value of `Fin.succAbove` on the underlying natural number.**

A small arithmetic helper: `p.succAbove i` fixes the underlying value below the
hole `p` and shifts it up by one at or above the hole.  Used to reduce the
block-index identities in `homogD_homogCup` to `omega`. -/
-- PORT: kept although this module's own uses disappeared with the 139-line duplicate proof of
-- `homogD_homogCup` (which now specialises `groupCohomology.Properties.homogCup_leibniz`);
-- declarations
-- of `port-source` are not deleted by the port.  `val_succAbove_eq'` below is the variant the
-- remaining proofs use.
private theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  by_cases h : Fin.castSucc i < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, ite_eq_left]
    rwa [Fin.lt_def, Fin.val_castSucc] at h
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.val_succ, ite_eq_right]
    rw [Fin.lt_def, Fin.val_castSucc] at h; omega

/-- **Homogeneous cup Leibniz rule.**

The reusable telescoping identity that unblocks the residual x-side goal of
`groupCohomology.tateNegCupCochain_isCocycle`.  On homogeneous cochains the alternating
differential `homogD` satisfies the graded Leibniz rule with respect to the
homogeneous cup product `homogCup`:
```
∂(a ∪ b) = (∂a) ∪ b + (-1)^p • a ∪ (∂b).
```
All three homogeneous complexes here live on different (propositionally equal)
`Fin` index types — `Fin ((p+q)+2)`, `Fin ((p+1)+q+1)`, `Fin (p+(q+1)+1)` — so
the two right-hand-side cups are evaluated on the argument tuple reindexed by
`Fin.cast`.

The sign `(-1)^p` matches the chain-level cup Leibniz rule
`groupCohomology.cochainCup_leibniz`: this is its value-function shadow.  The proof
splits the `homogD` alternating sum of `homogCup a b` into an `a`-block and a
`b`-block (`Fin.sum_univ_add`); the `a`-block matches `(∂a) ∪ b` up to its
trailing *seam* term (the top face, split off by `Fin.sum_univ_castSucc`) and
the `b`-block matches `(-1)^p • a ∪ (∂b)` up to its leading seam term (the
bottom face, split off by `Fin.sum_univ_succ`); the two seam terms are the same
tensor with opposite signs and cancel.

Both slots of the negative Tate cup are homogeneous (the first by
`isHomogeneous_coe_equivariantValueFun`, the second's companion `Ψ y` by
`isHomogeneous_Psi`), so instantiating this lemma with `a := x`, `b := Ψ y`
makes both right-hand-side terms vanish (`∂x = 0` via
`IsCompleteResolutionCocycle.insertNth_sum`, `∂(Ψ y) = 0` via `Psi_d` and the
cocycle hypothesis on `y`); pushing the resulting `∂(x ∪ Ψ y) = 0` through `Φ`
(`Phi_homogD`, `Phi_homogCup`) and `φ` recovers the residual `L + S = 0`.
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2); cup:homog-comparison (Lemma 2.2) -/
theorem homogD_homogCup (A B : Rep k G) (p q : ℕ)
    (a : (Fin (p + 1) → G) → A) (b : (Fin (q + 1) → G) → B) :
    homogD (A ⊗ B) (p + q) (homogCup A B p q a b)
      = fun g' =>
          homogCup A B (p + 1) q (homogD A p a) b (fun i => g' (Fin.cast (by omega) i))
            + (-1 : k) ^ p •
              homogCup A B p (q + 1) a (homogD B q b) (fun i => g' (Fin.cast (by omega) i)) := by
  -- PORT (PORT_STANDARD.md rule 7): `port-source` proved this here from scratch in 139 lines,
  -- duplicating `groupCohomology.Properties.homogCup_leibniz` (same identity, stated
  -- at the level of
  -- functions instead of pointwise, and without the second `Fin.cast`, which is a cast along a
  -- definitional equality).  This module now imports `groupCohomology.Properties`
  -- (same import level, no
  -- cycle) and the duplicate proof is replaced by the specialisation.  Statement unchanged.
  funext g'
  have h := congrFun (homogCup_leibniz A B p q a b) g'
  simpa using h

/-- **Bridge (0a): the homogeneous differential kills `Ψ` of an inhomogeneous
cocycle.**  Since `Ψ` is a chain map (`Psi_d`), `homogD ∘ Ψ = Ψ ∘ d`; for an
inhomogeneous cocycle `y` (`d y = 0`) this gives `homogD (Ψ y) = Ψ 0 = 0`.  This
is the `b := Ψ y` half of the `homogD_homogCup` vanishing needed to discharge the
residual x-side goal of `tateNegCupCochain_isCocycle`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2); cup:homog-comparison (Lemma 2.2)
theorem homogD_Psi_eq_zero (B : Rep k G) (N : ℕ)
    (y : (Fin N → G) → B)
    (hy : (inhomogeneousCochains.d B N).hom y = 0) :
    homogD B N (Psi B N y) = 0 := by
  have h := congrArg (fun L : ((Fin N → G) → B) →ₗ[k] _ => L y) (Psi_d B N)
  simp only [LinearMap.comp_apply] at h
  rw [← h, hy, map_zero]

/-! ### Coface (`succAbove`-drop) interaction with `Fin.append`

The homogeneous differential `homogD` uses the *drop* coface
`fun j => g (i.succAbove j)`, not the `contractNth` merge of the inhomogeneous
differential.  The following lemmas evaluate a `succAbove`-drop of an appended
tuple `Fin.append r g` according to whether the dropped index lies in the left
(`r`) block or the right (`g`) block.  They are the coface analogues of the
`TateCohomology.contractNth_append_*` family and are exactly what is needed to
split `hy` (the homogeneous cocycle relation on `y`) applied to an appended tuple
into its `x`-block and `y`-block contributions in `tateNegCupCochain_isCocycle`
(case `p ≤ -2`). -/

private lemma val_succAbove_eq' {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    ((p.succAbove i : Fin (m + 1)) : ℕ)
      = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rcases lt_or_ge (Fin.castSucc i) p with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, ite_eq_left]
    simpa [Fin.lt_def, Fin.val_castSucc] using h
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ, ite_eq_right]
    simp only [Fin.le_def, Fin.val_castSucc] at h; omega

/-- Dropping a right-block index `natAdd (n+1) l` above a left-block index
`castAdd (q+1) i` leaves the left index untouched. -/
private lemma natAdd_succAbove_castAdd {n q : ℕ} (l : Fin (q + 2)) (i : Fin (n + 1)) :
    (Fin.natAdd (n + 1) l).succAbove (Fin.castAdd (q + 1) i)
      = Fin.castAdd (q + 2) i := by
  apply Fin.ext
  rw [val_succAbove_eq']
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  have := i.isLt; rw [ite_eq_left (by omega)]

/-- Dropping a right-block index above another right-block index acts by
`succAbove` within the right block. -/
private lemma natAdd_succAbove_natAdd {n q : ℕ} (l : Fin (q + 2)) (i : Fin (q + 1)) :
    (Fin.natAdd (n + 1) l).succAbove (Fin.natAdd (n + 1) i)
      = Fin.natAdd (n + 1) (l.succAbove i) := by
  apply Fin.ext
  simp only [val_succAbove_eq', Fin.val_natAdd]
  split_ifs <;> omega

/-- **`succAbove`-drop of a right-block index through `Fin.append`.**
Dropping the coordinate at right-block position `l` from `append r g` yields
`append r (g ∘ l.succAbove)`. -/
theorem append_succAbove_natAdd {α : Type*} {n q : ℕ}
    (r : Fin (n + 1) → α) (g : Fin (q + 2) → α) (l : Fin (q + 2)) :
    (Fin.append r (fun j => g (l.succAbove j)) : Fin ((n + 1) + (q + 1)) → α)
      = fun j => Fin.append r g ((Fin.natAdd (n + 1) l).succAbove j) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, natAdd_succAbove_castAdd, Fin.append_left]
  · rw [Fin.append_right, natAdd_succAbove_natAdd, Fin.append_right]

/-- **`succAbove`-drop of a left-block index through `Fin.append`.**
Dropping the coordinate at left-block position `l` from `append r g` yields
`append (r ∘ l.succAbove) g`. -/
theorem append_succAbove_castAdd {α : Type*} {n q : ℕ}
    (r : Fin (n + 1) → α) (g : Fin (q + 2) → α) (l : Fin (n + 1)) :
    (fun j : Fin ((n + 1) + (q + 1)) => Fin.append r g ((Fin.castAdd (q + 2) l).succAbove j))
      = fun j => Fin.append (fun i => r (l.succAbove i)) g
          (Fin.cast (by omega : (n + 1) + (q + 1) = n + (q + 2)) j) := by
  funext j
  -- value of the dropped index `(castAdd l).succAbove j`
  have hval : (((Fin.castAdd (q + 2) l).succAbove j : Fin ((n + 1) + (q + 2))) : ℕ)
      = if (j : ℕ) < (l : ℕ) then (j : ℕ) else (j : ℕ) + 1 := by
    rw [val_succAbove_eq']; simp [Fin.val_castAdd]
  have hcast : ((Fin.cast (by omega : (n + 1) + (q + 1) = n + (q + 2)) j : Fin (n + (q + 2))) : ℕ)
      = (j : ℕ) := Fin.val_cast _ _
  have hl : (l : ℕ) ≤ n := by have := l.isLt; omega
  rcases lt_or_ge (j : ℕ) n with hj | hj
  · -- source-left block (`j < n`)
    rw [TateCohomology.append_apply_of_lt r g _
      (by rw [hval]; split_ifs <;> omega)]
    rw [TateCohomology.append_apply_of_lt (fun i => r (l.succAbove i)) g _ (by rw [hcast]; omega)]
    congr 1
    apply Fin.ext
    -- BUMP (A.3-style): `simp only` now closes the goal outright.
    simp only [val_succAbove_eq', hcast, Fin.val_castAdd]
  · -- source-right block (`n ≤ j`)
    rw [TateCohomology.append_apply_of_ge r g _
      (by rw [hval]; split_ifs <;> omega)]
    rw [TateCohomology.append_apply_of_ge (fun i => r (l.succAbove i)) g _
      (by rw [hcast]; omega)]
    congr 1
    apply Fin.ext
    simp only [hval, hcast]
    split_ifs <;> omega

/-- **`hy`-split: the `g`-block coface sum of `y` on an appended tuple equals
minus (a sign times) the `x`-block coface sum.**

For a homogeneous cocycle `y` (`hy : homogD B ((n+1)+q) y = 0`) and any tuple
`W : Fin ((n+1)+(q+2)) → G`, applying the homogeneous-cocycle relation at `W` and
splitting the coface index into the first `n+1` positions (the `x`-block) and the
last `q+2` positions (the `g`-block, `Fin.sum_univ_add`) rearranges to isolate the
`g`-block sum.  In `tateNegCupCochain_isCocycle` (case `p ≤ -2`), `W = append τ.rev g`
and this is the step that consumes the entire `hy` hypothesis, leaving only the
`x`-block sum whose vanishing is the complete-resolution cocycle identity. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2)
theorem homogD_appendGBlock_eq_neg (B : Rep k G) (n q : ℕ)
    (y : (Fin ((n + 1) + (q + 1)) → G) → B) (hy : homogD B ((n + 1) + q) y = 0)
    (W : Fin ((n + 1) + (q + 2)) → G) :
    (∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) •
        y (fun j => W ((Fin.natAdd (n + 1) i).succAbove j)))
      = -((-1 : k) ^ (n + 1) • ∑ l : Fin (n + 1), (-1 : k) ^ (l : ℕ) •
          y (fun j => W ((Fin.castAdd (q + 2) l).succAbove j))) := by
  have hce : (n + 1) + (q + 2) = (n + 1) + q + 2 := by omega
  have h := congrFun hy W
  simp only [homogD, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
  -- reshape the coface index `Fin ((n+1)+q+2)` as `Fin ((n+1)+(q+2))`, split, and
  -- normalise the block index values (the `Fin.cast` on the `W`-argument stays but
  -- is definitionally the clean form).
  rw [← Fin.sum_congr' _ hce, Fin.sum_univ_add] at h
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at h
  -- pull the `(-1)^(n+1)` prefactor out of the `g`-block sum
  have hg2 : ∀ F : Fin (q + 2) → B,
      (∑ i : Fin (q + 2), (-1 : k) ^ ((n + 1) + (i : ℕ)) • F i)
        = (-1 : k) ^ (n + 1) • ∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) • F i := by
    intro F
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [smul_smul, ← pow_add])
  rw [hg2] at h
  -- `h : X + (-1)^(n+1) • g = 0` (both terms defeq to the clean forms), solve for `g`
  have h2 := congrArg (fun z => ((-1 : k) ^ (n + 1)) • z) h
  simp only [smul_add, smul_smul, smul_zero, ← pow_add] at h2
  rw [show (n + 1) + (n + 1) = 2 * (n + 1) from by ring, pow_mul] at h2
  simp only [neg_one_sq, one_pow, one_smul] at h2
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h2

/-! ### The x-free outer prism telescope (`cup:homog-comparison`)

This section proves the *outer prism telescope* of a single homogeneous cocycle
`w`, the x-free combinatorial core isolated from the (refuted) x-free per-`τ`
residue factorization of `cup-homog-normalization-homotopy-1`.  With
`b : Fin N → G` the reversed cup-index block, and

* `prismP b g := partialProd (append b ![g])`   (the P-endpoint),
* `prismQ b g := append b ![1, g]`               (the Q-endpoint),

the vertex-doubled staircase tuples `prismD b g i` (`i : Fin (N+2)`,
`Fin (N+3) → G`) glue the P-prefix of length `i+1` to the Q-suffix from index
`i`.  Applying the homogeneous-cocycle relation `homogD B (N+1) w = 0` at each
`prismD b g i` makes the full alternating double sum vanish; subtracting the two
near-diagonal cofaces (drops at positions `i`, `i+1`) leaves the explicit
off-diagonal remainder `prismOFF`, and the diagonal cofaces telescope across `i`
to `w (prismQ) - w (prismP)` (`prismDiag_telescope`).  Hence
`w (prismP) - w (prismQ) = prismOFF`.  Signs were machine-checked against an
`S₃` model for `N = 0,1,2,3` (see task notes SESSION 1). -/

/-- **P-endpoint of the outer prism.**  `prismP b g = partialProd (append b ![g])`.
For `b := fun j => τ j.rev` this is `P_{τ,g}` of `cup-homog-comparison`:
`P_0 = 1`, `P_{k+1} = b_0⋯b_k` for `k < N`, and `P_{N+1} = b_0⋯b_{N-1}·g`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
@[implicit_reducible]
def prismP {N : ℕ} (b : Fin N → G) (g : G) : Fin (N + 2) → G :=
  Fin.partialProd (Fin.append b ![g])

/-- **Q-endpoint of the outer prism.**  `prismQ b g = append b ![1, g]`, i.e.
the generator tuple `(b_0,…,b_{N-1}, 1, g)`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
@[implicit_reducible]
def prismQ {N : ℕ} (b : Fin N → G) (g : G) : Fin (N + 2) → G :=
  Fin.append b ![1, g]

/-- **Vertex-doubled staircase tuple.**  For `i : Fin (N+2)`,
`prismD b g i : Fin (N+3) → G` is the P-prefix of length `i+1` concatenated with
the Q-suffix from index `i`:
`prismD b g i l = P_l` for `l ≤ i` and `= Q_{l-1}` for `l > i`.  These are the
vertex-doubled prism tuples `D_i` whose alternating cofaces telescope.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
@[implicit_reducible]
def prismD {N : ℕ} (b : Fin N → G) (g : G) (i : Fin (N + 2)) : Fin (N + 3) → G :=
  fun l =>
    if h : (l : ℕ) ≤ (i : ℕ)
      then prismP b g ⟨l, by have := i.isLt; omega⟩
      else prismQ b g ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩

/-- **The explicit x-free off-diagonal remainder `OFF_{τ,g}`.**

The alternating sum over `i : Fin (N+2)` of the strictly-off-diagonal cofaces of
`prismD b g i` — written faithfully as the full alternating coface sum of
`prismD b g i` minus its two near-diagonal terms (drops at positions `i` and
`i+1`).  This is the x-free residue that the parent task
`cup-homog-normalization-homotopy-1` reorganises at the τ-summed level (option A,
via the x-sum `insertNth` reindex).
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
@[implicit_reducible]
noncomputable def prismOFF (B : Rep k G) {N : ℕ} (w : (Fin (N + 2) → G) → B)
    (b : Fin N → G) (g : G) : B :=
  ∑ i : Fin (N + 2), (-1 : k) ^ (i : ℕ) •
    ((∑ j : Fin (N + 3), (-1 : k) ^ (j : ℕ) •
        w (fun l => prismD b g i (j.succAbove l)))
      - ((-1 : k) ^ (i : ℕ) • w (fun l => prismD b g i (i.castSucc.succAbove l))
         + (-1 : k) ^ ((i : ℕ) + 1) • w (fun l => prismD b g i (i.succ.succAbove l))))

-- PORT (PORT_STANDARD.md rule 7, proof of 75 lines).  Is the length necessary?  Largely: the
-- content is the identification of the two near-diagonal faces of `prismD b g i` with the cut
-- tuples `C_i` and `C_{i+1}` (`hL`, `hR`), after which `Finset.sum_range_sub'` telescopes in four
-- lines.  `hL` and `hR` are each a `Fin`-index case split (below / above the hole) and are the
-- only bulky part.  Is there a general lemma to extract, or a construction to fix?  `hL` and `hR`
-- are the same computation at `i.castSucc` and `i.succ` and could be merged into one lemma
-- `drop_j (prismD b g i) = C_m` parameterised by the hole, but the two `Fin (N+3)` arithmetic
-- side conditions differ (`l < i` vs `l < i+1`), so the merged statement needs the hole *and* its
-- value as parameters and saves nothing; `prismD` itself is already the minimal construction (it
-- is now `@[implicit_reducible]`, which is what let the two `simp only [prismD]` steps stop being
-- a seam).  Is the strategy suboptimal or circular?  No: it is a plain telescope, it does not use
-- the cocycle hypothesis (that is `outerPrismTelescope`'s job), and nothing it cites depends on it.
/-- **Diagonal telescope of the outer prism (x-free, purely combinatorial).**

The alternating sum of the two near-diagonal cofaces (drops at positions `i` and
`i+1`) of `prismD b g i` telescopes across `i` to `w (prismQ) - w (prismP)`.
This is a pure tuple identity — it does *not* use the cocycle relation — driven
by `drop_i (prismD b g i) = drop_{i+1} (prismD b g (i-1))` and the endpoint
evaluations `drop_0 (prismD b g 0) = prismQ`,
`drop_{N+2} (prismD b g (Fin.last _)) = prismP`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem prismDiag_telescope (B : Rep k G) {N : ℕ}
    (w : (Fin (N + 2) → G) → B) (b : Fin N → G) (g : G) :
    (∑ i : Fin (N + 2), (-1 : k) ^ (i : ℕ) •
        ((-1 : k) ^ (i : ℕ) • w (fun l => prismD b g i (i.castSucc.succAbove l))
         + (-1 : k) ^ ((i : ℕ) + 1) • w (fun l => prismD b g i (i.succ.succAbove l))))
      = w (prismQ b g) - w (prismP b g) := by
  -- The cut tuple `C_m = (P_0,…,P_{m-1}, Q_m,…,Q_{N+1})`, packaged as `D m = w (C_m)`.
  set D := fun m : ℕ =>
      w (fun l => if (l : ℕ) < m then prismP b g l else prismQ b g l) with hD
  -- `L_i := drop_i (prismD b g i) = C_i`.
  have hL : ∀ i : Fin (N + 2),
      w (fun l => prismD b g i (i.castSucc.succAbove l)) = D (i : ℕ) := by
    intro i
    simp only [hD]
    congr 1
    funext l
    have hv : ((i.castSucc.succAbove l : Fin (N + 3)) : ℕ)
        = if (l : ℕ) < (i : ℕ) then (l : ℕ) else (l : ℕ) + 1 := by
      rw [val_succAbove_eq', Fin.val_castSucc]
    by_cases hlt : (l : ℕ) < (i : ℕ)
    · have hval : ((i.castSucc.succAbove l : Fin (N + 3)) : ℕ) = (l : ℕ) := by
        rw [hv, ite_eq_left hlt]
      rw [ite_eq_left hlt]
      simp only [prismD]
      rw [dite_eq_left (by rw [hval]; omega)]
      exact congrArg (prismP b g) (Fin.ext (by simp only [hval]))
    · have hval : ((i.castSucc.succAbove l : Fin (N + 3)) : ℕ) = (l : ℕ) + 1 := by
        rw [hv, ite_eq_right hlt]
      rw [ite_eq_right hlt]
      simp only [prismD]
      rw [dite_eq_right (by rw [hval]; omega)]
      exact congrArg (prismQ b g) (Fin.ext (by simp only [hval]; omega))
  -- `R_i := drop_{i+1} (prismD b g i) = C_{i+1}`.
  have hR : ∀ i : Fin (N + 2),
      w (fun l => prismD b g i (i.succ.succAbove l)) = D ((i : ℕ) + 1) := by
    intro i
    simp only [hD]
    congr 1
    funext l
    have hv : ((i.succ.succAbove l : Fin (N + 3)) : ℕ)
        = if (l : ℕ) < (i : ℕ) + 1 then (l : ℕ) else (l : ℕ) + 1 := by
      rw [val_succAbove_eq', Fin.val_succ]
    by_cases hlt : (l : ℕ) < (i : ℕ) + 1
    · have hval : ((i.succ.succAbove l : Fin (N + 3)) : ℕ) = (l : ℕ) := by
        rw [hv, ite_eq_left hlt]
      rw [ite_eq_left hlt]
      simp only [prismD]
      rw [dite_eq_left (by rw [hval]; omega)]
      exact congrArg (prismP b g) (Fin.ext (by simp only [hval]))
    · have hval : ((i.succ.succAbove l : Fin (N + 3)) : ℕ) = (l : ℕ) + 1 := by
        rw [hv, ite_eq_right hlt]
      rw [ite_eq_right hlt]
      simp only [prismD]
      rw [dite_eq_right (by rw [hval]; omega)]
      exact congrArg (prismQ b g) (Fin.ext (by simp only [hval]; omega))
  -- Endpoints: `C_0 = prismQ`, `C_{N+2} = prismP`.
  have hD0 : D 0 = w (prismQ b g) := by
    simp only [hD, Nat.not_lt_zero, ite_false]
  have hDlast : D (N + 2) = w (prismP b g) := by
    simp only [hD]; congr 1; funext l; rw [ite_eq_left l.isLt]
  -- Collapse each summand to `D i - D (i+1)` (signs: (-1)^(2i)=1, (-1)^(2i+1)=-1).
  have hstep : ∀ i ∈ (Finset.univ : Finset (Fin (N + 2))),
      (-1 : k) ^ (i : ℕ) •
          ((-1 : k) ^ (i : ℕ) • w (fun l => prismD b g i (i.castSucc.succAbove l))
           + (-1 : k) ^ ((i : ℕ) + 1) • w (fun l => prismD b g i (i.succ.succAbove l)))
        = D (i : ℕ) - D ((i : ℕ) + 1) := by
    intro i _
    rw [hL i, hR i, smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add]
    have e1 : (-1 : k) ^ ((i : ℕ) + (i : ℕ)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have e2 : (-1 : k) ^ ((i : ℕ) + ((i : ℕ) + 1)) = -1 := by
      rw [show (i : ℕ) + ((i : ℕ) + 1) = 2 * (i : ℕ) + 1 from by ring,
        pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [e1, e2, one_smul, neg_one_smul, ← sub_eq_add_neg]
  -- Telescope the resulting `∑ (D i - D (i+1))`.
  calc
    _ = ∑ i : Fin (N + 2), (D (i : ℕ) - D ((i : ℕ) + 1)) := Finset.sum_congr rfl hstep
    _ = ∑ m ∈ Finset.range (N + 2), (D m - D (m + 1)) :=
        Fin.sum_univ_eq_sum_range (fun m => D m - D (m + 1)) (N + 2)
    _ = D 0 - D (N + 2) := Finset.sum_range_sub' D (N + 2)
    _ = w (prismQ b g) - w (prismP b g) := by rw [hD0, hDlast]

/-- **The x-free outer prism telescope** `w (P_{τ,g}) - w (Q_{τ,g}) = OFF_{τ,g}`.

For a homogeneous cocycle `w` (`homogD B (N+1) w = 0`), with `b : Fin N → G` (in
the parent, `b := fun j => τ j.rev`) and `g : G`, the difference of `w` at the
P- and Q-endpoints equals the explicit off-diagonal remainder `prismOFF`.  The
proof consumes `hw0` at every vertex-doubled tuple `prismD b g i` (making the
full alternating double sum vanish, `hfull`), so `prismOFF` — the double sum
minus the near-diagonal terms — collapses to minus the diagonal telescope, which
is `prismDiag_telescope`.  Homogeneity of `w` (`hwh`) is available per the
deliverable but is not needed for the telescope itself.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem outerPrismTelescope (B : Rep k G) {N : ℕ}
    (w : (Fin (N + 2) → G) → B) (hwh : IsHomogeneous B w)
    (hw0 : homogD B (N + 1) w = 0) (b : Fin N → G) (g : G) :
    w (prismP b g) - w (prismQ b g) = prismOFF B w b g := by
  -- `hwh` (homogeneity of `w`) is part of the deliverable's statement but is not needed for
  -- the telescope; name it so that it counts as used, then drop it from the context.
  have _hwh := hwh
  clear hwh _hwh
  -- Each vertex-doubled inner sum is `(homogD B (N+1) w) (prismD b g i) = 0`.
  have hzero : ∀ i : Fin (N + 2),
      (∑ j : Fin (N + 3), (-1 : k) ^ (j : ℕ) •
          w (fun l => prismD b g i (j.succAbove l))) = 0 := by
    intro i
    have h := congrFun hw0 (prismD b g i)
    simpa only [homogD, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] using h
  -- `prismOFF` = (full double sum) − (diagonal double sum).
  have hOFF : prismOFF B w b g
      = (∑ i : Fin (N + 2), (-1 : k) ^ (i : ℕ) •
          (∑ j : Fin (N + 3), (-1 : k) ^ (j : ℕ) •
              w (fun l => prismD b g i (j.succAbove l))))
        - (∑ i : Fin (N + 2), (-1 : k) ^ (i : ℕ) •
            ((-1 : k) ^ (i : ℕ) • w (fun l => prismD b g i (i.castSucc.succAbove l))
             + (-1 : k) ^ ((i : ℕ) + 1) • w (fun l => prismD b g i (i.succ.succAbove l)))) := by
    simp only [prismOFF, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_sub]
  have hfull : (∑ i : Fin (N + 2), (-1 : k) ^ (i : ℕ) •
      (∑ j : Fin (N + 3), (-1 : k) ^ (j : ℕ) •
          w (fun l => prismD b g i (j.succAbove l)))) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [hzero i, smul_zero])
  rw [hOFF, hfull, zero_sub, prismDiag_telescope B w b g]
  abel

end groupCohomology
