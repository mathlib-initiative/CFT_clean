/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.TateExplicit
import CFT.Cup.TateExplicitHomog

/-!
# Negative-degree Tate cup: prismQ-representative toolkit

This module carries the reusable toolkit for the negative-degree Tate cup
(`cup:tate-explicit`, Prop. 2.14, `p ≤ -2`), built over an *arbitrary* homogeneous
`(m+3)`-cochain `w` (not tied to `Psi`): the fact that the `q = 1`/prismQ
representative is a genuine inhomogeneous cocycle (`prismQ_repr_isCocycle`), the
`x`-summed append/prism seam-collapse lemmas (`xSum_w_append_triple`,
`xSum_w_append_pair_eq`, `xSum_prismD_full_vanish`, `xSum_w_prismP_faceSplit`…),
and the `ρ`-coboundary shape lemmas (`xSum_rho_coboundary(_general)`).

## The two `partialProd`/`append` representatives, and the removed comparison

For `A B C : Rep k G`, `φ : A ⊗ B ⟶ C`, a complete-resolution cocycle `x`, and a
homogeneous cocycle `w` (`homogD w = 0`), the negative-degree cup construction
produces two Tate `1`-cochains from two tuple substitutions:

    a σ := ∑ τ, φ.hom (x τ ⊗ₜ w (Fin.partialProd (Fin.append τ.rev σ)))     -- q = 0 (P-side)
    b σ := ∑ τ, φ.hom (x τ ⊗ₜ w (Fin.append τ.rev (Fin.partialProd σ)))      -- q = 1 (Q-side)

**Only `b` (prismQ) is blueprint-faithful.**  `b = Φ C 1 (tateNegCupCochain … 1 x w)`
is a genuine inhomogeneous `1`-cocycle over an arbitrary `CommRing k`
(`prismQ_repr_isCocycle`).  The `q = 0` P-side `a` re-applies `Fin.partialProd` to
the *whole* absolute tuple — including the already-homogeneous reversed generator
block `τ.rev` — and is **not** a cocycle in general
(`tasks/sources/TATENEGCUP-INHOMOG-Q0-REFUTATION.md`); where it happens to be one
it represents a *different* Tate class than `b` over `ℤ`.

**Removed theorems (task `cup-negcup-repr-integral-discrepancy`).**  Earlier
sessions asserted `a` and `b` are cohomologous — `homogNormalization_PQ_isCoboundary`
(`∃ W, a - b = d⁰ W` under `d a = 0`) and the class-level
`homogNormalization_cup_comparison`.  Both are machine-check FALSE over `k = ℤ`
(evidence `tasks/sources/PQ-ISCOBOUNDARY-INTEGRAL-REFUTATION.md`,
`tasks/sources/PQ-CUP-COMPARISON-DIAGNOSIS.md`): on `G = C₂`, `A = triv`,
`B = C = sign`, `φ = ·` the difference `a - b = (0,1)` is a `d⁰`-coboundary only
where `2` is invertible.  Since `a` is simply not a Tate cup representative there
is no faithful comparison to restate; both theorems were unused leaves and are
removed (see the removal note at the bottom of this file).
-- blueprint.tex cup:homog-comparison (Lemma 2.2) / cup:tate-explicit (Prop. 2.14) -/

open CategoryTheory MonoidalCategory TensorProduct

namespace CFT.Cup

-- PORT (PORT_STANDARD.md rule 1): the source enabled this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  The same
-- `Fintype.ofFinite` datum is declared as a named `local instance` instead (scoped to this
-- file, no downstream leak), the idiom of `CFT/Cup/TateExplicit.lean` and
-- `CFT/Cup/TateExplicitHomog.lean`.
private noncomputable local instance instFintypeOfFiniteHomogNorm (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

omit [Finite G] in
/-- **`Φ` of a homogeneous cocycle is an inhomogeneous cocycle.**  If `w` is a
homogeneous `n`-cochain with `homogD B n w = 0`, then its inhomogeneous companion
`Phi B n w` satisfies `(inhomogeneousCochains.d B n) (Phi B n w) = 0`.  Immediate
from the chain-map property `Phi_homogD` and `hw0`.  This is the reusable fact
that `tateNegCupCochain_q0_class_eq_PhiPsi_q1`'s `hcoc` step reproves inline; it
is also the hypothesis under which the deferred residue lemma
`prismOFF_xSum_coboundary` becomes a `q = 0` vs `q = 1` `tateNegCupCochain`
comparison against a genuine inhomogeneous cocycle (see
`prismP_xSum_eq_tateNegCup`).
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem Phi_isCocycle_of_homogD_eq_zero (B : Rep k G) (n : ℕ)
    (w : (Fin (n + 1) → G) → B) (hwh : CFT.Cup.IsHomogeneous B w)
    (hw0 : CFT.Cup.homogD B n w = 0) :
    (inhomogeneousCochains.d B n).hom (Phi B n w) = 0 := by
  rw [← Phi_homogD B n w hwh, hw0, map_zero]

/-- **The prismQ / Φ-of-homogeneous-cup representative `Q` is an inhomogeneous
1-cocycle.**  For a complete-resolution cocycle `x` (`hx`) and a homogeneous cup
cocycle `w` (`hwh`, `hw0`), the inhomogeneous 1-cochain
`Q = Φ_C (tateNegCupCochain (n+1) 1 x w)` satisfies `d C 1 Q = 0`.

This is the corrected `p ≤ -2` inhomogeneous cup-cocycle deliverable (the naive
untwisted append/prismP representative `F` is machine-checked *not* a cocycle;
see `tasks/sources/PRISMOFF-COBOUNDARY-REFUTATION.md`).  `Q` is `Φ` of a
genuine *homogeneous* cocycle, so it is a cocycle by the chain-map property
`Phi_homogD`: `homogD C 1 (tateNegCupCochain (n+1) 1 x w) = 0` is the second
conjunct of `tateNegCupCochain_isCocycle`, and `Phi_isCocycle_of_homogD_eq_zero`
transports it across `Φ`.  Concretely `Q(g) = Φ C 1 H ![g] = H ![1, g]` is the
well-defined Tate cup representative (`prismQ_xSum_eq_tateNegCup`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2) / cup:homog-comparison (Lemma 2.2)
theorem prismQ_repr_isCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x)
    (w : (Fin ((n + 1) + 2) → G) → B)
    (hwh : CFT.Cup.IsHomogeneous B w)
    (hw0 : CFT.Cup.homogD B ((n + 1) + 1) w = 0) :
    (inhomogeneousCochains.d C 1).hom
        (CFT.Cup.Phi C 1
          (tateNegCupCochain A B C φ (n + 1) 1 (x : (Fin (n + 1) → G) → A) w)) = 0 := by
  have h := tateNegCupCochain_isCocycle A B C φ n x hx 1 w hwh hw0
  exact Phi_isCocycle_of_homogD_eq_zero C 1
    (tateNegCupCochain A B C φ (n + 1) 1 (x : (Fin (n + 1) → G) → A) w) h.1 h.2

/-- **`x`-summed append-triple (generator-tail) relation — the interior/seam
collapse tool for the normalization homotopy.**  For a homogeneous cocycle `w`
(`hw0 : homogD B (m+3) w = 0`) and a complete-resolution cocycle `x` (`hx`), the
`x`-summed alternating sum of `w` over the three faces obtained by dropping one
of the trailing generator coordinates `g' : Fin 3 → G` of
`Fin.append (fun a => τ a.rev) g'` vanishes:

    ∑_τ φ(x_τ ⊗ ∑_{i:Fin 3} (-1)^i • w (append τ.rev (g' ∘ i.succAbove))) = 0.

Proof: apply the homogeneous cocycle relation to `Fin.append (τ.rev) g'` and
split its cofaces into the left (reversed-index `x`-block) and right
(`g'`-block) families (`homogD_appendGBlock_eq_neg`); the right block is exactly
the stated three generator-tail faces (`append_succAbove_natAdd`), and it equals
(minus a sign times) the left `x`-block alternating sum, which vanishes after the
`τ`-sum by the complete-resolution cocycle identity (`tateNegCup_xBlock_vanish`).
This is the reusable seam/interior lemma isolated from the (refuted) `x`-free
per-`τ` route; the genuine `x`-cocycle content of the normalization homotopy
telescope factors through instances of this identity.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem xSum_w_append_triple (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C) (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (w : (Fin (m + 4) → G) → B) (hw0 : CFT.Cup.homogD B (m + 3) w = 0)
    (g' : Fin 3 → G) :
    (∑ τ : Fin (m + 2) → G,
        φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
          (∑ i : Fin 3, (-1 : k) ^ (i : ℕ) •
            w ((Fin.append (fun a : Fin (m + 2) => τ a.rev)
              (fun j : Fin 2 => g' (i.succAbove j)) : Fin (m + 2 + 2) → G))))) = 0 := by
  -- Per-τ: the three generator-tail faces = minus a sign times the `x`-block sum.
  have key : ∀ τ : Fin (m + 2) → G,
      (∑ i : Fin 3, (-1 : k) ^ (i : ℕ) •
          w ((Fin.append (fun a : Fin (m + 2) => τ a.rev)
              (fun j : Fin 2 => g' (i.succAbove j)) : Fin (m + 2 + 2) → G)))
        = -((-1 : k) ^ (m + 2) • ∑ l : Fin (m + 2), (-1 : k) ^ (l : ℕ) •
            w (fun j => Fin.append (fun a : Fin (m + 2) => τ a.rev) g'
              ((Fin.castAdd 3 l).succAbove j))) := by
    intro τ
    rw [show (∑ i : Fin 3, (-1 : k) ^ (i : ℕ) •
          w ((Fin.append (fun a : Fin (m + 2) => τ a.rev)
              (fun j : Fin 2 => g' (i.succAbove j)) : Fin (m + 2 + 2) → G)))
        = ∑ i : Fin 3, (-1 : k) ^ (i : ℕ) •
            w (fun j => Fin.append (fun a : Fin (m + 2) => τ a.rev) g'
              ((Fin.natAdd (m + 2) i).succAbove j))
        from Finset.sum_congr rfl (fun i _ => by
          rw [append_succAbove_natAdd (fun a : Fin (m + 2) => τ a.rev) g' i])]
    exact homogD_appendGBlock_eq_neg B (m + 1) 1 w hw0
      (Fin.append (fun a : Fin (m + 2) => τ a.rev) g')
  rw [show (∑ τ : Fin (m + 2) → G,
        φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
          (∑ i : Fin 3, (-1 : k) ^ (i : ℕ) •
            w ((Fin.append (fun a : Fin (m + 2) => τ a.rev)
              (fun j : Fin 2 => g' (i.succAbove j)) : Fin (m + 2 + 2) → G)))))
      = ∑ τ : Fin (m + 2) → G, -((-1 : k) ^ (m + 2) •
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
            (∑ l : Fin (m + 2), (-1 : k) ^ (l : ℕ) •
              w (fun j => Fin.append (fun a : Fin (m + 2) => τ a.rev) g'
                ((Fin.castAdd 3 l).succAbove j)))))
      from Finset.sum_congr rfl (fun τ _ => by
        rw [key τ, TensorProduct.tmul_neg, TensorProduct.tmul_smul, map_neg,
          map_smul])]
  rw [Finset.sum_neg_distrib, ← Finset.smul_sum,
    tateNegCup_xBlock_vanish A B C φ (m + 1) x hx 1 w g', smul_zero, neg_zero]

/-- **`x`-summed append-pair reduction — the two-generator tail sums are a
difference of one-variable values.**  For a homogeneous cocycle `w`
(`hw0`) and a complete-resolution cocycle `x` (`hx`), define the one-variable
family `f g := ∑_τ φ(x_τ ⊗ w (append τ.rev ![1, g]))` (the `q = 1` prismQ
endpoint sum).  Then every two-generator tail sum collapses to a difference:

    ∑_τ φ(x_τ ⊗ w (append τ.rev ![a, b])) = f b - f a.

This is the exact structural content of the append (Q-side / interior) block: the
full table of `Fin 2`-tail `x`-sums is pinned by the single one-variable family
`f`.  It is a direct corollary of `xSum_w_append_triple` (instantiated at
`g' = ![1, a, b]`, expanded via `Fin.sum_univ_three`), and is reusable wherever
an `append τ.rev ![·,·]` sum appears in the normalization-homotopy telescope
(e.g. the Q-endpoint `prismQ (τ.rev) g = append τ.rev ![1, g]` sum is exactly
`f g`).  Not a wrapper of the residue lemma: it consumes both `hx` and `hw0`
through the landed triple identity and stands alone.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem xSum_w_append_pair_eq (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C) (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (w : (Fin (m + 4) → G) → B) (hw0 : CFT.Cup.homogD B (m + 3) w = 0)
    (a b : G) :
    (∑ τ : Fin (m + 2) → G,
        φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
          w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![a, b] : Fin 2 → G))))
      = (∑ τ : Fin (m + 2) → G,
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
            w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![1, b] : Fin 2 → G))))
        - (∑ τ : Fin (m + 2) → G,
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
            w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![1, a] : Fin 2 → G)))) := by
  have h := xSum_w_append_triple A B C φ m x hx w hw0 (![1, a, b] : Fin 3 → G)
  -- Identify the three `Fin 2` tails of `![1, a, b]` obtained by dropping one
  -- coordinate: drop 0 ↦ ![a, b], drop 1 ↦ ![1, b], drop 2 ↦ ![1, a].
  have e0 : (fun j : Fin 2 => (![1, a, b] : Fin 3 → G) ((0 : Fin 3).succAbove j))
      = (![a, b] : Fin 2 → G) := by
    funext j; fin_cases j <;> rfl
  have e1 : (fun j : Fin 2 => (![1, a, b] : Fin 3 → G) ((1 : Fin 3).succAbove j))
      = (![1, b] : Fin 2 → G) := by
    funext j; fin_cases j <;> rfl
  have e2 : (fun j : Fin 2 => (![1, a, b] : Fin 3 → G) ((2 : Fin 3).succAbove j))
      = (![1, a] : Fin 2 → G) := by
    funext j; fin_cases j <;> rfl
  -- Expand the inner `∑ i : Fin 3` per `τ` into the three signed faces.
  rw [show (∑ τ : Fin (m + 2) → G,
        φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
          (∑ i : Fin 3, (-1 : k) ^ (i : ℕ) •
            w ((Fin.append (fun a : Fin (m + 2) => τ a.rev)
              (fun j : Fin 2 => (![1, a, b] : Fin 3 → G) (i.succAbove j)) :
                Fin (m + 2 + 2) → G)))))
      = (∑ τ : Fin (m + 2) → G,
            φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
              w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![a, b] : Fin 2 → G))))
          - (∑ τ : Fin (m + 2) → G,
              φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
                w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![1, b] : Fin 2 → G))))
          + (∑ τ : Fin (m + 2) → G,
              φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
                w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![1, a] : Fin 2 → G))))
      from ?_] at h
  · -- `h : X - Y + Z = 0`; conclude `X = Y - Z`.
    apply sub_eq_zero.mp
    rw [show (∑ τ : Fin (m + 2) → G,
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
            w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![a, b] : Fin 2 → G))))
        - ((∑ τ : Fin (m + 2) → G,
              φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
                w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![1, b] : Fin 2 → G))))
            - (∑ τ : Fin (m + 2) → G,
              φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
                w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![1, a] : Fin 2 → G)))))
        = (∑ τ : Fin (m + 2) → G,
            φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
              w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![a, b] : Fin 2 → G))))
          - (∑ τ : Fin (m + 2) → G,
              φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
                w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![1, b] : Fin 2 → G))))
          + (∑ τ : Fin (m + 2) → G,
              φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
                w (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (![1, a] : Fin 2 → G))))
        from by abel]
    exact h
  · -- The per-`τ` expansion of the three-term alternating face sum.
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
      pow_one, neg_one_sq, one_smul, neg_one_smul, e0, e1, e2, TensorProduct.tmul_add,
      TensorProduct.tmul_neg, map_add, map_neg]
    abel

omit [Finite G] in
/-- **P-side `partialProd` cocycle face split — the `contractNth` analog of
`homogD_appendGBlock_eq_neg`.**  For a *homogeneous* cochain `w`
(`hwh`) with `homogD B (N+1) w = 0` (`hw0`) and any tuple `T : Fin (N+2) → G`,
applying the homogeneous cocycle relation of `w` at the extended `partialProd`
tuple `Fin.partialProd T : Fin (N+3) → G` and rewriting each drop-face via
`Fin.partialProd_contractNth` gives the mixed leading/interior identity

    B.ρ (T 0) (w (partialProd (tail T)))
      + ∑_{a : Fin (N+2)} (-1)^{a+1} • w (partialProd (contractNth a (·*·) T)) = 0.

The `j = 0` (leading) drop-face of `partialProd T` is the left-multiplication
`fun l => T 0 * partialProd (tail T) l` (`Fin.partialProd_succ'`), absorbed into
`B.ρ (T 0)` by homogeneity of `w`; every interior drop-face `removeNth a.succ`
becomes `partialProd (contractNth a (·*·) T)` (`Fin.partialProd_contractNth`).

This is the exact P-side counterpart of the append-side split
`homogD_appendGBlock_eq_neg` (which uses `append_succAbove` *drop* faces), and it
is the step-(2) tool of task `cup-homog-normalization-homotopy-1-3-1-1`: the
reusable `partialProd_contractNth` face rewrite that the P-side of the
normalization-homotopy telescope needs.  It consumes both `hwh` and `hw0` and
stands alone (no `x`, no `φ`).

**Route caveat (recorded for the assembly).**  Unlike the append side, the
leading face here carries `B.ρ (T 0)` where, for `T = Fin.append (τ.rev) g''`,
`T 0 = τ.rev 0 = τ_{last}` *depends on `τ`*; so after pairing with `x_τ` and
summing, `leadingFace_reindex` (which requires a fixed group element `g₀`) does
*not* apply to this leading face directly — the `g`-coboundary of the P-side must
be produced by the vertex-doubled `prismD` structure (already discharged x-free
in `outerPrismTelescope`), not by a single-tuple cocycle relation.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem w_partialProd_cocycle_faceSplit (B : Rep k G) (N : ℕ)
    (w : (Fin (N + 2) → G) → B) (hwh : IsHomogeneous B w)
    (hw0 : homogD B (N + 1) w = 0) (T : Fin (N + 2) → G) :
    (B.ρ (T 0)) (w (Fin.partialProd (Fin.tail T)))
      + ∑ a : Fin (N + 2), (-1 : k) ^ ((a : ℕ) + 1) •
          w (Fin.partialProd (Fin.contractNth a (· * ·) T)) = 0 := by
  have h := congrFun hw0 (Fin.partialProd T)
  simp only [homogD, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
  rw [Fin.sum_univ_succ] at h
  rw [← h]
  congr 1
  · -- leading `j = 0` drop-face: left-multiplication absorbed into `B.ρ (T 0)`.
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
    have hface : (fun l => Fin.partialProd T (Fin.succ l))
        = (fun l => T 0 * Fin.partialProd (Fin.tail T) l) := by
      funext l; rw [Fin.partialProd_succ']
    rw [hface, ← hwh (T 0) (Fin.partialProd (Fin.tail T))]
  · -- interior `j = a.succ` drop-faces become `partialProd (contractNth a …)`.
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [Fin.val_succ]
    congr 2
    rw [show (fun l => Fin.partialProd T (a.succ.succAbove l))
          = Fin.partialProd (Fin.contractNth a (· * ·) T) from
        (Fin.partialProd_contractNth T a).symm]

/-- **The `x`-`prismP` residue as a `q = 0` Tate cup cochain.**  The `τ`-summed
pairing of `x` against `w` evaluated at the P-endpoint `prismP (τ.rev) g` is the
`q = 0` explicit negative-degree cup cochain of `x` against the inhomogeneous
companion `Phi B (m+3) w`, sliced at `![g]`.  Definitional (via
`tateNegCupCochain_apply`, `prismP = partialProd ∘ append`, and `Phi`).

Together with the `q = 1` Q-endpoint form
`F₁ ![1,g] = ∑_τ φ(x_τ ⊗ w (prismQ (τ.rev) g))` (`tateNegCupCochain_apply`) and
`Phi_isCocycle_of_homogD_eq_zero`, this recasts the deferred residue lemma
`prismOFF_xSum_coboundary` (after `outerPrismTelescope` + distribute) as: the
`q = 0` cup of `x` against the inhomogeneous cocycle `Phi B (m+3) w` and the
`q = 1` cup of `x` against the homogeneous `w` are cohomologous with an explicit
coboundary — the clean generator-coordinate form on which the seam-telescope
template `tateNegOneCupCochain_isCocycle` / `leadingFace_reindex` /
`alternating_leftBlock_contraction_split` acts (see task notes SESSION 6).
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem prismP_xSum_eq_tateNegCup (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : (Fin (m + 2) → G) → A) (w : (Fin (m + 4) → G) → B) (g : G) :
    (∑ τ : Fin (m + 2) → G,
        φ.hom (x τ ⊗ₜ[k] w (prismP (fun i => τ i.rev) g)))
      = tateNegCupCochain A B C φ (m + 2) 0 x (Phi B (m + 3) w) ![g] := by
  rw [tateNegCupCochain_apply]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rfl

/-- **The `x`-`prismQ` residue as a `q = 1` Tate cup cochain.**  The `τ`-summed
pairing of `x` against `w` evaluated at the Q-endpoint `prismQ (τ.rev) g` is the
`q = 1` explicit negative-degree cup cochain of `x` against the *homogeneous*
`w`, sliced at `![1, g]`.  Definitional (via `tateNegCupCochain_apply`,
`prismQ = append · ![1,g]`).

This is the Q-endpoint companion of `prismP_xSum_eq_tateNegCup`: together they
exhibit the two `τ`-summed prism residues (which `outerPrismTelescope` combines
into `∑_τ φ(x_τ ⊗ prismOFF …)`) as, respectively, the `q = 0` cup of `x` against
the inhomogeneous cocycle `Phi B (m+3) w` and the `q = 1` cup of `x` against the
homogeneous `w`.  Hence the deferred residue lemma `prismOFF_xSum_coboundary`
is, after `outerPrismTelescope` + distribute, exactly the clean
generator-coordinate comparison
`tateNegCupCochain … 0 x (Phi w) ![g] - tateNegCupCochain … 1 x w ![1,g]
= C.ρ g c - c` (see task notes SESSION 8).
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem prismQ_xSum_eq_tateNegCup (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : (Fin (m + 2) → G) → A) (w : (Fin (m + 4) → G) → B) (g : G) :
    (∑ τ : Fin (m + 2) → G,
        φ.hom (x τ ⊗ₜ[k] w (prismQ (fun i => τ i.rev) g)))
      = tateNegCupCochain A B C φ (m + 2) 1 x w ![1, g] := by
  rw [tateNegCupCochain_apply]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rfl

/-- **The `x`-`prismOFF` residue as a difference of `q = 0` and `q = 1` Tate cup
cochains (clean generator coordinates).**  Combining the two endpoint bridges
`prismP_xSum_eq_tateNegCup` / `prismQ_xSum_eq_tateNegCup` with the x-free
telescope `outerPrismTelescope` (which consumes `hwh`, `hw0`), the `τ`-summed
pairing of `x` against `prismOFF B w (τ.rev) g` is exactly

    tateNegCupCochain … 0 x (Phi B (m+3) w) ![g]
      - tateNegCupCochain … 1 x w ![1, g],

the clean comparison of the `q = 0` cup of `x` against the inhomogeneous cocycle
`Phi B (m+3) w` (a genuine inhomogeneous cocycle by
`Phi_isCocycle_of_homogD_eq_zero`) and the `q = 1` cup of `x` against the
homogeneous `w`.  This is the sorry-free entry-point rewrite for the seam
telescope of `prismOFF_xSum_coboundary`: after this identity the remaining
obligation is purely `∃ c, ∀ g, (q=0 cup)(g) - (q=1 cup)(g) = C.ρ g c - c`
(see task notes SESSION 6–9).
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem prismOFF_xSum_eq_tateNegCup_diff (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : (Fin (m + 2) → G) → A) (w : (Fin (m + 4) → G) → B)
    (hwh : CFT.Cup.IsHomogeneous B w) (hw0 : CFT.Cup.homogD B (m + 3) w = 0)
    (g : G) :
    (∑ τ : Fin (m + 2) → G, φ.hom (x τ ⊗ₜ[k] prismOFF B w (fun i => τ i.rev) g))
      = tateNegCupCochain A B C φ (m + 2) 0 x (Phi B (m + 3) w) ![g]
        - tateNegCupCochain A B C φ (m + 2) 1 x w ![1, g] := by
  rw [← prismP_xSum_eq_tateNegCup, ← prismQ_xSum_eq_tateNegCup,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [← outerPrismTelescope B w hwh hw0 (fun i => τ i.rev) g,
    TensorProduct.tmul_sub, map_sub]

/-- **`x`-summed full coface sum of each vertex-doubled prism tuple vanishes.**

For each vertex-double index `i`, the *full* alternating coface sum of the
staircase tuple `prismD (τ.rev) g i` is exactly `(homogD B (m+3) w)` evaluated at
`prismD (τ.rev) g i`, which is `0` pointwise by the homogeneous cocycle relation
`hw0`; hence its `τ`-summed pairing against `x` is `0`.

**Negative-result documentation (route pruning for the residual assembly).**
This closes the previously-open "option A / per-`prismD` reindex" suggestion for
`prismOFF_xSum_coboundary` (task `cup-homog-normalization-homotopy-1-3-1`, notes
SESSION 9 secondary option): since `prismOFF` is, per vertex `i`, the *full*
coface sum minus the two near-diagonal terms, and the full coface part vanishes
`x`-summed by this lemma, `∑_τ φ(x_τ ⊗ prismOFF …)` collapses `x`-free to
`∑_τ φ(x_τ ⊗ (w (prismP) - w (prismQ)))` (the near-diagonal telescope,
`prismDiag_telescope`).  So **no** coboundary primitive can be extracted by
reindexing `prismOFF`'s own coface structure — the `g`-coboundary content is
*not* present in `prismOFF` and must come from a separate application of the
homogeneous cocycle relation `hw0` at an extended `partialProd` tuple combined
with the complete-resolution cocycle relation `hx` (the S7 corrected P-side
telescope: `w_partialProd_cocycle_faceSplit` + `leadingFace_reindex` /
`homog_rho_sum_insertNth` + `IsCompleteResolutionCocycle.insertNth_sum`).
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem xSum_prismD_full_vanish (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : (Fin (m + 2) → G) → A)
    (w : (Fin (m + 4) → G) → B) (hw0 : CFT.Cup.homogD B (m + 3) w = 0)
    (g : G) (i : Fin (m + 4)) :
    (∑ τ : Fin (m + 2) → G, φ.hom (x τ ⊗ₜ[k]
        (∑ j : Fin (m + 5), (-1 : k) ^ (j : ℕ) •
          w (fun l => prismD (fun a => τ a.rev) g i (j.succAbove l))))) = 0 := by
  have hzero : ∀ τ : Fin (m + 2) → G,
      (∑ j : Fin (m + 5), (-1 : k) ^ (j : ℕ) •
        w (fun l => prismD (fun a => τ a.rev) g i (j.succAbove l))) = 0 := by
    intro τ
    have h := congrFun hw0 (prismD (fun a => τ a.rev) g i)
    simpa only [homogD, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] using h
  simp only [hzero, TensorProduct.tmul_zero, map_zero, Finset.sum_const_zero]

/-- **P-side entry identity for the seam telescope — the `x`-summed `prismP`
endpoint pairing in `contractNth`-face form.**  Applying the homogeneous cocycle
relation of `w` (`w_partialProd_cocycle_faceSplit`) at the *extended* tuple
`T := Fin.cons h (Fin.append (τ.rev) ![g])` (whose tail is exactly the
`prismP`-generating tuple `append (τ.rev) ![g]`, so `partialProd (tail T) =
prismP (τ.rev) g`), then pairing against `x_τ` and summing, expresses the
`x`-summed P-endpoint pairing (`B.ρ h`-twisted) as *minus* the `x`-sum of the
interior `contractNth` drop-faces:

    ∑_τ φ(x_τ ⊗ B.ρ h (w (prismP (τ.rev) g)))
      + ∑_τ φ(x_τ ⊗ ∑_{a} (-1)^{a+1} • w (partialProd (contractNth a (·*·) T))) = 0.

The identity is `x`-free per `τ` (each bracket is the `faceSplit` cocycle
relation, `= 0`), but it is the exact form the seam telescope consumes: it
converts the cumulative-`partialProd` P-endpoint `prismP` into an alternating sum
of `contractNth`-merge faces, on which the complete-resolution `insertNth`
reindex (`IsCompleteResolutionCocycle.insertNth_sum`, template
`tateNegCup_xBlock_vanish`) acts.  The free `B.ρ h` twist is carried so a later
assembly may absorb the `τ`-dependent leading element via the `ρ`-twisted fiber
sum (`homog_rho_sum_insertNth`) — cf. the route caveat on
`w_partialProd_cocycle_faceSplit`.  This is the P-side counterpart of the
append-side entry `xSum_w_append_triple`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem xSum_w_prismP_faceSplit (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : (Fin (m + 2) → G) → A)
    (w : (Fin (m + 4) → G) → B) (hwh : CFT.Cup.IsHomogeneous B w)
    (hw0 : CFT.Cup.homogD B (m + 3) w = 0)
    (g h : G) :
    (∑ τ : Fin (m + 2) → G,
        φ.hom (x τ ⊗ₜ[k] (B.ρ h) (w (prismP (fun i => τ i.rev) g))))
      + (∑ τ : Fin (m + 2) → G,
          φ.hom (x τ ⊗ₜ[k]
            (∑ a : Fin (m + 2 + 2), (-1 : k) ^ ((a : ℕ) + 1) •
              w (Fin.partialProd (Fin.contractNth a (· * ·)
                (Fin.cons h
                  (@Fin.append (m + 2) 1 G (fun i => τ i.rev)
                    (![g] : Fin 1 → G)))))))) = 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun τ _ => ?_)
  have hfs := w_partialProd_cocycle_faceSplit B (m + 2) w hwh hw0
    (Fin.cons h (@Fin.append (m + 2) 1 G (fun i => τ i.rev) (![g] : Fin 1 → G)))
  rw [Fin.cons_zero, Fin.tail_cons] at hfs
  -- Fold `partialProd (append (τ.rev) ![g])` back to `prismP (τ.rev) g` (defeq).
  have hfs' : (B.ρ h) (w (prismP (fun i => τ i.rev) g))
      + (∑ a : Fin (m + 2 + 2), (-1 : k) ^ ((a : ℕ) + 1) •
          w (Fin.partialProd (Fin.contractNth a (· * ·)
            (Fin.cons h
              (@Fin.append (m + 2) 1 G (fun i => τ i.rev)
                (![g] : Fin 1 → G)))))) = 0 := hfs
  rw [← map_add, ← TensorProduct.tmul_add, hfs', TensorProduct.tmul_zero, map_zero]

-- Leading `contractNth`-face folds on a `Fin.cons` live in Foundations as thin
-- corollaries of `contractNth_zero_cons`:
-- `CFT.Foundations.contractNth_zero_cons_apply` (pointwise `h`-twist form) and
-- `CFT.Foundations.contractNth_zero_cons_one` (degenerate `h = 1` collapse).
-- Consume those single-source lemmas here rather than a local copy.

/-- **P-side seam-telescope leading isolation.**  Isolating the `a = 0`
(leading) `contractNth` drop-face of the P-side entry identity
`xSum_w_prismP_faceSplit`: the `x`-summed `B.ρ h`-twisted `prismP` endpoint
pairing equals the `x`-sum of the explicit leading `h`-twist face
`Fin.cons 1 (fun i => h * prismP (τ.rev) g i.succ)` (obtained via
`partialProd_contractNth_zero_cons`) minus the `x`-sum of the remaining interior
`contractNth` drop-faces (`a = a'.succ`, `a' : Fin (m+3)`).

This is the on-route step (task `cup-homog-normalization-homotopy-1-3-1`, notes
SESSION 17 immediate-next-step) separating the seam (`h`-twist) face — the input
the `ρ`-twisted fiber sum `homog_rho_sum_insertNth` absorbs into the `C.ρ g`
coboundary — from the interior faces the complete-resolution `insertNth` reindex
collapses.  It consumes `xSum_w_prismP_faceSplit` (hence `hwh`, `hw0`) and the
Foundations lemma `partialProd_contractNth_zero_cons`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem xSum_w_prismP_faceSplit_leading (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : (Fin (m + 2) → G) → A)
    (w : (Fin (m + 4) → G) → B) (hwh : CFT.Cup.IsHomogeneous B w)
    (hw0 : CFT.Cup.homogD B (m + 3) w = 0)
    (g h : G) :
    (∑ τ : Fin (m + 2) → G,
        φ.hom (x τ ⊗ₜ[k] (B.ρ h) (w (prismP (fun i => τ i.rev) g))))
      = (∑ τ : Fin (m + 2) → G,
          φ.hom (x τ ⊗ₜ[k]
            w (Fin.cons 1 (fun i : Fin (m + 3) =>
                h * prismP (fun j => τ j.rev) g i.succ))))
        - (∑ τ : Fin (m + 2) → G,
            φ.hom (x τ ⊗ₜ[k]
              (∑ a : Fin (m + 3), (-1 : k) ^ ((a.succ : ℕ) + 1) •
                w (Fin.partialProd (Fin.contractNth a.succ (· * ·)
                  (Fin.cons h
                    (@Fin.append (m + 2) 1 G (fun i => τ i.rev)
                      (![g] : Fin 1 → G)))))))) := by
  have hsplit := xSum_w_prismP_faceSplit A B C φ m x w hwh hw0 g h
  have key : ∀ τ : Fin (m + 2) → G,
      (∑ a : Fin (m + 2 + 2), (-1 : k) ^ ((a : ℕ) + 1) •
        w (Fin.partialProd (Fin.contractNth a (· * ·)
          (Fin.cons h (@Fin.append (m + 2) 1 G (fun i => τ i.rev)
            (![g] : Fin 1 → G)))))) =
      (- w (Fin.cons 1 (fun i : Fin (m + 3) =>
            h * prismP (fun j => τ j.rev) g i.succ))
        + ∑ a : Fin (m + 3), (-1 : k) ^ ((a.succ : ℕ) + 1) •
            w (Fin.partialProd (Fin.contractNth a.succ (· * ·)
              (Fin.cons h (@Fin.append (m + 2) 1 G (fun i => τ i.rev)
                (![g] : Fin 1 → G)))))) := by
    intro τ
    rw [Fin.sum_univ_succ, CFT.Foundations.partialProd_contractNth_zero_cons]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul]
    rfl
  simp only [key, TensorProduct.tmul_add, TensorProduct.tmul_neg, map_add, map_neg] at hsplit
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsplit
  have h2 := eq_neg_of_add_eq_zero_left hsplit
  rw [h2]; abel

/-- **`C.ρ g` coboundary manufacture for a `τ`-summed pairing (the leading-face
reindex, packaged in coboundary form).**  For a homogeneous second slot `w` and
*any* `g`-independent tuple family `V`, the inhomogeneous coboundary
`C.ρ g c - c` of the primitive `c := ∑_τ φ(x_τ ⊗ w (V τ))` equals the `τ`-summed
pairing of `x` against the *difference* `w (g • V (g⁻¹ • τ)) - w (V τ)`.

This is exactly the representation-theoretic step (`φ`-equivariance + homogeneity
of `x` + the diagonal reindex `τ ↦ g • τ`, i.e. `leadingFace_reindex`, followed
by pushing `B.ρ g` into `w`'s argument via `hwh`) that manufactures the
generator action `C.ρ g` on a `τ`-sum.  It isolates that (routine but non-trivial)
manufacture from the genuine `x`-cocycle *tuple* combinatorics: with this lemma,
discharging `prismOFF_xSum_coboundary` reduces to finding a single `g`-independent
tuple family `V` whose associated difference sum reproduces the outer-prism
difference — no `C.ρ`/`Ψ`/`Φ` manipulation left.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem xSum_rho_coboundary (A B C : Rep k G) (φ : A ⊗ B ⟶ C) {m : ℕ}
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (w : (Fin (m + 4) → G) → B) (hwh : CFT.Cup.IsHomogeneous B w)
    (V : (Fin (m + 2) → G) → (Fin (m + 4) → G)) (g : G) :
    (C.ρ g) (∑ τ : Fin (m + 2) → G,
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k] w (V τ)))
        - (∑ τ : Fin (m + 2) → G,
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k] w (V τ)))
      = ∑ τ : Fin (m + 2) → G,
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
            (w (fun j => g * V (fun i => g⁻¹ * τ i) j) - w (V τ))) := by
  rw [leadingFace_reindex A B C φ (n := m + 1) x g (fun τ => w (V τ)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [(hwh g (V (fun i => g⁻¹ * τ i))).symm, TensorProduct.tmul_sub, map_sub]

/-- **`C.ρ g` coboundary manufacture for a `τ`-summed pairing — general primitive
form.**  The primitive-shape generalization of `xSum_rho_coboundary`: for *any*
`B`-valued family `ζ : (Fin (m+2) → G) → B` (not required to factor as `w ∘ V`
for a tuple family `V`), the inhomogeneous coboundary `C.ρ g c - c` of the
primitive `c := ∑_τ φ(x_τ ⊗ ζ τ)` equals the `τ`-summed pairing of `x` against
the difference `B.ρ g (ζ (g⁻¹ • τ)) - ζ τ`:

    C.ρ g (∑_τ φ(x_τ ⊗ ζ τ)) - ∑_τ φ(x_τ ⊗ ζ τ)
      = ∑_τ φ(x_τ ⊗ (B.ρ g (ζ (fun i => g⁻¹ * τ i)) - ζ τ)).

This is `leadingFace_reindex` packaged in coboundary form and is strictly more
general than `xSum_rho_coboundary` (which is the `ζ := fun τ => w (V τ)` special
case, then folded through homogeneity of `w`).  It removes an *unnecessary
restriction* recorded as the sole obstruction in task
`cup-homog-normalization-homotopy-1-3-1-1`: the P-endpoint `prismP (τ.rev) g` is
a **cumulative** partialProd, so *no* `g`-independent tuple family `V` reproduces
it termwise under the diagonal reindex `τ ↦ g • τ` — hence the coboundary
primitive `c` of the P-side residue is **not** of the form `∑_τ φ(x_τ ⊗ w (V τ))`
for a single `V`.  The correct primitive is a *linear combination of `w`-values*
(read off the `prismD` staircase of `prismOFF`), i.e. `ζ τ` is a sum of terms
`(-1)^… • w (…)`, which this general form accommodates directly (`ζ` arbitrary in
`B`), whereas the `w ∘ V` form of `xSum_rho_coboundary` cannot.  Use this general
form for the P-side assembly of `prismOFF_xSum_coboundary`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) -/
theorem xSum_rho_coboundary_general (A B C : Rep k G) (φ : A ⊗ B ⟶ C) {m : ℕ}
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (ζ : (Fin (m + 2) → G) → B) (g : G) :
    (C.ρ g) (∑ τ : Fin (m + 2) → G,
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k] ζ τ))
        - (∑ τ : Fin (m + 2) → G,
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k] ζ τ))
      = ∑ τ : Fin (m + 2) → G,
          φ.hom ((x : (Fin (m + 2) → G) → A) τ ⊗ₜ[k]
            ((B.ρ g) (ζ (fun i => g⁻¹ * τ i)) - ζ τ)) := by
  rw [leadingFace_reindex A B C φ (n := m + 1) x g ζ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [TensorProduct.tmul_sub, map_sub]

/- **(REMOVED — unfaithful comparison) `homogNormalization_PQ_isCoboundary`,
`homogNormalization_cup_comparison`.**

Both theorems asserted that the `q = 0` P-side representative
`a σ = ∑_τ φ(x_τ ⊗ w (partialProd (append τ.rev σ)))` and the `q = 1` Q-side
representative `b σ = ∑_τ φ(x_τ ⊗ w (append τ.rev (partialProd σ)))` are
cohomologous — `homogNormalization_PQ_isCoboundary` claimed `∃ W, a - b = d⁰ W`
(under `d a = 0`), and `homogNormalization_cup_comparison` claimed the two Tate
cocycle classes coincide.  Both are **machine-check FALSE over `k = ℤ`** (task
`cup-negcup-repr-integral-discrepancy`; evidence
`tasks/sources/PQ-ISCOBOUNDARY-INTEGRAL-REFUTATION.md`,
`tasks/sources/PQ-CUP-COMPARISON-DIAGNOSIS.md`).  On the witness `m = 0`,
`G = C₂`, `A = triv`, `B = C = sign`, `φ = ·`, with `x(0,1)=x(1,0)=1` else `0`
and `w(0,1,0,1)=-1`, `w(1,0,1,0)=1` else `0`, every hypothesis holds over `ℤ`
(equivariance, `insertNth_sum`, `homogD = 0`, and `d a = 0` since `a = (0,0)`),
yet `a - b = (0,1)` which under the sign action is a `d⁰`-coboundary only over a
ring where `2` is invertible (needs `W = -1/2`).

**Diagnosis (which object is unfaithful).**  The `q = 0` P-side representative
`a` (= the raw-`y` `tateNegCupCochain … 0` under the `Fin.partialProd` of the
*whole* absolute tuple) is the unfaithful object: it is **not** a genuine
inhomogeneous cocycle in general (`tasks/sources/TATENEGCUP-INHOMOG-Q0-REFUTATION.md`),
and even where it happens to be one (the sign witness above) it represents a
*different* Tate class than `b` over `ℤ` (`Ĥ¹(C₂, ℤ_sign) = ℤ/2`: `a` represents
`0`, `b` the nonzero class).  The blueprint-faithful negative-degree Tate cup
representative is the `q = 1` Q-side `b` (= `Φ C 1 (tateNegCupCochain … 1 x w)`),
which is a genuine inhomogeneous cocycle over an arbitrary `CommRing k`
(`prismQ_repr_isCocycle`, above; `tasks/sources/PRISMOFF-COBOUNDARY-REFUTATION.md`
fact 3).  `Fin.partialProd` must be applied only to the homogeneous `σ`-block
(as in `b`), never re-applied to the already-homogeneous reversed generator block
`τ.rev` (as `a` erroneously does).

**Consequence.**  There is no faithful `a ~ b` comparison to restate: `a` is
simply not a Tate cup representative.  The two theorems were leaves (their only
consumer, `tateNegCupCochain_q0_class_eq_PhiPsi_q1` in `CFT/Cup/TateNegCupClass.lean`,
was itself an unused leaf, and the live descent path `tateδ_shiftDown_tateNegClass_cup_q0`
was already rewired — redesign-2-1-2 — to land on the faithful `q = 1`/prismQ
representative `b`, never the raw-`y` `q = 0` object).  They are therefore
removed rather than restated, and the discharge task
`cup-homog-normalization-homotopy-1-3-1-3-1-1` is dropped (nothing false remains
to prove).  The genuine content of blueprint `cup:homog-comparison` (Lemma 2.2) /
`cup:tate-explicit` (Prop. 2.14, `p ≤ -2`) survives as `prismQ_repr_isCocycle`
and the explicit-cup formula `tateCup_explicit_pNeg_q0`
(`CFT/Cup/TateNegCupClass.lean`), which use only `b`.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) / cup:tate-explicit (Prop. 2.14) -/

end CFT.Cup
