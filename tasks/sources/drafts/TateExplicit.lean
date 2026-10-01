/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Basic
import CFT.Cup.TateExplicitHomog
import CFT.Cup.Cohomology
import CFT.Cup.ChangeOfGroup
import CFT.Cup.Tate
import CFT.Cup.TateComparison
import CFT.Foundations.TateGroupCohomologyDelta
import CFT.Foundations.TateConnectingReprNeg
import CFT.Foundations.TateConnectingReprNegGeneralClass
import CFT.Foundations.TateNegModel
import CFT.Cup.TateNegTwoChainRepr
import CFT.Cup.TateNegTwoDiagonalValue
import CFT.Cup.TateNegTwoFirstFactor
import CFT.Cup.TateNegOneExt
import CFT.Cup.TateNegOneTargetFactor
import CFT.Cup.TateCupGeneralRepr
import CFT.Cup.TateCupCochainDefs
import CFT.Cup.TateNegChainRepr
import CFT.Cup.TateNegCupCochainICycles
import CFT.Cup.DegreeZeroCModelBridge
import CFT.Foundations.Corestriction
import CFT.Foundations.TateConnectingRepr

/-!
# Explicit inhomogeneous cochain formulas for the Tate cup product (`cup:tate-explicit`)

This module scaffolds the explicit cochain description of the Tate cup product
`CFT.Cup.tateCup` in low degrees, blueprint `\label{cup:tate-explicit}`. The full
statement splits into three disjoint branches (`p > 0`, `p = 0`, `p = -1`), each
using distinct representative API; this file contributes all three: the
**`p > 0`**, **`p = 0`** and **`p = -1`** branches.

## The `p > 0` branch

For `p ≥ 1` and `q ≥ 1` the two extremal degrees are ordinary, so the Tate cup is
determined by the ordinary cohomology-level cup product `CFT.Cup.cupH` through the
Tate/ordinary identification `CFT.Foundations.tateCohomologyIsoGroupCohomology`
(`Ĥⁿ ≅ Hⁿ`, `n ≥ 1`). Concretely, for classes `α ∈ Ĥᵖ(G, A)`, `β ∈ Ĥᵍ(G, B)`,
`tateCup A B C φ p q (α ⊗ β)` corresponds, under `Ĥ ≅ H` in degrees `p`, `q`,
`p + q`, to `φ_*(cupH A B p q ᾱ β̄)` — where `φ_*` is the map on `H^{p+q}` induced
by the pairing `φ : A ⊗ B ⟶ C` (`groupCohomology.functor`), `cupH` lands in
`H^{p+q}(G, A ⊗ B)`. The explicit inhomogeneous cochain
`(x∪y)(σ₁…σ_{p+q}) = x(σ₁…σ_p) ⊗ σ₁⋯σ_p·y(σ_{p+1}…σ_{p+q})` is precisely the
representative computed by `cupH` (`cupH_π_π`, `CFT.Cup.cupCochain`).
Proof deferred to `cup-13`.

## The `p = 0` branch

For a finite group `G`, an invariant `x ∈ Aᴳ` representing a class `x̄ ∈ Ĥ⁰(G, A)`,
and an inhomogeneous `q`-cocycle `y ∈ Zᵍ(G, B)` (with `q ≥ 1`) representing
`ȳ ∈ Hᵍ(G, B)`, the Tate cup `x̄ ∪ ȳ ∈ Ĥᵍ(G, C)` is represented by the explicit
cochain
```
(x ∪ y)(σ₁,…,σ_q) = x ⊗ y(σ₁,…,σ_q)
```
composed with the pairing `φ : A ⊗ B ⟶ C`. This is the `p = 0` specialization of
`CFT.Cup.cupCochain` (the `σ₁⋯σ_p` twisting prefix is trivial when `p = 0`).

The proof is deferred to `cup-13`.

## The `p = -1` branch

For `q ≥ 1` and `x ∈ ₙA = ker(N_G : A → A)` representing
`x̄ ∈ Ĥ⁻¹(G, A) = ₙA / I_G A` (blueprint `foundations:tate-def`),
```
(x ∪ y)(σ₁, …, σ_{q-1}) = Σ_{σ ∈ G} σ·x ⊗ σ·y(σ⁻¹, σ₁, …, σ_{q-1}),
```
where the `σ(·)` action is the diagonal action on `A ⊗ B` and the result is pushed
through the pairing `φ : A ⊗ B ⟶ C` into `C^{q-1}(G, C)`.

## Reuse

* `x̄ ∈ Ĥ⁰` from `x ∈ Aᴳ`: `(groupCohomology.H0Iso A).inv` (`Aᴳ ≅ H⁰`) then
  `CFT.Foundations.tateH0ToTateZero A : H⁰ ⟶ Ĥ⁰`.
* `ȳ ∈ Ĥᵍ` from `y ∈ Zᵍ`: `groupCohomology.cocyclesMk` + `groupCohomology.π`
  then `(CFT.Foundations.tateCohomologyIsoGroupCohomology B q).inv`.
* The output cochain is `CFT.Cup.cupCochain A B 0 q` composed with `φ.hom`.
* `p = -1`: consumes `CFT.Cup.tateCup` and the Tate isos
  `tateCohomologyNegOneIso`, `tateCohomologyIsoGroupCohomology`,
  `tateCohomologyIsoNormQuotient`, `tateH0ToTateZero`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`; Mathlib's root `tateCohomology(Functor)`
-- (which replace the retired `CFT.Foundations` abbrevs) take `[Fintype _]`.  A named
-- `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/Foundations/TateGroupIso.lean`).
private noncomputable local instance instFintypeOfFiniteLocal (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-! ## The explicit `p = -1` cochain -/

/-- The explicit inhomogeneous `(q-1)`-cochain representing `x̄ ∪ ȳ` in the
`p = -1` branch of blueprint `cup:tate-explicit`.  Writing `q = m + 1` (so
`m = q - 1`), for `x ∈ A` (intended: `x ∈ ₙA = ker N_G`) and an inhomogeneous
`q`-cochain `y : (Fin (m+1) → G) → B`, this is
```
σ ↦ Σ_{τ ∈ G} φ.hom (τ·x ⊗ τ·y(τ⁻¹, σ₁, …, σ_m)),
```
with the diagonal `G`-action on both tensor factors, pushed through the pairing
`φ : A ⊗ B ⟶ C`.  The `Fin.cons τ⁻¹ σ` prepends `τ⁻¹` as the new leading
argument, realising the `(σ⁻¹, σ₁, …, σ_{q-1})` tuple with the correct index
shift. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -1)
noncomputable def tateNegOneCupCochain (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (x : A) (y : (Fin (m + 1) → G) → B) : (Fin m → G) → C :=
  fun σ => ∑ τ : G, φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y (Fin.cons τ⁻¹ σ)))

@[simp]
theorem tateNegOneCupCochain_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (x : A) (y : (Fin (m + 1) → G) → B) (σ : Fin m → G) :
    tateNegOneCupCochain A B C φ m x y σ =
      ∑ τ : G, φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y (Fin.cons τ⁻¹ σ))) :=
  rfl

/-- **Coefficient functoriality of `tateNegOneCupCochain`.** Post-composing the
explicit `p = -1` cup cochain (coefficient leg `φ : A ⊗ B ⟶ C`) with a further
coefficient map `ψ : C ⟶ C'` is the same explicit cup cochain with the composed
pairing `φ ≫ ψ` as its coefficient leg — the `A`/`B` legs never touch the
`C`-slot, so `ψ` slides through the finite sum (`tateNegOneCupCochain_apply` +
`map_sum`). Used in the coefficient-functoriality step of the `i = -1`
finite-layer cup homology agreement. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1) — coefficient functoriality
theorem tateNegOneCupCochain_map (A B C C' : Rep k G) (φ : A ⊗ B ⟶ C) (ψ : C ⟶ C')
    (m : ℕ) (x : A) (y : (Fin (m + 1) → G) → B) :
    (fun σ => ψ.hom (tateNegOneCupCochain A B C φ m x y σ))
      = tateNegOneCupCochain A B C' (φ ≫ ψ) m x y := by
  funext σ
  simp only [tateNegOneCupCochain_apply, map_sum, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]

/-- **The degree-`(-2,1)` boundary contraction element.**  The explicit
representative in `C` of the low-degree Tate cup
`Ĥ⁻²(G,A) × Ĥ¹(G,B) → Ĥ⁻¹(G,C)` (blueprint `cup:tate-explicit`, Prop. 2.14, case
`p ≤ -2` with target degree `i + N = -1`).  This is the corner not covered by
`tateNegCupCochain` (whose target degree is positive): here both extremal degrees
are negative/mixed and the governing diagonal component is `φ_{-2,1}`, i.e.
`phiNegPos 1 1` in the family `phiNegPos p q = φ_{-p-q, p}` (`p = q = 1`), **not**
`phiMinusPlus`.

The shape is read off from `phiNegPos_hom_mixedDomainIso_inv_single` specialized
to `p = q = 1` (CFT/Cup/DiagonalSeamSubstrate.lean ~155): on the `X_{-1}`
generator single `σ` (taken here to be the canonical basis tuple
`σ = (1) : Fin 1 → G`, whose value reads off the `Ĥ⁻¹ ≅ ₙC/I_G C`
representative), `φ_{-2,1}` expands into the finite sum over `t : Fin 1 → G` of
pure tensors
```
  X_{-2}-factor  (single (fun i => Fin.append σ t (finCongr (Nat.add_comm 1 1) i)) 1)
  ⊗ X_1-factor   (single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 σ)) 1).
```
The first (`X_{-2}`) factor is paired against the complete-resolution 2-cochain
`x` (an equivariant value function on `Fin 2 → G` basis tuples), evaluated on the
negative basis tuple `Fin.append σ t`.  The second (`X_1`) factor is homogeneous
(`Fin 2 → G`), so the inhomogeneous 1-cocycle `y` is converted to its homogeneous
form via the degree-`(-1)` dictionary of the `cup:tate-explicit` proof
(blueprint.tex ~line 2049 / ~790), which is exactly `CFT.Cup.Psi B 1`
(`(Ψ y)(g₀,g₁) = g₀ · y(g₀⁻¹g₁)`).  Applying `φ.hom` to each pure tensor and
summing gives the contraction element in `C`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1; φ_{-2,1} = phiNegPos
-- 1 1)
noncomputable def tateNegTwoQ1CupElement (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G)) (y : (Fin 1 → G) → B) : C :=
  ∑ t : Fin 1 → G,
    φ.hom
      ((x : (Fin 2 → G) → A)
            (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) t
              (finCongr (Nat.add_comm 1 1) i))
        ⊗ₜ[k]
        Psi B 1 y
          (Fin.snoc (fun j : Fin 1 => t j.rev)
            (sigmaLast 1 (fun _ : Fin 1 => (1 : G)))))

@[simp]
theorem tateNegTwoQ1CupElement_def (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G)) (y : (Fin 1 → G) → B) :
    tateNegTwoQ1CupElement A B C φ x y =
      ∑ t : Fin 1 → G,
        φ.hom
          ((x : (Fin 2 → G) → A)
                (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) t
                  (finCongr (Nat.add_comm 1 1) i))
            ⊗ₜ[k]
            Psi B 1 y
              (Fin.snoc (fun j : Fin 1 => t j.rev)
                (sigmaLast 1 (fun _ : Fin 1 => (1 : G))))) :=
  rfl

/-- **Norm-kernel membership from vanishing of the norm sum (reverse direction).**
The converse packaging companion of `sum_rho_eq_zero_of_normCoinvariants_eq_zero`:
if the norm `∑_{σ∈G} σ·z = 0` in `C`, then the coinvariants class `[z] ∈ C_G`
lies in `ker N_G`, i.e. `N_G [z] = 0` in `Cᴳ`
(`normCoinvariantsToInvariants C`).  This is exactly `z ∈ ₙC`
(blueprint `foundations:tate-def`), packaged via `Subtype.ext` on the invariants
submodule (the `.val` of `N_G [z]` is `Representation.norm C.ρ z = ∑ σ, C.ρ σ z`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11): ∑ σ·z = 0 ⇒ [z] ∈ ker N_G = ₙC
theorem normCoinvariants_eq_zero_of_sum_rho (C : Rep k G) (z : C)
    (h : ∑ σ : G, C.ρ σ z = 0) :
    (CFT.Foundations.normCoinvariantsToInvariants C).hom
        (((Rep.coinvariantsMk k G).app C).hom z) = 0 := by
  apply Subtype.ext
  rw [← LinearMap.sum_apply] at h
  exact h

/-- **Clean sum form of the degree-`(-2,1)` contraction element.**  Unfolding the
`Fin.append` / `Fin.snoc` / `finCongr` / `sigmaLast` / `Psi` machinery of
`tateNegTwoQ1CupElement` and reindexing the sum over `t : Fin 1 → G` by its single
value `τ = t 0` (`Equiv.funUnique`), the contraction element is
`∑_{τ∈G} φ.hom ( x(1, τ) ⊗ τ·y(τ⁻¹) )` where `x(1,τ) = x ![1, τ]` is the value on
the basis pair-tuple and `τ·y(τ⁻¹) = B.ρ τ (y (fun _ => τ⁻¹))` is the homogeneous
form (`Psi`) of the inhomogeneous `1`-cocycle `y`.  This is the working form used
by `tateNegTwoQ1CupElement_mem_kerNorm`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1): clean form
theorem tateNegTwoQ1CupElement_eq_sum (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G)) (y : (Fin 1 → G) → B) :
    tateNegTwoQ1CupElement A B C φ x y
      = ∑ τ : G, φ.hom ((x : (Fin 2 → G) → A) ![1, τ]
          ⊗ₜ[k] B.ρ τ (y (fun _ => τ⁻¹))) := by
  rw [tateNegTwoQ1CupElement_def]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) G) _ _ (fun t => ?_)
  have hx2 : (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) t (finCongr (Nat.add_comm 1 1) i))
      = (![1, t 0] : Fin 2 → G) := by
    funext i; fin_cases i <;> simp [Fin.append, Fin.addCases, finCongr]
  have h0 : (Fin.snoc (fun j : Fin 1 => t j.rev)
      (sigmaLast 1 (fun _ : Fin 1 => (1 : G))) : Fin 2 → G) 0 = t 0 := by
    simp [Fin.snoc, Fin.rev]
  have harg : (fun i : Fin 1 => ((Fin.snoc (fun j : Fin 1 => t j.rev)
      (sigmaLast 1 (fun _ : Fin 1 => (1 : G))) : Fin 2 → G) i.castSucc)⁻¹
        * (Fin.snoc (fun j : Fin 1 => t j.rev)
          (sigmaLast 1 (fun _ : Fin 1 => (1 : G))) : Fin 2 → G) i.succ)
      = (fun _ => (t 0)⁻¹) := by
    funext i; fin_cases i; simp [Fin.snoc, Fin.rev, sigmaLast]
  change φ.hom ((x : (Fin 2 → G) → A)
        (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) t (finCongr (Nat.add_comm 1 1) i))
      ⊗ₜ[k] Psi B 1 y (Fin.snoc (fun j : Fin 1 => t j.rev)
          (sigmaLast 1 (fun _ : Fin 1 => (1 : G)))))
    = φ.hom ((x : (Fin 2 → G) → A) ![1, t 0] ⊗ₜ[k] B.ρ (t 0) (y (fun _ => (t 0)⁻¹)))
  rw [hx2]
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h0, harg]

/-- **Deliverable 1 (negative-degree class-builder).**  The faithful `i ≤ -2`
analogue of `tateNegOneClass`, turning a complete-resolution cochain — given by
its `G`-equivariant value function `x : (Fin (n+1) → G) → A` on the free
`ℤ[G]`-basis tuples (`n ≥ 1`, so Tate degree `i = -(n+1) = Int.negSucc n ≤ -2`) —
satisfying the genuine complete-resolution cocycle condition
`CFT.Foundations.IsCompleteResolutionCocycle A n x` into a class in
`tateCohomology A (Int.negSucc n)`.

This reuses the model bridge assembled in `CFT.Foundations.TateNegModel`
(`profinite-cup-1-1-1-1-1-1-1`): the `reduce` map sends the value function to a
cycle of Mathlib's inhomogeneous chains model (`reduceCycle`), `groupHomology.π`
takes its homology class in `Hₙ(G, A)`, and the resolution-independence iso
`tateCohomologyIsoGroupHomology` (`Ĥ⁻ⁿ⁻¹ ≅ Hₙ`) transports it back to Tate
cohomology.  Exposed here in the `CFT.Cup` namespace, next to `tateNegCupCochain`,
so the `p ≤ -2` explicit cup formula can consume it directly.

The input hypothesis is the genuine complete-resolution cocycle condition (no
weakening, no added hypotheses), and the output is the actual homology class. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -j ≤ -2, class builder)
noncomputable def tateNegClass (A : Rep k G) [DecidableEq G] (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x) :
    tateCohomology A (Int.negSucc n) :=
  CFT.Foundations.tateNegClass A n x hx


/-- **Norm-kernel unpacking.** The hypothesis `hx` packaging `x ∈ ₙA = ker N_G`
(as `N_G [x] = 0` in `Aᴳ`, blueprint `foundations:tate-def`) is exactly the
vanishing of the norm `∑_{σ∈G} σ·x = 0` in `A`.  Extracted here as a reusable
algebraic fact for the `p = -1` explicit-formula computations. -/
-- blueprint.tex cup:tate-explicit (p = -1 branch): x ∈ ₙA ⇒ ∑ σ·x = 0
theorem sum_rho_eq_zero_of_normCoinvariants_eq_zero (A : Rep k G) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0) :
    ∑ σ : G, A.ρ σ x = 0 := by
  rw [← LinearMap.sum_apply]
  exact congrArg Subtype.val hx

omit [Finite G] in
/-- **Inhomogeneous `1`-cocycle relation** for `y ∈ Z¹(G, B)` on the single-entry
tuples used by the `p = -1`, `q = 1` explicit formula:
`y(ab) = a·y(b) + y(a)`.  Extracted from `hy : d B 1 y = 0` by evaluating at the
tuple `![a, b]` and unfolding the inhomogeneous differential. -/
-- blueprint.tex cup:tate-explicit (p = -1, q = 1): 1-cocycle identity
theorem cocycle_one_relation (B : Rep k G) (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) (a b : G) :
    B.ρ a (y (fun _ => b)) + y (fun _ => a) = y (fun _ => a * b) := by
  have h := congrFun hy (![a, b])
  simp only [inhomogeneousCochains.d_hom_apply] at h
  rw [Fin.sum_univ_two] at h
  have t0 : (fun i : Fin 1 => (![a, b] : Fin 2 → G) i.succ) = fun _ => b := by
    funext i; fin_cases i; rfl
  have t1 : Fin.contractNth (0 : Fin 2) (fun x1 x2 : G => x1 * x2) ![a, b] = fun _ => a * b := by
    funext i; fin_cases i; rfl
  have t2 : Fin.contractNth (1 : Fin 2) (fun x1 x2 : G => x1 * x2) ![a, b] = fun _ => a := by
    funext i; fin_cases i; rfl
  rw [show (![a, b] : Fin 2 → G) 0 = a from rfl, t0, t1, t2] at h
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_one_smul, Nat.reduceAdd,
    neg_one_sq, one_smul] at h
  -- `h : B.ρ a (y fun _ => b) + (-(y fun _ => a*b) + y fun _ => a) = 0`
  rw [← sub_eq_zero]
  rw [show (B.ρ a) (y fun _ => b) + y (fun _ => a) - y (fun _ => a * b)
        = (B.ρ a) (y fun _ => b) + (-(y fun _ => a * b) + y (fun _ => a)) by abel]
  exact h

omit [Finite G] in
/-- **Inhomogeneous `2`-cocycle relation.**  For a `2`-cocycle `y`
(`inhomogeneousCochains.d B 2 y = 0`) and `a b c : G`, the standard inhomogeneous
`2`-cocycle identity
`B.ρ a (y ![b, c]) - y ![a * b, c] + y ![a, b * c] - y ![a, b] = 0`.

Base-case (`Fin 2`) analogue of `cocycle_one_relation`; extracted verbatim from
the `inhomogeneousCochains.d` formula at `![a, b, c] : Fin 3 → G` (leading
`B.ρ a`-face plus the three `contractNth` faces with signs `-, +, -`).  Used by
the `n = 1` negative-degree descent section→canonical bridge to collapse the
`y (Fin.cons τ⁻¹ g)` seam faces (STEP D of the descent route). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): 2-cocycle
-- relation
theorem cocycle_two_relation (B : Rep k G) (y : (Fin 2 → G) → B)
    (hy : inhomogeneousCochains.d B 2 y = 0) (a b c : G) :
    B.ρ a (y ![b, c]) - y ![a * b, c] + y ![a, b * c] - y ![a, b] = 0 := by
  have h := congrFun hy (![a, b, c])
  simp only [inhomogeneousCochains.d_hom_apply] at h
  rw [Fin.sum_univ_three] at h
  have t0 : (fun i : Fin 2 => (![a, b, c] : Fin 3 → G) i.succ) = ![b, c] := by
    funext i; fin_cases i <;> rfl
  have t1 : Fin.contractNth (0 : Fin 3) (fun x1 x2 : G => x1 * x2) ![a, b, c]
      = ![a * b, c] := by
    funext i; fin_cases i <;> rfl
  have t2 : Fin.contractNth (1 : Fin 3) (fun x1 x2 : G => x1 * x2) ![a, b, c]
      = ![a, b * c] := by
    funext i; fin_cases i <;> rfl
  have t3 : Fin.contractNth (2 : Fin 3) (fun x1 x2 : G => x1 * x2) ![a, b, c]
      = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [show (![a, b, c] : Fin 3 → G) 0 = a from rfl, t0, t1, t2, t3] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd] at h
  rw [pow_one, show (-1 : k) ^ 2 = 1 from by norm_num,
    show (-1 : k) ^ 3 = -1 from by norm_num] at h
  simp only [neg_one_smul, one_smul] at h
  change _ = 0 at h
  rw [← h]; abel

-- Long proof (49 lines), the three questions: (1) necessary? Yes: the norm of the explicit `(-2,
-- 1)` element is computed by one reindexing `hstep` per `g`, the `1`-cocycle relation of `y`
-- (`hcoc`) and the termwise cancellation `key`. (2) lemma to extract? `hcoc` is the pointwise
-- cocycle identity of a `1`-cochain specialised to this argument shape; it has no second consumer
-- in the file. No construction problem. (3) suboptimal or circular? No: a direct `Finset.sum_congr`
-- computation.
/-- **Deliverable 2 of `cup-13-5-1`: norm-kernel membership of the degree-`(-2,1)`
contraction element.**  The `p ≤ -2` analogue of the `hv` invariance obligation in
`tateCup_explicit_pNegOne_q1`: the contraction element
`tateNegTwoQ1CupElement A B C φ x y` lies in `ₙC = ker N_G`, i.e.
`N_G [·] = 0` in `Cᴳ` (`normCoinvariantsToInvariants C`), so it represents a class
in `Ĥ⁻¹(G, C) ≅ ₙC / I_G C`.

The four-step argument mirrors `tateCup_explicit_pNegOne_q1` at one degree lower.
Writing the clean form (`tateNegTwoQ1CupElement_eq_sum`)
`E = ∑_τ φ(x(1,τ) ⊗ τ·y(τ⁻¹))`, the norm is
```
∑_g C.ρ g E = ∑_{g,a} φ ( x(g,a) ⊗ a·y(a⁻¹g) )      [a := gτ]
```
by (1) `φ`-equivariance (`Rep.hom_comm_apply`, `Rep.tensor_ρ`,
`Representation.tprod_apply`) combining `C.ρ g` with the two diagonal actions,
(2) equivariance of `x` (`x(g·s) = A.ρ g (x s)` on `g·(1,τ)=(g,gτ)`).  The
inhomogeneous `1`-cocycle relation (`cocycle_one_relation`) gives
`a·y(a⁻¹g) = y(g) - y(a)`, so the double sum splits into
`∑_g φ((∑_a x(a,g)) ⊗ y(g)) - ∑_a φ((∑_g x(g,a)) ⊗ y(a))`, where the first inner
sum used the value-level complete-resolution cocycle relation
(`IsCompleteResolutionCocycle.one_value_relation`, `∑_a x(a,b) = ∑_a x(b,a)`).
After `Finset.sum_comm` the two double sums coincide, so the norm vanishes. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1): E ∈ ₙC = ker N_G
theorem tateNegTwoQ1CupElement_mem_kerNorm (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (CFT.Foundations.normCoinvariantsToInvariants C).hom
        (((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y)) = 0 := by
  apply normCoinvariants_eq_zero_of_sum_rho
  rw [tateNegTwoQ1CupElement_eq_sum]
  -- (1)+(2) push `C.ρ g` through the `τ`-sum and `φ`; reindex `τ ↦ g*τ`, `a := g*τ`.
  have hstep : ∀ g : G, (C.ρ g) (∑ τ : G,
        φ.hom ((x : (Fin 2 → G) → A) ![1, τ] ⊗ₜ[k] B.ρ τ (y (fun _ => τ⁻¹))))
      = ∑ a : G, φ.hom ((x : (Fin 2 → G) → A) ![g, a]
          ⊗ₜ[k] B.ρ a (y (fun _ => a⁻¹ * g))) := by
    intro g
    rw [map_sum]
    have e : ∀ τ : G,
        (C.ρ g) (φ.hom ((x : (Fin 2 → G) → A) ![1, τ] ⊗ₜ[k] B.ρ τ (y (fun _ => τ⁻¹))))
          = φ.hom ((x : (Fin 2 → G) → A) ![g, g * τ]
              ⊗ₜ[k] B.ρ (g * τ) (y (fun _ => τ⁻¹))) := by
      intro τ
      rw [← Rep.hom_comm_apply]
      congr 1
      rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
      congr 1
      · have hxe := x.2 g (![1, τ] : Fin 2 → G)
        have hs : (g • (![1, τ] : Fin 2 → G)) = ![g, g * τ] := by
          funext i; fin_cases i <;> simp
        rw [← hxe, hs]
      · rw [← Module.End.mul_apply, ← map_mul]
    simp only [e]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun τ => ?_)
    simp only [Equiv.coe_mulLeft]
    rw [show (g * τ)⁻¹ * g = τ⁻¹ by group]
  simp only [hstep]
  -- (3) the inhomogeneous `1`-cocycle relation on `y`.
  have hcoc : ∀ g a : G, B.ρ a (y (fun _ => a⁻¹ * g))
      = y (fun _ => g) - y (fun _ => a) := by
    intro g a
    have h := cocycle_one_relation B y hy a (a⁻¹ * g)
    rw [show a * (a⁻¹ * g) = g by group] at h
    rw [← h]; abel
  -- (4) the value-level complete-resolution cocycle relation on `x`.
  have key : ∀ g : G,
      (∑ a : G, φ.hom ((x : (Fin 2 → G) → A) ![g, a] ⊗ₜ[k] B.ρ a (y (fun _ => a⁻¹ * g))))
        = φ.hom ((∑ a : G, (x : (Fin 2 → G) → A) ![a, g]) ⊗ₜ[k] y (fun _ => g))
            - ∑ a : G, φ.hom ((x : (Fin 2 → G) → A) ![g, a] ⊗ₜ[k] y (fun _ => a)) := by
    intro g
    simp only [hcoc, TensorProduct.tmul_sub, map_sub, Finset.sum_sub_distrib]
    congr 1
    rw [← map_sum, ← TensorProduct.sum_tmul,
      ← CFT.Foundations.IsCompleteResolutionCocycle.one_value_relation A x hx g]
  rw [Finset.sum_congr rfl (fun g _ => key g), Finset.sum_sub_distrib, sub_eq_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [← map_sum, ← TensorProduct.sum_tmul]

-- Long proof (83 lines), the three questions: (1) necessary? Yes: the coboundary of the explicit `p
-- = -1` cochain splits into the first face `hfirst`, the alternating face sum `hsum`, and the
-- norm-vanishing `hzero` of `x`; each is a separate sum manipulation. (2) lemma to extract? The
-- face expansions are specific to this cochain's shape (the `τ`-summed pairing); `hzero` is a
-- one-line use of the norm-kernel hypothesis. Nothing reusable elsewhere. (3) suboptimal or
-- circular? No: it is the unfolded cocycle check, used once.
/-- **Deliverable (ii): the explicit `p = -1` cup cochain is a cocycle.**

For a pairing `φ : A ⊗ B ⟶ C`, a norm-kernel element `x ∈ ₙA = ker N_G`
(hypothesis `hx`, blueprint `foundations:tate-def`) and an inhomogeneous
`(m+2)`-cocycle `y ∈ Z^{m+2}(G, B)` (hypothesis `hy`), the explicit
`(m+1)`-cochain `tateNegOneCupCochain A B C φ (m+1) x y` is an inhomogeneous
`(m+1)`-cocycle: `d C (m+1) (x ∪ y) = 0`.

This is the `hcocycle` obligation feeding `tateCup_explicit_pNegOne_q_ge_two`
(blueprint `cup:tate-explicit`, Prop. 2.14, `p = -1` branch, `q = m + 2`).

The computation is the degree-`(m+1)` generalisation of the `q = 1` boundary
invariance argument inside `tateCup_explicit_pNegOne_q1`.  Writing
`g' = (σ ↦ g σ.succ)`, the leading face of `d C (m+1)` reindexes (`τ ↦ (g 0)·τ`)
to `Σ_σ φ(σ·x ⊗ σ·y(σ⁻¹(g 0), g'))`, while the alternating faces, after applying
the `(m+2)`-cocycle relation `hy` on the tuples `Fin.cons τ⁻¹ (contractNth j g)`
(using `CFT.Foundations.contractNth_zero_cons` /
`CFT.Foundations.contractNth_succ_cons` for the head/shifted
faces), collapse to `−Σ_τ φ(τ·x ⊗ τ·y(τ⁻¹(g 0), g'))` plus the extra term
`Σ_τ φ(τ·x ⊗ y g)`, which vanishes by the norm-kernel identity
`Σ_τ τ·x = 0` (`sum_rho_eq_zero_of_normCoinvariants_eq_zero`).  The two surviving
sums cancel. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch, q = m+2): hcocycle
theorem tateNegOneCupCochain_isCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    inhomogeneousCochains.d C (m + 1)
      (tateNegOneCupCochain A B C φ (m + 1) x y) = 0 := by
  funext g
  change _ = 0
  simp only [inhomogeneousCochains.d_hom_apply, tateNegOneCupCochain_apply]
  -- The leading face, after `φ`-equivariance and the reindex `τ ↦ (g 0)·τ`.
  have hfirst : (C.ρ (g 0)) (∑ τ : G,
        φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y (Fin.cons τ⁻¹ (fun i => g i.succ)))))
      = ∑ τ : G,
          φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)))) := by
    rw [map_sum]
    have step : ∀ τ : G,
        (C.ρ (g 0)) (φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y (Fin.cons τ⁻¹ (fun i => g i.succ)))))
          = φ.hom (A.ρ (g 0 * τ) x ⊗ₜ[k]
              B.ρ (g 0 * τ) (y (Fin.cons τ⁻¹ (fun i => g i.succ)))) := by
      intro τ
      rw [← Rep.hom_comm_apply]
      congr 1
      rw [Rep.tensor_ρ, Representation.tprod_apply]
      simp [TensorProduct.map_tmul, map_mul]
    simp only [step]
    refine Fintype.sum_equiv (Equiv.mulLeft (g 0)) _ _ (fun τ => ?_)
    simp only [Equiv.coe_mulLeft]
    rw [show (g 0 * τ)⁻¹ * g 0 = τ⁻¹ by group]
  -- The `(m+2)`-cocycle relation on the reindexed tuples.
  have hcocyc : ∀ τ : G,
      (∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
          y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g)))
        = B.ρ τ⁻¹ (y g) - y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)) := by
    intro τ
    have h := congrFun hy (Fin.cons τ⁻¹ g)
    simp only [inhomogeneousCochains.d_hom_apply] at h
    change _ = 0 at h
    rw [Fin.sum_univ_succ] at h
    have e1 : (fun i : Fin (m + 2) => (Fin.cons τ⁻¹ g : Fin (m + 3) → G) i.succ) = g := by
      funext i; rw [Fin.cons_succ]
    rw [Fin.cons_zero, e1, CFT.Foundations.contractNth_zero_cons] at h
    rw [show (Fin.tail g) = (fun i : Fin (m + 1) => g i.succ) from funext (fun i => rfl)] at h
    have hF : ∀ i : Fin (m + 2),
        (-1 : k) ^ (((i.succ : Fin (m + 3)) : ℕ) + 1) •
            y (Fin.contractNth i.succ (· * ·) (Fin.cons τ⁻¹ g))
          = -((-1 : k) ^ ((i : ℕ) + 1) • y (Fin.cons τ⁻¹ (Fin.contractNth i (· * ·) g))) := by
      intro i
      rw [CFT.Foundations.contractNth_succ_cons, Fin.val_succ, pow_succ, mul_smul,
        neg_one_smul, smul_neg]
    rw [Finset.sum_congr rfl (fun i _ => hF i), Finset.sum_neg_distrib] at h
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul] at h
    rw [← sub_eq_zero,
      show (∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
              y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g)))
            - (B.ρ τ⁻¹ (y g) - y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)))
          = -(B.ρ τ⁻¹ (y g) + (-y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)) +
              -(∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
                y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g))))) from by abel,
      h, neg_zero]
  -- The norm-kernel vanishing term.
  have hzero : (∑ τ : G, φ.hom (A.ρ τ x ⊗ₜ[k] (y g))) = 0 := by
    rw [← map_sum, ← TensorProduct.sum_tmul,
      sum_rho_eq_zero_of_normCoinvariants_eq_zero A x hx, TensorProduct.zero_tmul, map_zero]
  -- The alternating faces collapse to minus the leading face.
  have hsum : (∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
        ∑ τ : G, φ.hom (A.ρ τ x ⊗ₜ[k]
          B.ρ τ (y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g)))))
      = -∑ τ : G,
          φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)))) := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    have inner : ∀ τ : G,
        (∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
            φ.hom (A.ρ τ x ⊗ₜ[k]
              B.ρ τ (y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g)))))
          = φ.hom (A.ρ τ x ⊗ₜ[k] (y g))
              - φ.hom (A.ρ τ x ⊗ₜ[k]
                  B.ρ τ (y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)))) := by
      intro τ
      have push : ∀ (c : k) (w : B),
          c • φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ w) = φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (c • w)) := by
        intro c w
        rw [← map_smul, ← TensorProduct.tmul_smul, ← map_smul]
      simp only [push]
      rw [← map_sum, ← TensorProduct.tmul_sum, ← map_sum, hcocyc τ, map_sub,
        ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
        TensorProduct.tmul_sub, map_sub]
    rw [Finset.sum_congr rfl (fun τ _ => inner τ), Finset.sum_sub_distrib, hzero, zero_sub]
  rw [hfirst, hsum, add_neg_cancel]

/-- The `Ĥ⁻¹(G, A)` class represented by a norm-kernel element `x ∈ ₙA = ker N_G`:
`x ↦ x̄` via the coinvariants class `[x] ∈ A_G` (`Rep.coinvariantsMk`), which lies
in `ker (tateH0Norm A)` precisely because `N_G x = 0` (the hypothesis `hx`, the
faithful encoding of `x ∈ ₙA`), followed by the degree-`(-1)` Tate identification
`Ĥ⁻¹ ≅ ker (tateH0Norm A)` (`CFT.Foundations.tateCohomologyNegOneIso`,
blueprint `foundations:tate-def`). -/
-- blueprint.tex cup:tate-explicit (p = -1 branch): x̄ ∈ Ĥ⁻¹ from x ∈ ₙA = ker N_G
noncomputable def tateNegOneClass (A : Rep k G) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0) :
    tateCohomology A (-1) :=
  (CFT.Foundations.tateCohomologyNegOneIso A).inv.hom
    ((ModuleCat.kernelIsoKer (CFT.Foundations.tateH0Norm A)).inv.hom
      ⟨(groupHomology.H0Iso A).inv.hom (((Rep.coinvariantsMk k G).app A).hom x), by
        rw [LinearMap.mem_ker]
        have hcomp : (groupHomology.H0Iso A).inv ≫ CFT.Foundations.tateH0Norm A
            = CFT.Foundations.normCoinvariantsToInvariants A ≫ (groupCohomology.H0Iso A).inv := by
          rw [CFT.Foundations.tateH0Norm, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        have h2 := congrArg
          (fun m : (Rep.coinvariantsFunctor k G).obj A ⟶ groupCohomology.H0 A =>
            m.hom (((Rep.coinvariantsMk k G).app A).hom x)) hcomp
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
        rw [h2, hx, map_zero]⟩)

open CFT.Foundations CategoryTheory.Limits in
/-- **Target-column `tateComplex` cycle at degree `-1`.**  Transports the
norm-kernel representative `E ∈ ₙC = ker N_G` (packaged, via `hv`, as a cycle of
the degree-`(-1)` Tate short complex `(tateComplex C).sc' (-2) (-1) 0` whose `g`
is `Rep.tateNorm C`) into the native degree-`(-1)` cycles object
`(tateComplex C).cycles (-1)`, through the concrete `moduleCatCyclesIso` of that
short complex and the leading cycles seam iso `cyclesIsoSc' (-2) (-1) 0`.

This is the `C`-side analogue at degree `-1` of `tateNegTwoTateCycle`; its homology
class is exactly `tateNegOneClass C E hv ∈ Ĥ⁻¹(G, C)`
(`homologyπ_tateNegOneTateCycle`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11); cup:tate (Prop. 2.13) — target rep at `(-1)`
noncomputable def tateNegOneTateCycle (C : Rep k G) (E : C)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom E) = 0) :
    (tateComplex C).cycles (-1 : ℤ) :=
  ((tateComplex C).cyclesIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
    (((tateComplex C).sc' (-2) (-1) 0).moduleCatCyclesIso.inv.hom
      ⟨(groupHomology.chainsIso₀ C).inv.hom E, by
        have ha : Representation.norm C.ρ E = 0 := by
          simpa [Representation.norm, LinearMap.sum_apply] using
            sum_rho_eq_zero_of_normCoinvariants_eq_zero C E hv
        have h : (Rep.tateNorm C).hom ((groupHomology.chainsIso₀ C).inv.hom E) = 0 := by
          rw [CFT.Foundations.tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
            ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
            ModuleCat.hom_inv_apply, ha, map_zero]
        exact LinearMap.mem_ker.mpr h⟩)

open CFT.Foundations CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Homology class of `tateNegOneTateCycle` is `tateNegOneClass`.**  The
degree-`(-1)` homology projection of the target cycle `tateNegOneTateCycle C E hv`
is exactly the negative-degree Tate class `tateNegOneClass C E hv ∈ Ĥ⁻¹(G, C)`.

Proof (snake-free): unfold the cycle through the leading cycles seam iso
(`π_homologyIsoSc'_inv`) and the concrete `moduleCatCyclesIso`
(`moduleCatCyclesIso_inv_π_apply`) to identify `homologyπ (-1)` of the cycle with
the packaged homology class of `tateNegOneToH0_moduleCatHomologyClass`; the tying
map `tateNegOneToH0` sends both that class and `tateNegOneClass` to `[E] ∈ H₀`, and
`tateNegOneToH0` is a monomorphism (an iso followed by `kernel.ι`), so the two
classes coincide. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — `tateNegOneClass` chain representative
theorem homologyπ_tateNegOneTateCycle (C : Rep k G) (E : C)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom E) = 0) :
    ((tateComplex C).homologyπ (-1)).hom (tateNegOneTateCycle C E hv)
      = tateNegOneClass C E hv := by
  have ha : Representation.norm C.ρ E = 0 := by
    simpa [Representation.norm, LinearMap.sum_apply] using
      sum_rho_eq_zero_of_normCoinvariants_eq_zero C E hv
  -- Step 1: rewrite `homologyπ (-1)` of the cycle to the packaged homology class.
  have e1 := HomologicalComplex.π_homologyIsoSc'_inv (tateComplex C) (-2) (-1) 0
    (by simp) (by simp)
  have e1' := congrArg (fun m => m.hom
      (((tateComplex C).sc' (-2) (-1) 0).moduleCatCyclesIso.inv.hom
        (⟨(groupHomology.chainsIso₀ C).inv.hom E, by
          have h : (Rep.tateNorm C).hom ((groupHomology.chainsIso₀ C).inv.hom E) = 0 := by
            rw [CFT.Foundations.tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
              ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
              ModuleCat.hom_inv_apply, ha, map_zero]
          exact LinearMap.mem_ker.mpr h⟩ :
          LinearMap.ker (((tateComplex C).sc' (-2) (-1) 0).g).hom))) e1
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1'
  rw [tateNegOneTateCycle, ← e1', ShortComplex.moduleCatCyclesIso_inv_π_apply]
  -- Now the goal is `hs.inv (moduleCatHomologyIso.inv (mk xk)) = tateNegOneClass C E hv`.
  -- Step 2: apply the tying map `tateNegOneToH0`, which is injective, to both sides.
  have hlem := CFT.Foundations.tateNegOneToH0_moduleCatHomologyClass C E ha
  have hrhs : (CFT.Foundations.tateNegOneToH0 C).hom (tateNegOneClass C E hv)
      = (groupHomology.H0Iso C).inv.hom (((Rep.coinvariantsMk k G).app C).hom E) := by
    rw [tateNegOneClass, CFT.Foundations.tateNegOneToH0, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_inv_apply, ← ModuleCat.comp_apply,
      ModuleCat.kernelIsoKer_inv_kernel_ι]
    rfl
  have hmoniso : Mono ((CFT.Foundations.tateCohomologyNegOneIso C).hom
      ≫ kernel.ι (CFT.Foundations.tateH0Norm C)) := mono_comp _ _
  have hinj : Function.Injective (CFT.Foundations.tateNegOneToH0 C).hom := by
    rw [show CFT.Foundations.tateNegOneToH0 C
        = (CFT.Foundations.tateCohomologyNegOneIso C).hom
            ≫ kernel.ι (CFT.Foundations.tateH0Norm C) from rfl]
    exact (ModuleCat.mono_iff_injective _).1 hmoniso
  exact hinj (hlem.trans hrhs.symm)

open CFT.Foundations CategoryTheory.Limits in
/-- **Target-column `Hom_G(X_•, C)` cycle at degree `-1`.**  The image of
`tateNegOneTateCycle C E hv` under the cochain comparison
`tateComplexIsoLinearYoneda C`; it lives in `(homCochainComplex C).cycles (-1)` and
represents `tateNegOneClass C E hv` under the comparison bridge (see
`tateCohomologyIsoLinearYonedaHomology_tateNegOneClass`).  This is the target
(`C`-side) chain input to the general cup representative
`CFT.Cup.tateCup_homologyπ_tmul` at the snake-free `(-2, 1)` corner. -/
-- blueprint.tex cup:tate (Prop. 2.13) — target-column chain representative at `(-1)`
noncomputable def tateNegOneHomCycle (C : Rep k G) (E : C)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom E) = 0) :
    (homCochainComplex C).cycles (-1 : ℤ) :=
  (HomologicalComplex.cyclesMap (tateComplexIsoLinearYoneda C).hom (-1)).hom
    (tateNegOneTateCycle C E hv)

open CFT.Foundations CategoryTheory.Limits in
/-- **Comparison-bridge chain representative of `tateNegOneClass C E`
(`cup-13-5-…-3-1`).**  The forward comparison bridge
`tateCohomologyIsoLinearYonedaHomology C (-1)` sends the target Tate class
`tateNegOneClass C E hv ∈ Ĥ⁻¹(G, C)` to the class of the explicit
`homCochainComplex C` cycle `tateNegOneHomCycle C E hv` (degree `-1`).  This is the
`Ĥ⁻¹(G, C)` factor input to the general cup representative
`CFT.Cup.tateCup_homologyπ_tmul` at the corner `(-2, 1)`.

Proof (snake-free): the `homologyπ`-naturality of the fixed cochain comparison
`tateComplexIsoLinearYoneda` (`homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom`)
transports the cycle-level class identity `homologyπ_tateNegOneTateCycle`, the
residual `eqToHom (tateCohomology_def …)` being the identity. -/
-- blueprint.tex cup:tate (Prop. 2.13) — target-column bridge representative at `(-1)`
theorem tateCohomologyIsoLinearYonedaHomology_tateNegOneClass (C : Rep k G) (E : C)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom E) = 0) :
    (tateCohomologyIsoLinearYonedaHomology C (-1)).hom.hom (tateNegOneClass C E hv)
      = ((homCochainComplex C).homologyπ (-1)).hom (tateNegOneHomCycle C E hv) := by
  have hnat := homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom C (-1)
  have hel := congrArg (fun φ : (tateComplex C).cycles (-1) ⟶ _ =>
      φ.hom (tateNegOneTateCycle C E hv)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hel
  have heq : (eqToHom (CFT.Foundations.tateCohomology_def C (-1)).symm).hom
        (((tateComplex C).homologyπ (-1)).hom (tateNegOneTateCycle C E hv))
      = tateNegOneClass C E hv :=
    homologyπ_tateNegOneTateCycle C E hv
  rw [tateNegOneHomCycle, ← hel, heq]

/-- The `Ĥ⁰(G, A)` class represented by an invariant `x ∈ Aᴳ`:
`x ↦ x̄` via `Aᴳ ≅ H⁰` (`groupCohomology.H0Iso`) followed by the norm-quotient
surjection `H⁰ ↠ Ĥ⁰` (`CFT.Foundations.tateH0ToTateZero`). -/
-- blueprint.tex cup:tate-explicit (p = 0 branch)
noncomputable def tateH0Class (A : Rep k G) (x : A.ρ.invariants) :
    tateCohomology A 0 :=
  (CFT.Foundations.tateH0ToTateZero A).hom ((groupCohomology.H0Iso A).inv.hom x)

/-- **Norm-quotient representative bridge for `Ĥ⁰`.** The two ways to describe a
degree-`0` Tate class coincide on an invariant representative `b ∈ Aᴳ`:
transporting the coset `π[b] ∈ Aᴳ/N_G A = cokernel (tateH0Norm A)` back through the
norm-quotient packaging `CFT.Foundations.tateCohomologyIsoNormQuotient` recovers
exactly `tateH0Class A b`.

Immediate from the definitions: `tateH0Class A b` is
`(tateH0ToTateZero A).hom (H0Iso.inv b)`, and `tateH0ToTateZero A` is by definition
`cokernel.π (tateH0Norm A) ≫ (tateCohomologyIsoNormQuotient A).inv`, so splitting
the composite morphism gives the left-hand side. (`conv` + term mode avoid forcing
`rfl`/`whnf` through the large composite iso `tateCohomologyIsoNormQuotient`.) -/
-- blueprint.tex cup:tate-explicit (p = 0 branch) / foundations:tate-def
theorem tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv
    (A : Rep k G) (b : A.ρ.invariants) :
    (CFT.Foundations.tateCohomologyIsoNormQuotient A).inv.hom
        ((CategoryTheory.Limits.cokernel.π (CFT.Foundations.tateH0Norm A)).hom
          ((groupCohomology.H0Iso A).inv.hom b))
      = tateH0Class A b := by
  rw [tateH0Class]
  conv_rhs => rw [CFT.Foundations.tateH0ToTateZero, ModuleCat.hom_comp]
  exact (LinearMap.comp_apply _ _ _).symm

open CategoryTheory.Limits in
/-- **Reusable `Ĥ⁰` coboundary lemma** (degree-`0` analog of
`tateCocycleClass_eq_of_coboundary`). Two invariant representatives `a b ∈ Aᴳ`
whose images under `groupCohomology.H0Iso A |>.inv` differ by an element of the
norm image `im (tateH0Norm A) = N_G · A` represent the same class in `Ĥ⁰(G, A)`.

Proof: `tateH0Class` is `(tateH0ToTateZero A).hom ∘ H0Iso.inv.hom`, and
`tateH0ToTateZero A = cokernel.π (tateH0Norm A) ≫ (tateCohomologyIsoNormQuotient A).inv`;
the cokernel projection annihilates `im (tateH0Norm A)` (`cokernel.condition`), so
the difference of the two classes is `(…).inv.hom 0 = 0`. -/
-- blueprint.tex cup:tate-explicit (p = 0 branch) / foundations:tate-def (Def. 1.11)
theorem tateH0Class_eq_of_coboundary (A : Rep k G) (a b : A.ρ.invariants)
    (w : groupHomology.H0 A)
    (hw : (groupCohomology.H0Iso A).inv.hom (a - b)
            = (CFT.Foundations.tateH0Norm A).hom w) :
    tateH0Class A a = tateH0Class A b := by
  rw [← sub_eq_zero, tateH0Class, tateH0Class, ← map_sub, ← map_sub, hw]
  have hz : (cokernel.π (CFT.Foundations.tateH0Norm A)).hom
      ((CFT.Foundations.tateH0Norm A).hom w) = 0 := by
    simp
  rw [CFT.Foundations.tateH0ToTateZero, ModuleCat.hom_comp, LinearMap.comp_apply, hz,
    map_zero]

open CFT.Foundations CategoryTheory.Limits in
/-- **Kernel-transport bookkeeping for the `Ĥ⁻¹` representative.** The concrete
kernel transport `kernelTateToKerNorm A` (built in `finrec-3-2-1-3-1-1-1`) peels
off the `H₀ ≅ A_G` bookkeeping: postcomposed with the `ker N_G` subtype it is the
abstract kernel inclusion `kernel.ι (tateH0Norm A)` followed by
`groupHomology.H0Iso A` (`H₀ ≅ A_G`). Both `kernelIsIsoComp`/`kernelCompMono`
legs reduce by `kernel.lift_ι`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻¹ ≅ ₙA / I_G A` transport
theorem kernelTateToKerNorm_hom_comp_subtype (A : Rep k G) :
    (CFT.Foundations.kernelTateToKerNorm A).hom
        ≫ ModuleCat.ofHom
            (LinearMap.ker (CFT.Foundations.normCoinvariantsToInvariants A).hom).subtype
      = kernel.ι (CFT.Foundations.tateH0Norm A) ≫ (groupHomology.H0Iso A).hom := by
  unfold CFT.Foundations.kernelTateToKerNorm
  simp only [Iso.trans_hom]
  rw [Category.assoc, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype]
  simp only [kernelCompMono_hom, kernelIsIsoComp_hom, kernel.lift_ι]
  rfl

open CFT.Foundations CategoryTheory.Limits in
/-- Element form of `kernelTateToKerNorm_hom_comp_subtype`. -/
theorem kernelTateToKerNorm_hom_val (A : Rep k G)
    (z : (kernel (CFT.Foundations.tateH0Norm A) : ModuleCat.{u} k)) :
    ((CFT.Foundations.kernelTateToKerNorm A).hom z).1
      = (groupHomology.H0Iso A).hom.hom ((kernel.ι (CFT.Foundations.tateH0Norm A)).hom z) := by
  have h := congrArg
    (fun m : (kernel (CFT.Foundations.tateH0Norm A) : ModuleCat.{u} k) ⟶
        (Rep.coinvariantsFunctor k G).obj A => m.hom z)
    (kernelTateToKerNorm_hom_comp_subtype A)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.coe_subtype] using h

open CFT.Foundations CategoryTheory.Limits in
/-- **`Ĥ⁻¹` representative-transport helper.** The two ways to name a degree-`(-1)`
Tate class from a norm-kernel element coincide: transporting the `ker N_G` coset
`⟨[E], _⟩` back through the concrete-kernel representative iso
`tateCohomologyNegOneIsoKerNorm C` (`.inv`) recovers exactly the explicit builder
`tateNegOneClass C E hv`.

Proof: by `tateCohomologyNegOneIso_trans_kernelTateToKerNorm`, the source value
lemma `tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass` computes the *forward*
iso on `tateNegOneClass C E hv` (definitionally the `moduleCatHomologyIso`
packaging) as the coset `⟨[E], _⟩`; inverting through `ModuleCat.inv_hom_apply`
yields the claim. The `ker N_G` hypothesis `hv` gives `N_G E = 0` at the underlying
level, matching the norm-form hypothesis of the source value lemma. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); cup:tate-explicit (p = -1 branch)
theorem tateCohomologyNegOneIsoKerNorm_inv_coinvariantsMk (C : Rep k G) (E : C)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom E) = 0) :
    (CFT.Foundations.tateCohomologyNegOneIsoKerNorm C).inv.hom
        ⟨((Rep.coinvariantsMk k G).app C).hom E, LinearMap.mem_ker.2 hv⟩
      = tateNegOneClass C E hv := by
  -- Forward value of the representative iso on `tateNegOneClass C E hv`, computed
  -- through the kernel-transport bookkeeping (mirrors the `htr` step of
  -- `tateδ_tateNegOneClass`).
  have hcls : (CFT.Foundations.tateCohomologyNegOneIsoKerNorm C).hom.hom
        (tateNegOneClass C E hv)
      = ⟨((Rep.coinvariantsMk k G).app C).hom E, LinearMap.mem_ker.2 hv⟩ := by
    set kelt := (CFT.Foundations.tateCohomologyNegOneIso C).hom.hom (tateNegOneClass C E hv)
      with hkelt
    -- The composite iso splits as `tateCohomologyNegOneIso ≫ kernelTateToKerNorm`.
    have hval : (CFT.Foundations.tateCohomologyNegOneIsoKerNorm C).hom.hom
          (tateNegOneClass C E hv)
        = (CFT.Foundations.kernelTateToKerNorm C).hom kelt := rfl
    rw [hval]
    apply Subtype.ext
    rw [kernelTateToKerNorm_hom_val]
    -- `kernel.ι kelt = (H0Iso).inv [E]` after cancelling the source iso.
    have hi : (kernel.ι (CFT.Foundations.tateH0Norm C)).hom kelt
        = (groupHomology.H0Iso C).inv.hom (((Rep.coinvariantsMk k G).app C).hom E) := by
      rw [hkelt, tateNegOneClass, ModuleCat.hom_inv_apply, ← ModuleCat.comp_apply,
        ModuleCat.kernelIsoKer_inv_kernel_ι]
      rfl
    rw [hi, ModuleCat.hom_inv_apply]
  rw [← hcls, ModuleCat.inv_hom_apply]

-- Long proof (47 lines), the three questions: (1) necessary? Yes: naturality is checked on the
-- element through the three Foundations isomorphisms (`tateNegOneToH0`, the kernel inclusion, the
-- coinvariant quotient), one `congrArg` of a naturality square each. (2) lemma to extract? Each
-- step is already a Foundations naturality lemma (`tateNegOneToH0_naturality`, `coinvariantsMk`
-- naturality); what remains is element plumbing. (3) suboptimal or circular? No.
open CFT.Foundations CategoryTheory.Limits in
/-- **Naturality of `tateCohomologyNegOneIsoKerNorm` under `(tateCohomologyFunctor (-1)).map φ`.**
For `φ : A ⟶ B` in `Rep k G` and a norm-kernel element `a ∈ ₙA`
(`ha : N_G [a] = 0`), the degree-`(-1)` Tate class `isoKerNorm(A).inv ⟨[a], _⟩`
transports through `(tateCohomologyFunctor (-1)).map φ`, read back through
`isoKerNorm(B)`, to the coinvariants coset `⟨[φ a], _⟩` of `φ(a)`.  This is the
`-1 → 0` seam analogue of the naturality computation `hA` inside
`CFT.FiniteReciprocity.deltaThree_columnSum`: split
`isoKerNorm = tateCohomologyNegOneIso ≫ kernelTateToKerNorm`, then chase the coset
across the map by `tateNegOneToH0_naturality`, `groupHomology.map_id_comp_H0Iso_hom`,
and `Rep.coinvariantsMk` naturality.  Consumed by the finrec cup=evaluation leaf
`finrec-3-2-5-2-1-1-2` (part (a): the left-unitor transport of the `(-2,1)`
contraction class reduces to the coinvariants image of its representative). -/
-- blueprint.tex foundations:tate-def (Def. 1.11): naturality of Ĥ⁻¹ ≅ ₙA/I_G at the -1→0 seam
theorem tateCohomologyNegOneIsoKerNorm_hom_functorMap {A B : Rep k G} (φ : A ⟶ B)
    (a : A.V)
    (ha : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom a) = 0)
    (hb : (CFT.Foundations.normCoinvariantsToInvariants B).hom
            (((Rep.coinvariantsMk k G).app B).hom (φ.hom a)) = 0) :
    (CFT.Foundations.tateCohomologyNegOneIsoKerNorm B).hom.hom
        (((tateCohomologyFunctor (-1)).map φ).hom
          ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm A).inv.hom
            ⟨((Rep.coinvariantsMk k G).app A).hom a, LinearMap.mem_ker.2 ha⟩))
      = ⟨((Rep.coinvariantsMk k G).app B).hom (φ.hom a), LinearMap.mem_ker.2 hb⟩ := by
  set src := (CFT.Foundations.tateCohomologyNegOneIsoKerNorm A).inv.hom
      ⟨((Rep.coinvariantsMk k G).app A).hom a, LinearMap.mem_ker.2 ha⟩ with hsrc_def
  have hinv : (CFT.Foundations.tateCohomologyNegOneIsoKerNorm A).hom.hom src
      = ⟨((Rep.coinvariantsMk k G).app A).hom a, LinearMap.mem_ker.2 ha⟩ := by
    rw [hsrc_def, ModuleCat.hom_inv_apply]
  apply Subtype.ext
  have e1 : (CFT.Foundations.tateCohomologyNegOneIsoKerNorm B).hom.hom
        (((tateCohomologyFunctor (-1)).map φ).hom src)
      = (CFT.Foundations.kernelTateToKerNorm B).hom.hom
          ((CFT.Foundations.tateCohomologyNegOneIso B).hom.hom
            (((tateCohomologyFunctor (-1)).map φ).hom src)) := by
    rw [← CFT.Foundations.tateCohomologyNegOneIso_trans_kernelTateToKerNorm,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [e1, kernelTateToKerNorm_hom_val]
  have hι : (kernel.ι (CFT.Foundations.tateH0Norm B)).hom
        ((CFT.Foundations.tateCohomologyNegOneIso B).hom.hom
          (((tateCohomologyFunctor (-1)).map φ).hom src))
      = (CFT.Foundations.tateNegOneToH0 B).hom
          (((tateCohomologyFunctor (-1)).map φ).hom src) := by
    rw [CFT.Foundations.tateNegOneToH0, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hι]
  have hnat := congrArg (fun m => m.hom src) (CFT.Foundations.tateNegOneToH0_naturality φ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  rw [hnat]
  have hsrc : (CFT.Foundations.tateNegOneToH0 A).hom src
      = (groupHomology.H0Iso A).inv.hom (((Rep.coinvariantsMk k G).app A).hom a) := by
    have hh : (groupHomology.H0Iso A).hom.hom ((CFT.Foundations.tateNegOneToH0 A).hom src)
        = ((Rep.coinvariantsMk k G).app A).hom a := by
      rw [CFT.Foundations.tateNegOneToH0, ModuleCat.hom_comp, LinearMap.comp_apply,
        ← kernelTateToKerNorm_hom_val,
        show (CFT.Foundations.kernelTateToKerNorm A).hom.hom
              ((CFT.Foundations.tateCohomologyNegOneIso A).hom.hom src)
            = (CFT.Foundations.tateCohomologyNegOneIsoKerNorm A).hom.hom src
          from by
            rw [← CFT.Foundations.tateCohomologyNegOneIso_trans_kernelTateToKerNorm,
              ModuleCat.hom_comp, LinearMap.comp_apply],
        hinv]
    rw [← hh, ModuleCat.inv_hom_apply]
  rw [hsrc]
  have hmap := congrArg (fun m => m.hom
      ((groupHomology.H0Iso A).inv.hom (((Rep.coinvariantsMk k G).app A).hom a)))
    (groupHomology.map_id_comp_H0Iso_hom φ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hmap
  rw [hmap, ModuleCat.hom_inv_apply]
  have hnatmk := congrArg (fun m => m.hom a) ((Rep.coinvariantsMk k G).naturality φ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnatmk
  exact hnatmk.symm

-- Long proof (41 lines), the three questions: (1) necessary? Yes: it threads the class through
-- `tateCohomologyNegOneIso`, the Foundations square
-- `tateCohomologyNegOneIso_comp_tateNegSeamBoundary` and the norm-quotient iso, each a `congrArg`
-- on an element. (2) lemma to extract? No: every square is already a Foundations lemma; only the
-- element bookkeeping is local. (3) suboptimal or circular? No.
open CFT.Foundations CategoryTheory.Limits in
/-- **Explicit inhomogeneous-cochain description of `TateCohomology.δ (-1)` at the
`Ĥ⁻¹ → Ĥ⁰` seam** (blueprint `\label{cup:tate-explicit}`, Prop. 2.14,
deliverable (a) of the `p = -1` branch).

For a short exact sequence `S : 0 → S.X₁ → S.X₂ → S.X₃ → 0` of `Rep k G` and a
norm-kernel element `x ∈ ₙS.X₃` (`hx : N_G [x] = 0`, encoding `x̄ ∈ Ĥ⁻¹(S.X₃)`
via `tateNegOneClass`), the Tate connecting map `TateCohomology.δ hS (-1)` acts on
`tateNegOneClass S.X₃ x hx` by the concrete negative-seam snake recipe of
`finrec-3-2-1-3-1-1-1`: lift `[x]` through a section of `S.g`, apply the seam
differential `∂⁰ = N_G` (`negSeamNorm`, landing in `(S.X₂)ᴳ`), pull back along the
mono `S.f` (`negSeamPullback`, `G`-invariant), and take the class in `Ĥ⁰(S.X₁)`
presented via `tateH0Class`.

This is the negative-seam companion of the positive-degree
`tateδ_tateCocycleClass`. It is obtained from the commuting-square identification
`tateCohomologyNegOneIso_comp_tateNegSeamBottom` (whose own proof is the
negative-seam snake bridge deferred to `finrec-3-2-1-3-1-1-2-2`) combined with the
kernel-transport bookkeeping `kernelTateToKerNorm_hom_val` and the norm-quotient
representative bridge `tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv`.
No added hypotheses beyond the SES and `hx`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): TateCohomology.δ (-1) on Ĥ⁻¹ representatives
theorem tateδ_tateNegOneClass {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (x : S.X₃)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants S.X₃).hom
            (((Rep.coinvariantsMk k G).app S.X₃).hom x) = 0) :
    (TateCohomology.δ hS (-1)).hom (tateNegOneClass S.X₃ x hx)
      = tateH0Class S.X₁
          ⟨CFT.Foundations.negSeamPullback hS
              ⟨((Rep.coinvariantsMk k G).app S.X₃).hom x, LinearMap.mem_ker.2 hx⟩,
            CFT.Foundations.negSeamPullback_mem_invariants hS _⟩ := by
  set ā : LinearMap.ker (CFT.Foundations.normCoinvariantsToInvariants S.X₃).hom :=
    ⟨((Rep.coinvariantsMk k G).app S.X₃).hom x, LinearMap.mem_ker.2 hx⟩ with hā
  -- Abbreviation for the transported source class in `kernel (tateH0Norm S.X₃)`.
  set kelt := (CFT.Foundations.tateCohomologyNegOneIso S.X₃).hom.hom
    (tateNegOneClass S.X₃ x hx) with hkelt
  -- The transported class recovers `ā` (kernel-transport bookkeeping).
  have htr : (CFT.Foundations.kernelTateToKerNorm S.X₃).hom kelt = ā := by
    apply Subtype.ext
    rw [kernelTateToKerNorm_hom_val, hā]
    -- compute `kernel.ι (tateH0Norm S.X₃) kelt = (H0Iso).inv.hom (mk x)`
    have hi : (kernel.ι (CFT.Foundations.tateH0Norm S.X₃)).hom kelt
        = (groupHomology.H0Iso S.X₃).inv.hom (((Rep.coinvariantsMk k G).app S.X₃).hom x) := by
      rw [hkelt, tateNegOneClass, ModuleCat.hom_inv_apply, ← ModuleCat.comp_apply,
        ModuleCat.kernelIsoKer_inv_kernel_ι]
      rfl
    rw [hi, ModuleCat.hom_inv_apply]
  -- Square lemma applied to the class.
  have hsq := CFT.Foundations.tateCohomologyNegOneIso_comp_tateNegSeamBottom hS
  have happ := congrArg
    (fun m : tateCohomology S.X₃ (-1) ⟶
        cokernel (CFT.Foundations.tateH0Norm S.X₁) =>
      m.hom (tateNegOneClass S.X₃ x hx)) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- Rewrite the LHS of `happ` through the recipe.
  rw [← hkelt, CFT.Foundations.tateNegSeamBottom, ModuleCat.hom_comp, LinearMap.comp_apply,
    htr] at happ
  -- Apply `normQuotient.inv` to both sides of `happ` and cancel `normQuotient.inv ∘ hom`.
  have hgoal := congrArg
    (fun z : (cokernel (CFT.Foundations.tateH0Norm S.X₁) : ModuleCat.{u} k) =>
      (CFT.Foundations.tateCohomologyIsoNormQuotient S.X₁).inv.hom z) happ
  have key : (CFT.Foundations.tateCohomologyIsoNormQuotient S.X₁).inv.hom
        ((CFT.Foundations.negSeamBottom hS).hom ā)
      = (TateCohomology.δ hS (-1)).hom (tateNegOneClass S.X₃ x hx) :=
    hgoal.trans (ModuleCat.inv_hom_apply _ _)
  rw [← key]
  -- `negSeamBottom hS ā = (cokernel.π _).hom (negSeamPullbackH0 hS ā)` by definition.
  change (CFT.Foundations.tateCohomologyIsoNormQuotient S.X₁).inv.hom
      ((cokernel.π (CFT.Foundations.tateH0Norm S.X₁)).hom
        (CFT.Foundations.negSeamPullbackH0 hS ā)) = _
  rw [CFT.Foundations.negSeamPullbackH0,
    tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv]

-- Long proof (68 lines), the three questions: (1) necessary? Yes: the `n = 0` boundary needs the
-- seam pull-back `x'`, its degree-zero value `r ∈ ker N`, and injectivity of `tateNegOneToH0` to
-- compare both sides after the square `tateδ_comp_tateNegOneToH0`. (2) lemma to extract? The
-- pull-back data are Foundations definitions with their own lemmas (`negDegSeamPullback_isCocycle`,
-- `negDegSeamPullback_zero_mem_kerN`); the rest is one square chase. (3) suboptimal or circular?
-- No.
open CFT.Foundations CategoryTheory.Limits in
/-- **`n = 0` boundary Tate connecting-map identity** (blueprint.tex
`cup:tate-explicit` Prop. 2.14, boundary seam `p = -1`).

Final piece of `cup-13-5-2-1-1`. The Tate connecting map `TateCohomology.δ hS (-2)` sends the
degree-`(-2)` Tate class `tateNegClass S.X₃ 1 x hx` of a degree-`1`
complete-resolution cocycle `x` on `S.X₃` to the degree-`(-1)` Tate class
`tateNegOneClass S.X₁ r hr` of the seam-pullback representative
`r = negDegSeamPullback hS 0 x hx (fun _ => 1) ∈ ker N_G` on `S.X₁`.

Proof: apply the mono tying map `tateNegOneToH0 S.X₁ : Ĥ⁻¹ ↪ H₀`. On the target
it sends `tateNegOneClass S.X₁ r hr` to `(H0Iso).inv [r]`. On the source it
composes, via the boundary seam square `tateδ_comp_tateNegOneToH0`, with the
homology connecting map `groupHomology.δ hS 1 0`, which `groupHomologyδ_π_reduceCycle`
computes on `π (reduceCycle S.X₃ 1 x hx)` to be `π (reduceCycle S.X₁ 0 x' hx')`;
since `reduce S.X₁ 0 x' = single default r` (`reduce_apply_single_sum`,
`Fin.partialProd` of the empty tuple `= 1`), its `H₀` class is again `(H0Iso).inv [r]`.
Both sides agree, and `tateNegOneToH0` is mono, so the two Tate classes coincide. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14), n = 0 boundary seam (p = -1)
theorem tateδ_tateNegClass_boundary [DecidableEq G] {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (x : Rep.EquivariantValueFun S.X₃ (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle S.X₃ 1 x) :
    (TateCohomology.δ hS (-2)).hom (tateNegClass S.X₃ 1 x hx)
      = tateNegOneClass S.X₁
          ((CFT.Foundations.negDegSeamPullback hS 0 x hx
              : (Fin 1 → G) → S.X₁) (fun _ => (1 : G)))
          (CFT.Foundations.negDegSeamPullback_zero_mem_kerN hS x hx) := by
  classical
  have : Mono S.f := hS.mono_f
  set x' := CFT.Foundations.negDegSeamPullback hS 0 x hx with hx'def
  set hx' := CFT.Foundations.negDegSeamPullback_isCocycle hS 0 x hx with hhx'
  set r := (x' : (Fin 1 → G) → S.X₁) (fun _ => (1 : G)) with hrdef
  set hr := CFT.Foundations.negDegSeamPullback_zero_mem_kerN hS x hx with hhr
  -- It suffices to check equality after the mono tying map `tateNegOneToH0`.
  have hmono : Function.Injective (CFT.Foundations.tateNegOneToH0 S.X₁).hom := by
    have hM : Mono (CFT.Foundations.tateNegOneToH0 S.X₁) := by
      rw [CFT.Foundations.tateNegOneToH0]; infer_instance
    exact (ModuleCat.mono_iff_injective _).1 hM
  apply hmono
  -- RHS through the tying map: `(H0Iso).inv [r]`.
  have hRHS : (CFT.Foundations.tateNegOneToH0 S.X₁).hom (tateNegOneClass S.X₁ r hr)
      = (groupHomology.H0Iso S.X₁).inv.hom (((Rep.coinvariantsMk k G).app S.X₁).hom r) := by
    rw [CFT.Foundations.tateNegOneToH0, ModuleCat.hom_comp, LinearMap.comp_apply,
      tateNegOneClass, ModuleCat.hom_inv_apply, ← ModuleCat.comp_apply,
      ModuleCat.kernelIsoKer_inv_kernel_ι]
    rfl
  rw [hRHS]
  -- LHS through the tying map, via the boundary seam square.
  have hsq := CFT.Foundations.tateδ_comp_tateNegOneToH0 hS
  have happ := congrArg
    (fun m : tateCohomology S.X₃ (-2) ⟶ groupHomology S.X₁ 0 =>
      m.hom (tateNegClass S.X₃ 1 x hx)) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- source transport through the comparison iso `Ĥ⁻² ≅ H₁`.
  have hsrc : (CFT.Foundations.tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).hom.hom
        (tateNegClass S.X₃ 1 x hx)
      = (groupHomology.π S.X₃ 1).hom (CFT.Foundations.reduceCycle S.X₃ 1 x hx) := by
    have hrfl : tateNegClass S.X₃ 1 x hx
        = (CFT.Foundations.tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).inv.hom
            ((groupHomology.π S.X₃ 1).hom (CFT.Foundations.reduceCycle S.X₃ 1 x hx)) := rfl
    rw [hrfl]
    exact ModuleCat.hom_inv_apply _ _
  rw [hsrc] at happ
  refine happ.symm.trans ?_
  rw [CFT.Foundations.groupHomologyδ_π_reduceCycle hS 0 x hx]
  -- Now: `π (reduceCycle S.X₁ 0 x' hx') = (H0Iso).inv [r]`.
  -- `π A 0 = cyclesIso₀.hom ≫ H0π`, and `H0π = coinvariantsMk ≫ H0Iso.inv`.
  rw [← groupHomology.cyclesIso₀_comp_H0π, ModuleCat.comp_apply,
    ← groupHomology.coinvariantsMk_comp_H0Iso_inv, ModuleCat.comp_apply]
  -- reduce the cycle representative to `r` via `chainsIso₀` evaluation.
  have heq : groupHomology.iCycles S.X₁ 0
      = (groupHomology.cyclesIso₀ S.X₁).hom ≫ (groupHomology.chainsIso₀ S.X₁).inv := by
    rw [← Category.id_comp (groupHomology.iCycles S.X₁ 0),
      ← (groupHomology.cyclesIso₀ S.X₁).hom_inv_id, Category.assoc,
      groupHomology.cyclesIso₀_inv_comp_iCycles]
  have hcyc : (groupHomology.cyclesIso₀ S.X₁).hom.hom
        (CFT.Foundations.reduceCycle S.X₁ 0 x' hx')
      = (groupHomology.chainsIso₀ S.X₁).hom.hom (CFT.Foundations.reduce S.X₁ 0 x') := by
    have hval := CFT.Foundations.iCycles_reduceCycle S.X₁ 0 x' hx'
    rw [heq, ModuleCat.comp_apply] at hval
    rw [← hval, ModuleCat.hom_inv_apply]
  rw [hcyc]
  -- `chainsIso₀.hom` is evaluation at `default`; `reduce S.X₁ 0 x' default = r`.
  have hev : (groupHomology.chainsIso₀ S.X₁).hom.hom (CFT.Foundations.reduce S.X₁ 0 x')
      = r := by
    have hpp : (Fin.partialProd (default : Fin 0 → G)) = fun _ => (1 : G) := by
      funext i; fin_cases i; exact Fin.partialProd_zero _
    rw [CFT.Foundations.reduce_apply_single_sum, map_sum,
      Finset.sum_eq_single (default : Fin 0 → G)]
    · simp only [groupHomology.chainsIso₀, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
        hrdef, hx'def, hpp]
      exact Finsupp.single_eq_same
    · intro b _ hb; exact absurd (Subsingleton.elim b default) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hev]

/-- **Second-slot chain representative of `tateCocycleClass B 1 y hy` in the
`Hom_G(X_•, B)` cochain complex.**  From the inhomogeneous `1`-cocycle `y` (with
`hy : ∂y = 0`) we build a degree-`1` cycle of `homCochainComplex B` by:

* forming the inhomogeneous cocycle class `groupCohomology.cocyclesMk y hy` in
  `(inhomogeneousCochains B).cycles 1`;
* transporting it to the Tate complex through the degree-`1` cycles seam iso
  `CFT.Foundations.tateCyclesIsoPosOne` (the Tate complex agrees with the
  cochains complex in degrees `≥ 0`);
* transporting the Tate cycle across the comparison chain iso
  `tateComplexIsoLinearYoneda` into `homCochainComplex B`.

This is the `Ĥ¹(G,B)` chain-level input for the general cup representative
`CFT.Cup.tateCup_homologyπ_tmul` at the snake-free `(-2,1)` corner. -/
-- blueprint.tex cup:tate (first sentence); cup:tate-explicit (q = 1 factor)
noncomputable def tateCocycleClassHomCochainCycle (B : Rep k G)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (homCochainComplex B).cycles 1 :=
  (HomologicalComplex.cyclesMap (tateComplexIsoLinearYoneda B).hom 1).hom
    ((CFT.Foundations.tateCyclesIsoPosOne B).inv.hom (groupCohomology.cocyclesMk y hy))

set_option backward.isDefEq.respectTransparency.types false in
/-- **Second-factor `iCycles` value (block (B) of `cup-…-3-2-1`).**  The degree-`1`
second-slot chain representative `tateCocycleClassHomCochainCycle B y hy`, pushed
through the cycles inclusion `(homCochainComplex B).iCycles 1`, is the
`Rep`-morphism `X_1 ⟶ B` whose value on the complete-resolution basis generator
`(mixedPosIso k G 1).inv (single g 1)` (`g : Fin 2 → G`) is the homogeneous form
`Psi B 1 y g`.  This is the second (`X_1`) factor of the `(-2,1)` diagonal t-sum
`Dstd_phi_negTwo_one_hom_mixedDomainIso_inv_single`, contracted against
`iCycles zb`; specialized at `g = Fin.snoc (fun j => t j.rev) (sigmaLast 1 σ)`
it supplies the `Psi B 1 y (…)` content of `tateNegTwoQ1CupElement_eq_sum`.

Proof (snake-free): naturality of `iCycles` for `cyclesMap` of the comparison
bridge (`HomologicalComplex.cyclesMap_i`) reduces the value to
`(tateComplexIsoLinearYoneda B).hom.f 1` applied to `(tateComplex B).iCycles 1`
of the transported cocycle; the cycles seam `tateCyclesIsoPosOne_inv_iCycles`
and `iCocycles_mk` identify the latter with `y`; and
`tateComplexIsoLinearYoneda_hom_f_ofNat` together with
`Rep.diagonalHomEquiv.symm` / `diagonalHomEquiv_symm_apply` evaluate the
resulting cochain on the generator to `Psi B 1 y g`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, q = 1 factor); (-2,1) diagonal second factor
theorem iCycles_tateCocycleClassHomCochainCycle_apply [DecidableEq G] (B : Rep k G)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (g : Fin 2 → G) :
    (((homCochainComplex B).iCycles 1).hom
        (tateCocycleClassHomCochainCycle B y hy)).hom
      ((mixedPosIso k G 1).inv.hom (MonoidAlgebra.single g (1 : k)))
      = Psi B 1 y g := by
  -- The transported cochain evaluates as `(diagonalHomEquiv 1 B).symm y`.
  have hval : ((tateComplexIsoLinearYoneda B).hom.f (1 : ℤ)).hom y
      = (Rep.diagonalHomEquiv k G 1 B).symm y := by
    rw [show (tateComplexIsoLinearYoneda B).hom.f (1 : ℤ)
        = (tateComplexIsoLinearYoneda B).hom.f (Int.ofNat 1) from rfl,
      tateComplexIsoLinearYoneda_hom_f_ofNat]
    rw [Rep.diagonalHomEquiv]
    simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
    rw [Linear.homCongr_symm_apply]
    simp only [Iso.refl_inv, Category.comp_id]
    congr 1
  -- Naturality of `iCycles` for the comparison-bridge `cyclesMap`.
  have hnat := congr($(HomologicalComplex.cyclesMap_i
      (tateComplexIsoLinearYoneda B).hom (1 : ℤ)).hom
    ((CFT.Foundations.tateCyclesIsoPosOne B).inv.hom (groupCohomology.cocyclesMk y hy)))
  simp only [ModuleCat.comp_apply] at hnat
  -- `(tateComplex B).iCycles 1` of the transported cocycle is `y`.
  have key : ((tateComplex B).iCycles (1 : ℤ)).hom
      ((CFT.Foundations.tateCyclesIsoPosOne B).inv.hom (groupCohomology.cocyclesMk y hy)) = y := by
    have e1 : ((tateComplex B).iCycles (1 : ℤ)).hom
        ((CFT.Foundations.tateCyclesIsoPosOne B).inv.hom (groupCohomology.cocyclesMk y hy))
        = ((groupCohomology.inhomogeneousCochains B).iCycles 1).hom
            (groupCohomology.cocyclesMk y hy) := by
      have h := congr($(CFT.Foundations.tateCyclesIsoPosOne_inv_iCycles B).hom
        (groupCohomology.cocyclesMk y hy))
      simp only [ModuleCat.comp_apply] at h
      exact h
    rw [e1]
    exact groupCohomology.iCocycles_mk y hy
  have step : ((homCochainComplex B).iCycles 1).hom (tateCocycleClassHomCochainCycle B y hy)
      = ((tateComplexIsoLinearYoneda B).hom.f (1 : ℤ)).hom
          (((tateComplex B).iCycles (1 : ℤ)).hom
            ((CFT.Foundations.tateCyclesIsoPosOne B).inv.hom
              (groupCohomology.cocyclesMk y hy))) := hnat
  rw [step, key, hval]
  change (Rep.Hom.hom ((Rep.diagonalHomEquiv k G 1 B).symm y)) (MonoidAlgebra.single g 1) =
    Psi B 1 y g
  rw [CFT.Foundations.diagonalHomEquiv_symm_apply]
  rfl

/-- **(-2,1) canonical-diagonal cup cochain, generic-factor distribution.**
For the CANONICAL diagonal approximation `Dstd` and *any* cochains
`f : X_{-2} ⟶ A`, `g : X_1 ⟶ B`, the underlying degree-`(-1)` cup cochain
`cochainCup Dstd φ (-2) 1 f g` evaluated on the degree-`(-1)` complete-resolution
basis generator `(mixedDomainIso k G 1).inv (single σ 1)` distributes over the
landed diagonal `t`-sum `Dstd_phi_negTwo_one_hom_mixedDomainIso_inv_single`:
the `X_{-2}` factor `f` and the `X_1` factor `g` contract each pure tensor and
`φ` pairs them.  This is the type-clean core of the assembly; the two factor
values are substituted in `cochainCup_Dstd_negTwo_one_iCycles_apply`.

Proof (snake-free).  `cochainCup_def` reduces the LHS to
`Dstd.φ (-2) 1 ≫ (f ⊗ g) ≫ φ` on the generator; `Rep.hom_comp` /
`IntertwiningMap.comp_apply` peel the composite; the landed diagonal value
rewrites `Dstd.φ (-2) 1` on the generator to the finite `t`-sum; `map_sum`
(through the `Rep`-tensor `IntertwiningMap`) distributes `(f ⊗ g)` and `φ`,
and `IntertwiningMap.tensor_apply` contracts each pure tensor. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, corner (-2,1); canonical-diagonal cochain, generic)
theorem cochainCup_Dstd_negTwo_one_apply_gen [DecidableEq G] (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C)
    (f : (CFT.Foundations.completeStandardComplex k G).X (-2) ⟶ A)
    (g : (CFT.Foundations.completeStandardComplex k G).X 1 ⟶ B) (σ : Fin 1 → G) :
    (cochainCup (Dstd k G) φ (-2) 1 f g).hom
      ((mixedDomainIso k G 1).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = ∑ t : Fin 1 → G, φ.hom
          (f.hom ((mixedNegIso k G 1 1).inv.hom
              (MonoidAlgebra.single (fun i => Fin.append σ t (finCongr (Nat.add_comm 1 1) i))
                (1 : k)))
            ⊗ₜ[k] g.hom ((mixedPosIso k G 1).inv.hom
              (MonoidAlgebra.single (Fin.snoc (fun j => t j.rev) (sigmaLast 1 σ)) (1 : k)))) := by
  rw [cochainCup_def]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [Dstd_phi_negTwo_one_hom_mixedDomainIso_inv_single, Rep.hom_tensorHom]
  rw [map_sum ((Rep.Hom.hom f).tensor (Rep.Hom.hom g))]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Representation.IntertwiningMap.tensor_apply]

set_option backward.isDefEq.respectTransparency.types false in
/-- **(-2,1) canonical-diagonal cup cochain value — block (C), the assembly**
(deliverable of `cup-13-5-2-3-2-2-3-1-2-1-1-3-1-3-2-1-3`).  For the CANONICAL
diagonal approximation `Dstd`, the underlying degree-`(-1)` cup cochain
`cochainCup Dstd φ (-2) 1 (iCycles za) (iCycles zb)` evaluated on the degree-`(-1)`
complete-resolution basis generator `(mixedDomainIso k G 1).inv (single (fun _ => 1) 1)`
equals the clean contraction sum `tateNegTwoQ1CupElement A B C φ x y`
(`= ∑_τ φ(x![1,τ] ⊗ τ·y(τ⁻¹))`, `tateNegTwoQ1CupElement_eq_sum`).

Proof (snake-free).  The generic-factor distribution
`cochainCup_Dstd_negTwo_one_apply_gen` (at `σ = fun _ => 1`) reduces the LHS to
the `t`-sum of `φ.hom (f.hom (…) ⊗ₜ g.hom (…))`; the two factor-value lemmas
(`iCycles_tateNegTwoHomCycle_hom_mixedNegIso_inv_single`, block (A), giving
`x` on the `X_{-2}` tuple, and `iCycles_tateCocycleClassHomCochainCycle_apply`,
block (B), giving `Psi B 1 y` on the `X_1` tuple) substitute the two factor
values, matching `tateNegTwoQ1CupElement` termwise. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, corner (-2,1); canonical-diagonal cochain value)
theorem cochainCup_Dstd_negTwo_one_iCycles_apply [DecidableEq G] (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (cochainCup (Dstd k G) φ (-2) 1
        (((homCochainComplex A).iCycles (-2)).hom (tateNegTwoHomCycle A x hx))
        (((homCochainComplex B).iCycles 1).hom
          (tateCocycleClassHomCochainCycle B y hy))).hom
      ((mixedDomainIso k G 1).inv.hom
        (MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k)))
      = tateNegTwoQ1CupElement A B C φ x y := by
  classical
  rw [cochainCup_Dstd_negTwo_one_apply_gen, tateNegTwoQ1CupElement_def]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  erw [iCycles_tateNegTwoHomCycle_hom_mixedNegIso_inv_single,
    iCycles_tateCocycleClassHomCochainCycle_apply]

/-- **Underlying cochain of the cocycle-level cup `cyclesCup`** is the cochain-level
cup of the underlying cocycles.  (Local copy of the private
`HomComplexConnecting.iCycles_cyclesCup`, needed here for the canonical-`Dstd`
corner cochain comparison.) -/
private lemma iCycles_cyclesCup' {A B C : Rep k G} (D : DiagonalApprox k G)
    (φ : A ⊗ B ⟶ C) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q) :
    ((homCochainComplex C).iCycles (p + q)).hom ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb))
      = cochainCup D φ p q (((homCochainComplex A).iCycles p).hom za)
          (((homCochainComplex B).iCycles q).hom zb) := by
  rw [← ModuleCat.comp_apply]
  simp only [cyclesCup, HomologicalComplex.liftCycles_i,
    cochainCupMap, cochainCupBilin]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **(-2,1) target-column `iCycles` value on the complete-resolution generator.**
The degree-`(-1)` target chain representative `tateNegOneHomCycle C E hv`, read
through the cycles inclusion `(homCochainComplex C).iCycles (-1)` as a `G`-map
`X_{-1} ⟶ C`, takes the value `E` on the complete-resolution basis generator
`(mixedDomainIso k G 1).inv (single (fun _ => 1) 1)`.

This is the `C`-side analogue at degree `(-1)` of the first-slot value lemma
`iCycles_tateNegTwoHomCycle_hom_mixedNegIso_inv_single` (block (A)).  Its proof
unwinds `tateNegOneHomCycle = cyclesMap (tateComplexIsoLinearYoneda C).hom (-1)
(tateNegOneTateCycle C E hv)`, pushes `iCycles` through `cyclesMap`
(`HomologicalComplex.cyclesMap_i`), and evaluates the negative-degree comparison
component on the generator via the `-1` seam data of `tateNegOneTateCycle`
(`chainsIso₀`).  Deferred to a dedicated child task. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, corner (-2,1); target `(-1)` factor value)
theorem iCycles_tateNegOneHomCycle_hom_gen [DecidableEq G] (C : Rep k G) (E : C)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom E) = 0) :
    (((homCochainComplex C).iCycles (-1)).hom (tateNegOneHomCycle C E hv)).hom
        ((mixedDomainIso k G 1).inv.hom
          (MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k)))
      = E := by
  classical
  -- Step A: push `iCycles (-1)` through the comparison `cyclesMap`.
  have key := HomologicalComplex.cyclesMap_i (tateComplexIsoLinearYoneda C).hom (-1 : ℤ)
  have hA := congrArg
    (fun m : (tateComplex C).cycles (-1) ⟶ (homCochainComplex C).X (-1) =>
      m.hom (tateNegOneTateCycle C E hv)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hA
  rw [tateNegOneHomCycle, hA]
  -- Step B: the source-cycle `iCycles (-1)` value is `(chainsIso₀ C).inv E`.
  have e1 : ∀ v : ((tateComplex C).sc' (-2) (-1) 0).cycles,
      ((tateComplex C).iCycles (-1)).hom
          (((tateComplex C).cyclesIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom v)
        = ((tateComplex C).sc' (-2) (-1) 0).iCycles.hom v := fun v => by
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
    rfl
  have hB : ((tateComplex C).iCycles (-1)).hom (tateNegOneTateCycle C E hv)
      = (groupHomology.chainsIso₀ C).inv.hom E := by
    rw [tateNegOneTateCycle, e1, ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  rw [hB]
  -- Step C: the negative comparison component is `componentNeg C 0`.
  have hf : (tateComplexIsoLinearYoneda C).hom.f (-1)
      = (tateComplexIsoLinearYoneda.componentNeg C 0).hom := rfl
  rw [hf]
  -- Step D: evaluate the transpose morphism on the generator (target-factor helper).
  change (tateComplexIsoLinearYoneda.componentNegEquiv C 0
      ((groupHomology.chainsIso₀ C).inv.hom E)).hom
        ((mixedDomainIso k G 1).inv.hom
          (MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k)))
      = E
  exact componentNegEquiv_zero_chainsIso₀_inv_gen C E

/-- **(-2,1) canonical-diagonal cup corner: `Ĥ⁻¹(C)` class = target cycle class**
(deliverable of `cup-13-5-2-3-2-2-3-1-2-1-1-3-1-3-2-2-1`).  For the CANONICAL
diagonal approximation `Dstd`, the degree-`(-1)` homology class of the explicit
corner cocycle cup `cyclesCup Dstd φ (-2) 1 (za ⊗ zb)` (with the two
complete-resolution chain representatives `za := tateNegTwoHomCycle A x hx`,
`zb := tateCocycleClassHomCochainCycle B y hy`) equals the class of the target
`C`-side cycle `tateNegOneHomCycle C E hv` (`E := tateNegTwoQ1CupElement A B C φ x y`).

This is the `Dstd`-only heart of the corner identity.  Its proof compares the two
underlying degree-`(-1)` cochains `X_{-1} ⟶ C` (both `G`-maps): the cup side has
value `E` on the complete-resolution generator by
`cochainCup_Dstd_negTwo_one_iCycles_apply` (block C), and the target side is the
cochain of `tateNegOneHomCycle` transported through `tateComplexIsoLinearYoneda` /
`chainsIso₀`; agreeing on the (cyclically-)generating basis they are equal (or
differ by an explicit boundary via `cochainCup_leibniz`), hence homologous.  The
arbitrary-`D` case reduces to this one at the homology level (D-independence of the
cup homology class, `tateCup_homologyπ_tmul`).  See
`homologyπ_cyclesCup_negTwo_one_eq_tateNegOneHomCycle`. -/
-- blueprint.tex cup:tate (Prop. 2.13); cup:tate-explicit (Prop. 2.14, corner (-2,1); Dstd)
theorem homologyπ_cyclesCup_Dstd_negTwo_one_eq_tateNegOneHomCycle [DecidableEq G]
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y)) = 0) :
    ((homCochainComplex C).homologyπ (-1)).hom
        ((cyclesCup (Dstd k G) φ (-2) 1).hom
          (tateNegTwoHomCycle A x hx ⊗ₜ[k] tateCocycleClassHomCochainCycle B y hy))
      = ((homCochainComplex C).homologyπ (-1)).hom
          (tateNegOneHomCycle C (tateNegTwoQ1CupElement A B C φ x y) hv) := by
  classical
  set za := tateNegTwoHomCycle A x hx with hza
  set zb := tateCocycleClassHomCochainCycle B y hy with hzb
  set tNQ := tateNegTwoQ1CupElement A B C φ x y with htNQ
  -- The complete-resolution basis generator of `X_{-1}`.
  set gen1 : (CFT.Foundations.completeStandardComplex k G).X (-(1 : ℤ)) :=
    (mixedDomainIso k G 1).inv.hom (MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k))
    with hgen1
  -- It suffices to prove the two degree-`(-1)` cycles are equal.
  refine congrArg (((homCochainComplex C).homologyπ (-1)).hom) ?_
  -- `iCycles (-1)` is mono ⟹ reduce to equality of underlying `G`-cochains.
  apply (ModuleCat.mono_iff_injective ((homCochainComplex C).iCycles (-1))).mp inferInstance
  -- Both are `G`-maps `X_{-1} ⟶ C`; agreeing on the single generator forces equality.
  apply repHomExt_negOne C
  -- LHS value on the generator `= tNQ` (block C).
  have hL : (((homCochainComplex C).iCycles ((-2) + 1)).hom
        ((cyclesCup (Dstd k G) φ (-2) 1).hom (za ⊗ₜ[k] zb))).hom gen1 = tNQ := by
    rw [iCycles_cyclesCup']
    exact cochainCup_Dstd_negTwo_one_iCycles_apply A B C φ x hx y hy
  -- RHS value on the generator `= tNQ` (target factor).
  have hR : (((homCochainComplex C).iCycles (-1)).hom (tateNegOneHomCycle C tNQ hv)).hom gen1
      = tNQ := iCycles_tateNegOneHomCycle_hom_gen C tNQ hv
  exact hL.trans hR.symm

/-- **(-2,1) cup corner: `Ĥ⁻¹(C)` class = target cycle class, arbitrary diagonal
approximation** (deliverable of `cup-13-5-2-3-2-2-3-1-2-1-1-3-1-3-2-2`).  For *any*
diagonal approximation `D`, the degree-`(-1)` homology class of the explicit corner
cocycle cup `cyclesCup D φ (-2) 1 (za ⊗ zb)` equals the class of the target `C`-side
cycle `tateNegOneHomCycle C E hv` (`E := tateNegTwoQ1CupElement A B C φ x y`).

Proof (snake-free).  Although `cochainCup D` is `D`-dependent (arbitrary `D` differ
by an explicit coboundary, `cochainCup_leibniz`), its *homology class* is
`D`-independent: applying the general class-level cup representative
`tateCup_homologyπ_tmul` to both `D` and the canonical `Dstd` — with the same chain
factors `za`, `zb` and the classes `u := bridge_A⁻¹ [za]`, `v := bridge_B⁻¹ [zb]`
they represent — presents both `homologyπ(-1)(cyclesCup D …)` and
`homologyπ(-1)(cyclesCup Dstd …)` as `bridge_C(tateCup(u ⊗ v))`, hence equal.  The
`Dstd` case is then
`homologyπ_cyclesCup_Dstd_negTwo_one_eq_tateNegOneHomCycle`.  `(-2)+1 = -1`
definitionally in `ℤ`, so no degree `eqToHom` is needed on the cup side. -/
-- blueprint.tex cup:tate (Prop. 2.13) general cup representative;
-- cup:tate-explicit (Prop. 2.14, corner (-2,1); D-independence at the class level)
theorem homologyπ_cyclesCup_negTwo_one_eq_tateNegOneHomCycle [DecidableEq G]
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y)) = 0)
    (D : DiagonalApprox k G) :
    ((homCochainComplex C).homologyπ (-1)).hom
        ((cyclesCup D φ (-2) 1).hom
          (tateNegTwoHomCycle A x hx ⊗ₜ[k] tateCocycleClassHomCochainCycle B y hy))
      = ((homCochainComplex C).homologyπ (-1)).hom
          (tateNegOneHomCycle C (tateNegTwoQ1CupElement A B C φ x y) hv) := by
  classical
  set za := tateNegTwoHomCycle A x hx with hza
  set zb := tateCocycleClassHomCochainCycle B y hy with hzb
  -- The two factor classes represented by `za`, `zb` under the comparison bridges.
  set u := (tateCohomologyIsoLinearYonedaHomology A (-2)).inv.hom
             (((homCochainComplex A).homologyπ (-2)).hom za) with hu_def
  set v := (tateCohomologyIsoLinearYonedaHomology B 1).inv.hom
             (((homCochainComplex B).homologyπ 1).hom zb) with hv_def
  have hu : (tateCohomologyIsoLinearYonedaHomology A (-2)).hom.hom u
      = ((homCochainComplex A).homologyπ (-2)).hom za := by
    rw [hu_def, ModuleCat.hom_inv_apply]
  have hvb : (tateCohomologyIsoLinearYonedaHomology B 1).hom.hom v
      = ((homCochainComplex B).homologyπ 1).hom zb := by
    rw [hv_def, ModuleCat.hom_inv_apply]
  -- General class-level cup representative for both `D` and `Dstd`.
  have key1 := tateCup_homologyπ_tmul D φ (-2) 1 za zb u v hu hvb
  have key2 := tateCup_homologyπ_tmul (Dstd k G) φ (-2) 1 za zb u v hu hvb
  -- Both cup homology classes coincide (D-independence at the class level); then
  -- the `Dstd` case is `homologyπ_cyclesCup_Dstd_negTwo_one_eq_tateNegOneHomCycle`.
  refine (?_ :
      ((homCochainComplex C).homologyπ (-1)).hom
          ((cyclesCup D φ (-2) 1).hom (za ⊗ₜ[k] zb))
        = ((homCochainComplex C).homologyπ (-1)).hom
          ((cyclesCup (Dstd k G) φ (-2) 1).hom (za ⊗ₜ[k] zb))).trans
    (homologyπ_cyclesCup_Dstd_negTwo_one_eq_tateNegOneHomCycle A B C φ x hx y hy hv)
  -- `bridge_C⁻¹(homπ(cupD)) = tateCup(u ⊗ v) = bridge_C⁻¹(homπ(cupDstd))`; the
  -- bridge is an iso, so the two cup homology classes agree.
  have heq := key1.symm.trans key2
  have h2 := congrArg
    (fun z => (tateCohomologyIsoLinearYonedaHomology C ((-2) + 1)).hom.hom z) heq
  rw [ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply] at h2
  exact h2

/-- **Comparison-bridge identity for the second-slot chain representative**
(deliverable of `cup-13-5-2-3-2-2-3-1-2-1-1-3-1-2`).  Under the comparison bridge
`tateCohomologyIsoLinearYonedaHomology B 1 : Ĥ¹(G,B) ≅ H¹(Hom_G(X_•, B))`, the
second-slot class `tateCocycleClass B 1 y hy` is represented by the explicit
degree-`1` cycle `tateCocycleClassHomCochainCycle B y hy`.

Proof (snake-free): the Tate-complex homology class of the transported cycle
`(tateCyclesIsoPosOne B).inv (cocyclesMk y hy)` is `tateCocycleClass B 1 y hy`
(`tateCyclesIsoPosOne_inv_homologyπ` combined with
`tateCohomologyIsoGroupCohomology_eq`); pushing it through the
`homologyπ`-naturality of the cochain comparison
(`homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom`) yields the bridge
identity, the residual `eqToHom (tateCohomology_def …)` being the identity. -/
-- blueprint.tex cup:tate (first sentence) — second-slot cocycle-class chain representative
theorem tateCohomologyIsoLinearYonedaHomology_hom_tateCocycleClass (B : Rep k G)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (tateCohomologyIsoLinearYonedaHomology B 1).hom.hom (tateCocycleClass B 1 y hy)
      = ((homCochainComplex B).homologyπ 1).hom
          (tateCocycleClassHomCochainCycle B y hy) := by
  set z : (tateComplex B).cycles 1 :=
    (CFT.Foundations.tateCyclesIsoPosOne B).inv.hom (groupCohomology.cocyclesMk y hy) with hz
  -- Step A : the Tate-complex homology class of `z` is `tateCocycleClass B 1 y hy`.
  have hA : ((tateComplex B).homologyπ 1).hom z = tateCocycleClass B 1 y hy := by
    have key := congr(($(CFT.Foundations.tateCyclesIsoPosOne_inv_homologyπ B)).hom
      (groupCohomology.cocyclesMk y hy))
    simp only [ModuleCat.comp_apply] at key
    rw [hz, key]
    unfold tateCocycleClass
    rw [CFT.Foundations.tateCohomologyIsoGroupCohomology_eq]
    rfl
  -- Step B : transport through the comparison bridge.
  have hb := congr(($(homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom B 1)).hom z)
  simp only [ModuleCat.comp_apply] at hb
  rw [hA] at hb
  -- eqToHom of the (rfl) `tateCohomology_def` acts as the identity on elements.
  rw [show (eqToHom (CFT.Foundations.tateCohomology_def B 1).symm).hom
        (tateCocycleClass B 1 y hy) = tateCocycleClass B 1 y hy from rfl] at hb
  exact hb

/-- **General-degree comparison-bridge identity for the second-slot chain
representative.**  The `N ≥ 1` analogue of
`tateCohomologyIsoLinearYonedaHomology_hom_tateCocycleClass`.  Under the
comparison bridge `tateCohomologyIsoLinearYonedaHomology B N : Ĥᴺ(G,B) ≅
Hᴺ(Hom_G(X_•, B))`, the second-slot class `tateCocycleClass B N y hy` is
represented by the explicit degree-`N` cycle `tateCocycleClassHomCochainCycleGen`.
This is the `hv` input of `tateCup_homologyπ_tmul` at general degree.

Proof (snake-free): identical to the `N = 1` case with the general-degree cycles
seam iso `tateCyclesIsoPos`/`tateCyclesIsoPos_inv_homologyπ` in place of the
hard-coded degree-`1` versions.  Step A: the Tate-complex homology class of the
transported cycle is `tateCocycleClass B N y hy`
(`tateCyclesIsoPos_inv_homologyπ` combined with
`tateCohomologyIsoGroupCohomology_eq`); Step B: push it through the
`homologyπ`-naturality of the cochain comparison
(`homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom`), the residual
`eqToHom (tateCohomology_def …)` being the identity. -/
-- blueprint.tex cup:tate (first sentence) — general-degree cocycle-class chain representative
theorem tateCohomologyIsoLinearYonedaHomology_hom_tateCocycleClassGen (B : Rep k G) (N : ℕ)
    [NeZero N] (y : (Fin N → G) → B) (hy : inhomogeneousCochains.d B N y = 0) :
    (tateCohomologyIsoLinearYonedaHomology B (N : ℤ)).hom.hom (tateCocycleClass B N y hy)
      = ((homCochainComplex B).homologyπ (N : ℤ)).hom
          (tateCocycleClassHomCochainCycleGen B N y hy) := by
  set z : (tateComplex B).cycles (N : ℤ) :=
    (CFT.Foundations.tateCyclesIsoPos B N).inv.hom (groupCohomology.cocyclesMk y hy) with hz
  -- Step A : the Tate-complex homology class of `z` is `tateCocycleClass B N y hy`.
  have hA : ((tateComplex B).homologyπ (N : ℤ)).hom z = tateCocycleClass B N y hy := by
    have key := congr(($(CFT.Foundations.tateCyclesIsoPos_inv_homologyπ B N)).hom
      (groupCohomology.cocyclesMk y hy))
    simp only [ModuleCat.comp_apply] at key
    rw [hz, key]
    unfold tateCocycleClass
    rw [CFT.Foundations.tateCohomologyIsoGroupCohomology_eq]
    rfl
  -- Step B : transport through the comparison bridge.
  have hb := congr(($(homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom B (N : ℤ))).hom z)
  simp only [ModuleCat.comp_apply] at hb
  rw [hA] at hb
  -- eqToHom of the (rfl) `tateCohomology_def` acts as the identity on elements.
  rw [show (eqToHom (CFT.Foundations.tateCohomology_def B (N : ℤ)).symm).hom
        (tateCocycleClass B N y hy) = tateCocycleClass B N y hy from rfl] at hb
  exact hb

/-- **Cochain-level formula for the second-slot Tate dimension-shift connecting
map on cocycle representatives** (blueprint `cup:tate-explicit`, induction step
for `tateCup_explicit_p0`).

For a short exact sequence `S : 0 → S.X₁ → S.X₂ → S.X₃ → 0` of `Rep k G` and a
degree `q ≥ 1`, the Tate connecting homomorphism `TateCohomology.δ hS q` acts on the class
`tateCocycleClass S.X₃ q y hy` of an inhomogeneous `q`-cocycle `y ∈ Zᵍ(G, S.X₃)`
by the standard *snake-lemma cochain* computation: choose a cochain lift
`u : Gᵍ → S.X₂` of `y` along `S.g` (`hu`), apply the coboundary
`∂(u)` and descend it into `S.X₁` along `S.f` to obtain an explicit
`(q+1)`-cochain `x` with `S.f ∘ x = ∂(u)` (`hx`); then `x` is a `(q+1)`-cocycle
and `TateCohomology.δ hS q [y] = [x]` in `Ĥ^{q+1}(G, S.X₁)` (up to the degree bridge
`(q:ℤ)+1 = q+1`).

The snake computation is genuine (via `groupCohomology.δ_apply`); it is combined
with the positive-range comparison `tateδ_comp_isoGroupCohomology`, which
intertwines `TateCohomology.δ` with `groupCohomology.δ` (its own proof deferred to
`tate-nakayama-4-1-2-2-1-1-2`).

No added hypotheses beyond the SES: this holds for *any* short exact sequence,
in particular the dimension-shift sequences with Tate-acyclic middle term used by
`tateδIsoOfAcyclicMiddle` / `isIso_tateδ_of_acyclic_middle`. Keep `q ≥ 1`
(`NeZero q`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): dimension-shift connecting map on cocycles
theorem tateδ_tateCocycleClass {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (q : ℕ) [NeZero q]
    (y : (Fin q → G) → S.X₃) (hy : inhomogeneousCochains.d S.X₃ q y = 0)
    (u : (Fin q → G) → S.X₂)
    (hu : (groupCohomology.cochainsMap (MonoidHom.id G) S.g).f q u = y)
    (x : (Fin (q + 1) → G) → S.X₁)
    (hx : S.f.hom ∘ x = (groupCohomology.inhomogeneousCochains S.X₂).d q (q + 1) u)
    (hxc : inhomogeneousCochains.d S.X₁ (q + 1) x = 0) :
    (TateCohomology.δ hS (q : ℤ)).hom (tateCocycleClass S.X₃ q y hy)
      = (eqToHom (congrArg (tateCohomology S.X₁)
          (by push_cast; ring : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1))).hom
          (tateCocycleClass S.X₁ (q + 1) x hxc) := by
  have deg1 : (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) := by push_cast; ring
  -- Positive-range comparison: `TateCohomology.δ` intertwines with `groupCohomology.δ`.
  have hcomp := CFT.Foundations.tateδ_comp_isoGroupCohomology hS q
  -- Snake-lemma cochain computation for the ordinary connecting map on `[y]`.
  have hz : (groupCohomology.inhomogeneousCochains S.X₃).d q (q + 1) y = 0 := by
    rw [groupCohomology.inhomogeneousCochains.d_def]; exact hy
  have hδ := groupCohomology.δ_apply hS (i := q) (j := q + 1) rfl y hz u hu x hx
  -- Apply the comparison equation to the representative `w`.
  have happ := congrArg
    (fun m : tateCohomology S.X₃ (q : ℤ) ⟶ _ =>
      m.hom (tateCocycleClass S.X₃ q y hy)) hcomp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- Simplify `iso3.hom (iso3.inv _)` on the source representative.
  have hw : (CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₃ q).hom.hom
        (tateCocycleClass S.X₃ q y hy)
      = (groupCohomology.π S.X₃ q).hom (groupCohomology.cocyclesMk y hy) := by
    unfold tateCocycleClass
    rw [ModuleCat.hom_inv_apply]
  rw [hw] at happ
  -- Rewrite the ordinary connecting map via the snake computation.
  rw [show (groupCohomology.δ hS q (q + 1) rfl).hom
        ((groupCohomology.π S.X₃ q).hom (groupCohomology.cocyclesMk y hy))
      = (groupCohomology.π S.X₁ (q + 1)).hom (groupCohomology.cocyclesMk x hxc) from hδ] at happ
  -- `happ : π[x] = iso1.hom (eqToHom (TateCohomology.δ [y]))`.  Solve for `TateCohomology.δ [y]`.
  have hfin : (eqToHom (congrArg (tateCohomology S.X₁) deg1)).hom
        ((TateCohomology.δ hS (q : ℤ)).hom (tateCocycleClass S.X₃ q y hy))
      = tateCocycleClass S.X₁ (q + 1) x hxc := by
    have e1 : tateCocycleClass S.X₁ (q + 1) x hxc
        = (CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₁ (q + 1)).inv.hom
            ((groupCohomology.π S.X₁ (q + 1)).hom (groupCohomology.cocyclesMk x hxc)) := rfl
    rw [e1, happ, ModuleCat.inv_hom_apply]
  -- Peel off the degree `eqToHom`: it is inverse to the one in the goal.
  rw [show tateCocycleClass S.X₁ (q + 1) x hxc
        = (eqToHom (congrArg (tateCohomology S.X₁) deg1)).hom
            ((TateCohomology.δ hS (q : ℤ)).hom (tateCocycleClass S.X₃ q y hy)) from hfin.symm,
    ← ModuleCat.comp_apply, eqToHom_trans]
  simp



omit [Finite G] in
/-- **Auxiliary (`hy`-discharge) for `tateNegCupCochain_isCocycle`.** The
inhomogeneous `((n+1)+(q+1))`-cocycle relation `hy`, evaluated at the appended
tuple `Fin.append (fun i => τ i.rev) g` (length `(n+1)+(q+2) = N + 1`), rearranged
to isolate the alternating `contractNth`-face sum in terms of the single leading
face `B.ρ (h 0) (y (h ∘ succ))`.  This isolates *all* use of `hy` in the cocycle
proof of `tateNegCupCochain`, so the residual obligation is the purely
combinatorial block/seam split (via `CFT.Foundations.contractNth_append_*`) plus
the complete-resolution identity `IsCompleteResolutionCocycle.insertNth_sum`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): hy-discharge for hcocycle
theorem tateNegCupCochain_cocycle_faceSum (B : Rep k G) (n q : ℕ)
    (y : (Fin (n + 1 + (q + 1)) → G) → B)
    (hy : inhomogeneousCochains.d B (n + 1 + (q + 1)) y = 0)
    (g : Fin (q + 1 + 1) → G) (τ : Fin (n + 1) → G) :
    (∑ P : Fin (n + 1 + (q + 1) + 1), (-1 : k) ^ ((P : ℕ) + 1) •
        y (Fin.contractNth P (· * ·)
          (@Fin.append (n + 1) (q + 1 + 1) G (fun i => τ i.rev) g)))
      = - B.ρ ((@Fin.append (n + 1) (q + 1 + 1) G (fun i => τ i.rev) g) 0)
          (y (fun i => (@Fin.append (n + 1) (q + 1 + 1) G (fun i => τ i.rev) g) i.succ)) := by
  have h := congrFun hy (@Fin.append (n + 1) (q + 1 + 1) G (fun i => τ i.rev) g)
  simp only [inhomogeneousCochains.d_hom_apply] at h
  change _ = 0 at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

-- Long proof (48 lines), the three questions: (1) necessary? Yes: extracted in this pass from
-- `tateNegCup_xBlock_vanish`; the per-`hh` simplification `hins` needs three index identities
-- (`Fin.insertNth_comp_rev`, `Fin.rev_rev`, `Fin.insertNth_apply_succAbove`). (2) lemma to extract?
-- The three index identities are instances of Mathlib lemmas; `CFT.Cup.append_succAbove_castAdd` is
-- already shared. (3) suboptimal or circular? No.
/-- Step 2 of `tateNegCup_xBlock_vanish`: for a fixed left-block drop `l`, reindex the `τ`-sum
by the reversal bijection and separate the inserted coordinate
(`CFT.Cup.sum_eq_sum_insertNth`, `Fin.insertNth_comp_rev`), reducing to the `insertNth`-sum of
`x` over the inserted coordinate. -/
private theorem tateNegCup_xBlock_reindex (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (n : ℕ) (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (q : ℕ) (y : (Fin ((n + 1) + (q + 1)) → G) → B) (g' : Fin (q + 2) → G) (l : Fin (n + 1)) :
    (∑ τ : Fin (n + 1) → G, φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k]
        y (fun j => Fin.append (fun a => τ a.rev) g'
          ((Fin.castAdd (q + 2) l).succAbove j))))
      = ∑ c : Fin n → G, φ.hom ((∑ hh : G,
          (x : (Fin (n + 1) → G) → A) (Fin.insertNth l.rev hh (fun i => c i.rev)))
        ⊗ₜ[k] y (fun j => Fin.append c g'
          (Fin.cast (by omega : (n + 1) + (q + 1) = n + (q + 2)) j)))  := by
  classical
  -- reversal bijection on basis tuples: `e σ = fun i => σ i.rev`
  let e : (Fin (n + 1) → G) ≃ (Fin (n + 1) → G) :=
    { toFun := fun σ i => σ i.rev
      invFun := fun σ i => σ i.rev
      left_inv := fun σ => by funext i; simp [Fin.rev_rev]
      right_inv := fun σ => by funext i; simp [Fin.rev_rev] }
  rw [← Equiv.sum_comp e (fun τ => φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k]
      y (fun j => Fin.append (fun a => τ a.rev) g'
        ((Fin.castAdd (q + 2) l).succAbove j))))]
  rw [CFT.Cup.sum_eq_sum_insertNth n l]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  -- per fixed base `c`: simplify each `hh`-summand, then pull `∑ hh` out of the tensor.
  have hins : ∀ hh : G,
      (fun τ : Fin (n + 1) → G => φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k]
          y (fun j => Fin.append (fun a => τ a.rev) g'
            ((Fin.castAdd (q + 2) l).succAbove j)))) (e (Fin.insertNth l hh c))
        = φ.hom ((x : (Fin (n + 1) → G) → A) (Fin.insertNth l.rev hh (fun i => c i.rev))
            ⊗ₜ[k] y (fun j => Fin.append c g'
              (Fin.cast (by omega : (n + 1) + (q + 1) = n + (q + 2)) j))) := by
    intro hh
    have hx1 : (e (Fin.insertNth l hh c))
        = Fin.insertNth (α := fun _ : Fin (n + 1) => G) l.rev hh (fun i : Fin n => c i.rev) := by
      have hcr := Fin.insertNth_comp_rev l hh c
      change (fun i : Fin (n + 1) => (Fin.insertNth (α := fun _ : Fin (n + 1) => G) l hh c) i.rev)
          = _
      rw [show (fun i : Fin (n + 1) =>
              (Fin.insertNth (α := fun _ : Fin (n + 1) => G) l hh c) i.rev)
            = (Fin.insertNth (α := fun _ : Fin (n + 1) => G) l hh c) ∘ Fin.rev from rfl, hcr]
      rfl
    have hy1 : (fun a => (e (Fin.insertNth l hh c)) a.rev) = Fin.insertNth l hh c := by
      funext a
      change (Fin.insertNth (α := fun _ : Fin (n + 1) => G) l hh c) a.rev.rev
          = (Fin.insertNth (α := fun _ : Fin (n + 1) => G) l hh c) a
      rw [Fin.rev_rev]
    have hz : (fun i => (Fin.insertNth (α := fun _ : Fin (n + 1) => G) l hh c) (l.succAbove i))
        = c := by
      funext i; rw [Fin.insertNth_apply_succAbove]
    change φ.hom ((x : (Fin (n + 1) → G) → A) (e (Fin.insertNth l hh c)) ⊗ₜ[k]
        y (fun j => Fin.append (fun a => (e (Fin.insertNth l hh c)) a.rev) g'
          ((Fin.castAdd (q + 2) l).succAbove j)))
      = φ.hom ((x : (Fin (n + 1) → G) → A) (Fin.insertNth l.rev hh (fun i => c i.rev))
          ⊗ₜ[k] y (fun j => Fin.append c g'
            (Fin.cast (by omega : (n + 1) + (q + 1) = n + (q + 2)) j)))
    rw [hy1, hx1, CFT.Cup.append_succAbove_castAdd (Fin.insertNth l hh c) g' l, hz]
  refine (Finset.sum_congr rfl (fun hh _ => hins hh)).trans ?_
  rw [← map_sum, ← TensorProduct.sum_tmul]

/-- Sign of a reversed index: `(-1)^{l.rev} = (-1)^n (-1)^l` for `l : Fin (n + 1)`. -/
private theorem neg_one_pow_val_rev (n : ℕ) (l : Fin (n + 1)) :
    (-1 : k) ^ ((l.rev : Fin (n + 1)) : ℕ) = (-1 : k) ^ n * (-1 : k) ^ (l : ℕ) := by
  have hlt := l.isLt
  have hval : ((l.rev : Fin (n + 1)) : ℕ) + (l : ℕ) = n := by
    simp only [Fin.val_rev]; omega
  have h1 : (-1 : k) ^ n = (-1 : k) ^ ((l.rev : Fin (n + 1)) : ℕ) * (-1 : k) ^ (l : ℕ) := by
    rw [← pow_add, hval]
  rw [h1, mul_assoc,
    show (-1 : k) ^ (l : ℕ) * (-1 : k) ^ (l : ℕ) = 1 by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow],
    mul_one]

/-- The complete-resolution cocycle identity `IsCompleteResolutionCocycle.insertNth_sum`
read with the insertion index reversed (`l ↦ l.rev`, sign `(-1)^{l.rev} = (-1)^n (-1)^l`).
(Final step of `tateNegCup_xBlock_vanish`.) -/
private theorem insertNth_rev_alt_sum_eq_zero (A : Rep k G) [DecidableEq G] (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x) (c : Fin n → G) :
    ∑ l : Fin (n + 1), (-1 : k) ^ (l : ℕ) • ∑ hh : G,
      (x : (Fin (n + 1) → G) → A) (Fin.insertNth l.rev hh c) = 0 := by
  -- reindex `l ↦ p` by reversal, then apply the complete-resolution cocycle identity.
  rw [← Equiv.sum_comp Fin.revPerm (fun l : Fin (n + 1) => (-1 : k) ^ (l : ℕ) • ∑ hh : G,
    (x : (Fin (n + 1) → G) → A) (Fin.insertNth l.rev hh c))]
  have key := CFT.Foundations.IsCompleteResolutionCocycle.insertNth_sum A n x hx
    c
  rw [show (0 : A) = (-1 : k) ^ n • (∑ p : Fin (n + 1), ∑ hh : G,
      (-1 : k) ^ (p : ℕ) • (x : (Fin (n + 1) → G) → A)
        (Fin.insertNth p hh c)) from by rw [key, smul_zero]]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  -- sign bookkeeping: `(-1)^↑(p.rev) = (-1)^n * (-1)^↑p`.
  have hsign := neg_one_pow_val_rev (k := k) n p
  rw [Fin.revPerm_apply, Fin.rev_rev, hsign, ← Finset.smul_sum, smul_smul]

-- Long proof (42 lines), the three questions: (1) necessary? After extraction, yes: pull the
-- `l`-sum out (`step1`), reindex (`tateNegCup_xBlock_reindex`) and conclude with the reversed
-- cocycle identity (`insertNth_rev_alt_sum_eq_zero`); 123 → 42 lines in this pass. (2) lemma to
-- extract? Done (the two lemmas above). (3) suboptimal or circular? No: `hx` enters only through
-- `insertNth_rev_alt_sum_eq_zero`.
/-- **`x`-block vanishing for the homogeneous cocycle identity of the negative
Tate cup** (blueprint `cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`).

After the homogeneous cocycle relation `hy` on `y` has been consumed (via
`CFT.Cup.homogD_appendGBlock_eq_neg`), the residual `homogD C q`-cocycle
obligation of `tateNegCupCochain_isCocycle` reduces to the vanishing of the pure
`x`-block: the alternating sum over the *left-block* coface drops of
`Fin.append τ.rev g'`, paired against `x` through `φ`.  This vanishes by the
complete-resolution cocycle condition on `x`
(`CFT.Foundations.IsCompleteResolutionCocycle.insertNth_sum`): reindexing the
`τ`-sum by the reversal bijection and separating the inserted coordinate
(`CFT.Cup.sum_eq_sum_insertNth`, `Fin.insertNth_comp_rev`) turns each fixed base
`c` into the alternating `insertNth` sum of `x`, which is `0`.  Neither `hy` nor
any differential appears here — this is the `x`-side of the cup cocycle identity. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): x-block vanishing
theorem tateNegCup_xBlock_vanish (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x)
    (q : ℕ) (y : (Fin ((n + 1) + (q + 1)) → G) → B) (g' : Fin (q + 2) → G) :
    (∑ τ : Fin (n + 1) → G, φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k]
        ∑ l : Fin (n + 1), (-1 : k) ^ (l : ℕ) •
          y (fun j => Fin.append (fun a => τ a.rev) g'
            ((Fin.castAdd (q + 2) l).succAbove j)))) = 0 := by
  classical
  -- (Step 1) pull the inner `l`-sum through the tensor and `φ`.
  have step1 : ∀ τ : Fin (n + 1) → G,
      φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k]
          ∑ l : Fin (n + 1), (-1 : k) ^ (l : ℕ) •
            y (fun j => Fin.append (fun a => τ a.rev) g'
              ((Fin.castAdd (q + 2) l).succAbove j)))
        = ∑ l : Fin (n + 1), (-1 : k) ^ (l : ℕ) •
            φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k]
              y (fun j => Fin.append (fun a => τ a.rev) g'
                ((Fin.castAdd (q + 2) l).succAbove j))) := by
    intro τ
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [TensorProduct.tmul_smul, map_smul]
  -- (Step 2) for each `l`, reindex the `τ`-sum and separate the inserted coordinate.
  have hl := fun l : Fin (n + 1) => tateNegCup_xBlock_reindex A B C φ n x q y g' l
  -- (Step 3) assemble.
  refine (Finset.sum_congr rfl (fun τ _ => step1 τ)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun l _ => (Finset.smul_sum).symm)).trans ?_
  refine (Finset.sum_congr rfl (fun (l : Fin (n + 1)) _ =>
    congrArg (fun z => (-1 : k) ^ (l : ℕ) • z) (hl l))).trans ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  -- for fixed `c`: pull `φ` and the tensor out of the `l`-sum, reduce to the
  -- alternating `insertNth`-sum of `x`, which vanishes by `hx`.
  have hpull : ∀ l : Fin (n + 1),
      (-1 : k) ^ (l : ℕ) • φ.hom ((∑ hh : G,
          (x : (Fin (n + 1) → G) → A) (Fin.insertNth l.rev hh (fun i => c i.rev)))
        ⊗ₜ[k] y (fun j => Fin.append c g'
          (Fin.cast (by omega : (n + 1) + (q + 1) = n + (q + 2)) j)))
        = φ.hom (((-1 : k) ^ (l : ℕ) • ∑ hh : G,
            (x : (Fin (n + 1) → G) → A) (Fin.insertNth l.rev hh (fun i => c i.rev)))
          ⊗ₜ[k] y (fun j => Fin.append c g'
            (Fin.cast (by omega : (n + 1) + (q + 1) = n + (q + 2)) j))) := by
    intro l; rw [← map_smul, TensorProduct.smul_tmul']
  refine (Finset.sum_congr rfl (fun l _ => hpull l)).trans ?_
  rw [← map_sum, ← TensorProduct.sum_tmul]
  rw [insertNth_rev_alt_sum_eq_zero A n x hx (fun i => c i.rev), TensorProduct.zero_tmul,
    map_zero]

-- Long proof (71 lines), the three questions: (1) necessary? Yes: two conjuncts. Homogeneity:
-- reindex the `τ`-sum by left translation and use equivariance of `x`, homogeneity of `y` and `φ`.
-- Cocycle: expand `homogD C q`, consume `hy` through `homogD_appendGBlock_eq_neg`, and conclude
-- with `tateNegCup_xBlock_vanish`. (2) lemma to extract? The substantive steps are already lemmas;
-- the left-translation reindexing is specific to this `τ`-summed cochain. (3) suboptimal or
-- circular? No.
/-- **Deliverable (ii), `p ≤ -2` branch: the explicit negative-degree cup cochain
is a cocycle.**

The `i ≤ -2` analogue of `tateNegOneCupCochain_isCocycle`.  For a pairing
`φ : A ⊗ B ⟶ C`, a complete-resolution cocycle `x` (`hx`,
`CFT.Foundations.IsCompleteResolutionCocycle A n x`, representing `x̄ ∈ Ĥⁱ` for
`i = Int.negSucc n = -(n+1)`) and an inhomogeneous `((n+1)+(q+1))`-cocycle
`y ∈ Z^{(n+1)+(q+1)}(G, B)` (`hy`), the explicit `(q+1)`-cochain
`tateNegCupCochain A B C φ (n+1) q x y` is an inhomogeneous `(q+1)`-cocycle:
`d C (q+1) (x ∪ y) = 0`.

This is exactly the inner `hcocycle` obligation of `tateCup_explicit_pNeg`; it is
factored out so that the class equality (the substantive first-slot
dimension-shift transport) and the cochain-level cocycle computation are
independent obligations.  The proof is the degree-`(q+1)`, `j = n+1`
generalisation of `tateNegOneCupCochain_isCocycle`: the faces of `d C (q+1)`
reduce, via `φ`-equivariance and the inhomogeneous `((n+1)+(q+1))`-cocycle
relation `hy` reindexed on `Fin.append (fun i => τ i.rev) ·` tuples, to two
cancelling sums, the residual term being killed by the complete-resolution
cocycle condition `hx` on `x` (the general-`j` replacement for the single
norm-kernel identity `∑ τ·x = 0` used at `j = 1`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): hcocycle
theorem tateNegCupCochain_isCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x)
    (q : ℕ) (y : (Fin ((n + 1) + (q + 1)) → G) → B)
    (hyh : CFT.Cup.IsHomogeneous B y)
    (hy : CFT.Cup.homogD B ((n + 1) + q) y = 0) :
    CFT.Cup.IsHomogeneous C
        (tateNegCupCochain A B C φ (n + 1) q (x : (Fin (n + 1) → G) → A) y)
      ∧ CFT.Cup.homogD C q
        (tateNegCupCochain A B C φ (n + 1) q (x : (Fin (n + 1) → G) → A) y) = 0 := by
  refine ⟨?_, ?_⟩
  · -- **Homogeneity conjunct.**  `x` is equivariant (`x.2`), `y` is homogeneous
    -- (`hyh`) and `φ` intertwines, so the τ-summed cup cochain is homogeneous.
    -- Reindex the sum by the left-translation bijection `τ ↦ (fun i => t * τ i)`.
    intro t σ
    simp only [tateNegCupCochain_apply]
    -- The left-translation bijection on basis tuples.
    let e : (Fin (n + 1) → G) ≃ (Fin (n + 1) → G) :=
      { toFun := fun τ i => t * τ i
        invFun := fun τ i => t⁻¹ * τ i
        left_inv := fun τ => by funext i; simp
        right_inv := fun τ => by funext i; simp }
    rw [map_sum, ← Equiv.sum_comp e
      (fun τ => φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k]
        y (Fin.append (fun i => τ i.rev) (fun i => t * σ i))))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    -- `x (e τ) = A.ρ t (x τ)`.
    have hx2 : (x : (Fin (n + 1) → G) → A) (e τ) = A.ρ t ((x : (Fin (n + 1) → G) → A) τ) :=
      x.2 t τ
    -- `Fin.append` of a common left-translation is the left-translation of the append.
    set w : Fin (n + 1 + (q + 1)) → G := Fin.append (fun i => τ i.rev) σ with hw
    have happ : (Fin.append (fun i => (e τ) i.rev) (fun i => t * σ i) :
          Fin (n + 1 + (q + 1)) → G)
        = fun i => t * w i := by
      funext i
      rw [hw]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]; rfl
      · simp only [Fin.append_right]
    have hyw : y (fun i => t * w i) = B.ρ t (y w) := hyh t w
    change φ.hom ((x : (Fin (n + 1) → G) → A) (e τ) ⊗ₜ[k]
          y (Fin.append (fun i => (e τ) i.rev) (fun i => t * σ i)))
        = C.ρ t (φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k] y w))
    have htp : (A.ρ t ((x : (Fin (n + 1) → G) → A) τ)) ⊗ₜ[k] (B.ρ t (y w))
        = (A ⊗ B).ρ t ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k] y w) := by
      rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
    rw [hx2, happ, hyw, htp, Rep.hom_comm_apply]
  · -- **Homogeneous-cocycle conjunct.**  Expand `homogD C q`, reindex the second
    -- factor's coface drop through `Fin.append` (`append_succAbove_natAdd`),
    -- consume `hy` via `homogD_appendGBlock_eq_neg`, and reduce to the `x`-block
    -- vanishing `tateNegCup_xBlock_vanish`.
    funext g'
    simp only [CFT.Cup.homogD, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      tateNegCupCochain_apply, CFT.Cup.append_succAbove_natAdd]
    -- goal: ∑ i, (-1)^i • ∑ τ, φ (x τ ⊗ y(fun j => append τ.rev g' ((natAdd i).succAbove j))) = 0
    -- move the τ-sum outermost and collect the i-sum inside the tensor
    have perτ : ∀ τ : Fin (n + 1) → G,
        (∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) •
            φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k]
              y (fun j => Fin.append (fun a => τ a.rev) g'
                ((Fin.natAdd (n + 1) i).succAbove j))))
          = φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k]
              ∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) •
                y (fun j => Fin.append (fun a => τ a.rev) g'
                  ((Fin.natAdd (n + 1) i).succAbove j))) := by
      intro τ
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [TensorProduct.tmul_smul, map_smul]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    -- per-τ: collect the i-sum inside the tensor (`perτ`) then consume `hy`
    -- (`homogD_appendGBlock_eq_neg`, `W` explicit to avoid higher-order matching)
    refine (Finset.sum_congr rfl (fun τ (_ : τ ∈ Finset.univ) => (perτ τ).trans
      (congrArg (fun z => φ.hom ((x : (Fin (n + 1) → G) → A) τ ⊗ₜ[k] z))
        (CFT.Cup.homogD_appendGBlock_eq_neg B n q y hy
          (Fin.append (fun a => τ a.rev) g'))))).trans ?_
    -- push the neg / scalar out through the tensor and `φ`, reduce to the x-block
    simp only [TensorProduct.tmul_neg, TensorProduct.tmul_smul, map_neg, map_smul]
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum,
      tateNegCup_xBlock_vanish A B C φ n x hx q y g', smul_zero, neg_zero]

-- The explicit Tate cup formula `p ≤ -2` branch (`tateCup_explicit_pNeg`,
-- blueprint `cup:tate-explicit`, Prop. 2.14) has been RELOCATED to the end of
-- this file: its proof (induction on `n` via the `shiftDown` transport
-- ingredients `tateCup_shiftDown_delta_left_negSucc`,
-- `tateδ_shiftDown_tateNegClass`, `tateNegCupCochain_tateδ_target`) can only
-- reference those lemmas, which are declared far below this point.  See
-- `tateCup_explicit_pNeg` near `end CFT.Cup`.

/-! ## Left-cupping with an invariant as a `Rep` morphism (`cup:tate-explicit`, p = 0)

The load-bearing algebraic observation for the `p = 0` second-slot dimension-shift
step: for a pairing `P : A ⊗ M ⟶ N` and an **invariant** `x ∈ Aᴳ`, the map
`m ↦ P(x ⊗ m)` is a genuine `G`-equivariant morphism `M ⟶ N` (equivariance uses
`A.ρ g x = x`).  Cupping with the constant `0`-cochain `fun _ => x` in the first
slot and post-composing with the pairing is then *degreewise application of this
fixed morphism* — which is exactly the shape that commutes with the snake-lemma
connecting map (naturality of `groupCohomology.δ`).  This turns the cochain-level
cup/dimension-shift compatibility into functoriality of the connecting map along
the morphism of short exact sequences induced by the shifted pairings. -/

/-- **Left-cup with an invariant, as a `Rep` morphism.** For a pairing
`P : A ⊗ M ⟶ N` and an invariant `x ∈ Aᴳ`, the `k`-linear map `m ↦ P(x ⊗ m)` is
`G`-equivariant, hence a morphism `M ⟶ N`.  Equivariance:
`P(x ⊗ ρ_M g m) = P((A ⊗ M).ρ g (x ⊗ m)) = ρ_N g (P(x ⊗ m))` using invariance of
`x` (`A.ρ g x = x`) and the intertwining property of `P`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = 0): left-cup by invariant
noncomputable def leftCupHom {A M N : Rep k G} (P : A ⊗ M ⟶ N)
    (x : A.ρ.invariants) : M ⟶ N :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap (ρ := M.ρ) (σ := N.ρ)
    (f := (P.hom.toLinearMap).comp (TensorProduct.mk k A M (x : A)))
    (fun g b => by
      change P.hom ((x : A) ⊗ₜ[k] M.ρ g b) = N.ρ g (P.hom ((x : A) ⊗ₜ[k] b))
      rw [← Rep.hom_comm_apply P g ((x : A) ⊗ₜ[k] b)]
      congr 1
      rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul, x.2 g])

omit [Finite G] in
@[simp]
theorem leftCupHom_hom_apply {A M N : Rep k G} (P : A ⊗ M ⟶ N)
    (x : A.ρ.invariants) (m : M) :
    (leftCupHom P x).hom m = P.hom ((x : A) ⊗ₜ[k] m) := rfl

omit [Finite G] in
/-- **Cupping with an invariant in the first slot = degreewise `leftCupHom`.**
For a pairing `P : A ⊗ M ⟶ N`, an invariant `x ∈ Aᴳ` and a `q`-cochain
`m : Gᵍ → M`, the `p = 0` cup cochain `cupCochain A M 0 q (fun _ => x) m`
post-composed with `P` is, entrywise, `leftCupHom P x` applied to `m` (with the
`Fin (0 + q)` vs `Fin q` reindexing `fun j => g (Fin.natAdd 0 j)`).  The
twisting prefix `σ₁⋯σ_p` is trivial (`cupPrefix 0 q g = 1`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = 0): cup(0,q) through a pairing
theorem pairing_cupCochain_zero {A M N : Rep k G} (P : A ⊗ M ⟶ N)
    (x : A.ρ.invariants) (q : ℕ) (m : (Fin q → G) → M) (g : Fin (0 + q) → G) :
    P.hom (cupCochain A M 0 q (fun _ => (x : A)) m g)
      = (leftCupHom P x).hom (m (fun j => g (Fin.natAdd 0 j))) := by
  rw [cupCochain_apply, leftCupHom_hom_apply]
  have hp : cupPrefix 0 q g = 1 := by simp [cupPrefix]
  rw [hp, map_one, Module.End.one_apply]

/-! ## Ladder squares of the shifted pairings, on elements

The two element-level compatibility squares of the second-slot dimension-shift
pairings (blueprint `cup:tate (Prop. 2.13)(iv)`), extracted from the categorical
`shiftUp_ladder_right_f` / `shiftUp_ladder_right_g` for use in the pointwise
snake-descent computation below. -/

open CFT.Foundations CategoryTheory.Limits in
/-- **Projection (`g`) ladder square, on elements**:
`π_C (P₂(a ⊗ v)) = P₃(a ⊗ π_B v)`, where `P₂ = indPairingRight`,
`P₃ = shiftUpPairingRight` and `π = (shiftUpShortComplex _).g = cokernel.π`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv)
theorem shiftUpShortComplex_g_indPairingRight_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (a : A) (v : CFT.Foundations.ind B) :
    (cokernel.π (shiftUpHom C)).hom ((indPairingRight A B C φ).hom (a ⊗ₜ[k] v))
      = (shiftUpPairingRight A B C φ).hom
          (a ⊗ₜ[k] (cokernel.π (shiftUpHom B)).hom v) := by
  have h := congrArg (fun m : (A ⊗ CFT.Foundations.ind B) ⟶ CFT.Foundations.shiftUp C =>
    m.hom (a ⊗ₜ[k] v)) (shiftUp_ladder_right_g A B C φ)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
  have hw : (A ◁ cokernel.π (shiftUpHom B)).hom (a ⊗ₜ[k] v)
      = a ⊗ₜ[k] (cokernel.π (shiftUpHom B)).hom v := by
    rfl
  rw [hw] at h
  exact h.symm

open CFT.Foundations CategoryTheory.Limits in
/-- **Injection (`f`) ladder square, on elements**:
`f_C (φ(a ⊗ v)) = P₂(a ⊗ f_B v)`, where `P₂ = indPairingRight` and
`f = (shiftUpShortComplex _).f = shiftUpHom` (constant inclusion). -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv)
theorem shiftUpShortComplex_f_pairing_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (a : A) (v : B) :
    (shiftUpHom C).hom (φ.hom (a ⊗ₜ[k] v))
      = (indPairingRight A B C φ).hom (a ⊗ₜ[k] (shiftUpHom B).hom v) := by
  have h := congrArg (fun m : (A ⊗ B) ⟶ CFT.Foundations.ind C =>
    m.hom (a ⊗ₜ[k] v)) (shiftUp_ladder_right_f A B C φ)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
  have hw : (A ◁ shiftUpHom B).hom (a ⊗ₜ[k] v) = a ⊗ₜ[k] (shiftUpHom B).hom v := by
    rfl
  rw [hw] at h
  exact h.symm

/-! ## Cochain-level snake-descent compatibility of `cupCochain(0,q)` (`cup-13-2-2-1`)

The load-bearing computation for the `p = 0` second-slot dimension-shift step of
blueprint `cup:tate-explicit` (Prop. 2.14).  It says: cupping in the first slot
with an invariant `x` commutes with the second-slot dimension-shift connecting
map, at the level of the explicit inhomogeneous cochain representatives. -/

omit [Finite G] in
/-- The constant `0`-cochain attached to an invariant `x ∈ Aᴳ` is a `0`-cocycle (`d₀` vanishes
because `A.ρ (g 0) x = x`). -/
private theorem d_const_invariant_eq_zero (A : Rep k G) (x : A.ρ.invariants) :
    (inhomogeneousCochains.d A 0).hom (fun _ => (x : A)) = 0 := by
  ext g
  simp [inhomogeneousCochains.d, x.2 (g 0), Pi.zero_apply (M := fun _ => A)]

-- Long proof (101 lines), the three questions: (1) necessary? Yes: the snake computation of
-- `groupCohomology.δ_apply` needs a lift `u_C` (`hlift`), the coboundary condition `hcomp` (Leibniz
-- `cupCochain_leibniz` with the vanishing first term, `d_comp_cochain`, the shift-up ladder) and
-- the descent. (2) lemma to extract? Attempted: `hcomp` (45 lines) is the only closed block, but
-- its statement mentions the local lift and reindexing of this proof, so a lemma would restate the
-- whole snake datum; the constant `0`-cocycle step is now `d_const_invariant_eq_zero`. Intrinsic
-- length, justified here. (3) suboptimal or circular? No: one application of `δ_apply`.
open CFT.Foundations CategoryTheory.Limits in
/-- **Cochain-level snake-descent compatibility of `cupCochain(0,q)`**
(blueprint `cup:tate-explicit`, Prop. 2.14, the `p = 0` second-slot dimension
shift).

Fix a finite group `G`, a pairing `φ : A ⊗ B ⟶ C`, an invariant `x ∈ Aᴳ` and
`q ≥ 1`.  Use the second-slot dimension-shift short exact sequence
`SB := shiftUpShortComplex B` (`0 → B → ind B → shiftUp B → 0`) and its target
`SC := shiftUpShortComplex C`, with the `φ`-compatible shifted pairings
`indPairingRight` (`A ⊗ ind B ⟶ ind C`) and `shiftUpPairingRight`
(`A ⊗ shiftUp B ⟶ shiftUp C`).

Let `y ∈ Zᵍ(G, shiftUp B)` be a `q`-cocycle, `u : Gᵍ → ind B` a cochain lift of
`y` along `(CFT.Foundations.shiftUpShortComplex B).g`, and `x'` its snake-descent `(q+1)`-cocycle
along `(CFT.Foundations.shiftUpShortComplex B).f`
(`(CFT.Foundations.shiftUpShortComplex B).f ∘ x' = ∂u`).  Then the Tate/ordinary connecting map `δ`
of `SC` sends the
class of the cup cochain `shiftUpPairingRight ∘ cupCochain(0,q)(x, y)` to the
class of `φ ∘ cupCochain(0,q+1)(x, x')`: cupping with `x` intertwines the
second-slot connecting maps on explicit cochain representatives.

The proof unfolds `cupCochain` at `p = 0` (`pairing_cupCochain_zero`,
recognising cupping-with-an-invariant as the fixed `Rep` morphism `leftCupHom`),
the snake computation (`groupCohomology.δ_apply`), the chain-map property of the
pairings (`d_comp_cochain`), the `p = 0` Leibniz rule (`cupCochain_leibniz`,
`∂(fun _ => x) = 0`), and the element ladder squares above.  No added hypotheses
beyond the SES; keep `q ≥ 1` (`NeZero q`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = 0 second-slot dimension-shift, cochain level
theorem cupCochain_snake_descent_right (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A.ρ.invariants) (q : ℕ) [NeZero q]
    (y : (Fin q → G) → CFT.Foundations.shiftUp B)
    (hy : inhomogeneousCochains.d (CFT.Foundations.shiftUp B) q y = 0)
    (u : (Fin q → G) → CFT.Foundations.ind B)
    (hu : (groupCohomology.cochainsMap (MonoidHom.id G)
            (CFT.Foundations.shiftUpShortComplex B).g).f q u = y)
    (x' : (Fin (q + 1) → G) → B)
    (hx' : (CFT.Foundations.shiftUpShortComplex B).f.hom ∘ x'
            = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind B)).d q (q + 1) u)
    (hx'c : inhomogeneousCochains.d B (q + 1) x' = 0) :
    haveI : NeZero (0 + q) := by rw [Nat.zero_add]; infer_instance
    -- the `q`-cocycle `shiftUpPairingRight ∘ cupCochain(0,q)(x, y)` on `shiftUp C`
    have hx0 : (inhomogeneousCochains.d A 0).hom (fun _ => (x : A)) = 0 := by
      ext g
      simp [inhomogeneousCochains.d, x.2 (g 0), Pi.zero_apply (M := fun _ => A)]
    have hz : inhomogeneousCochains.d (CFT.Foundations.shiftUp C) (0 + q)
        (fun g => (shiftUpPairingRight A B C φ).hom
          (cupCochain A (CFT.Foundations.shiftUp B) 0 q (fun _ => (x : A)) y g)) = 0 :=
      d_cochain_comp_eq_zero (shiftUpPairingRight A B C φ) _
        (cupCochain_cocycle A (CFT.Foundations.shiftUp B) 0 q (fun _ => (x : A)) y hx0 hy)
    have hxc : inhomogeneousCochains.d C (0 + (q + 1))
        (fun g => φ.hom (cupCochain A B 0 (q + 1) (fun _ => (x : A)) x' g)) = 0 :=
      d_cochain_comp_eq_zero φ _
        (cupCochain_cocycle A B 0 (q + 1) (fun _ => (x : A)) x' hx0 hx'c)
    groupCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact C) (0 + q) (0 + q + 1) rfl
        ((groupCohomology.π (CFT.Foundations.shiftUp C) (0 + q))
          (groupCohomology.cocyclesMk
            (fun g => (shiftUpPairingRight A B C φ).hom
              (cupCochain A (CFT.Foundations.shiftUp B) 0 q (fun _ => (x : A)) y g)) hz))
      = (groupCohomology.π C (0 + (q + 1)))
          (groupCohomology.cocyclesMk
            (fun g => φ.hom (cupCochain A B 0 (q + 1) (fun _ => (x : A)) x' g)) hxc) := by
  have hx0 := d_const_invariant_eq_zero A x
  -- The mid-cochain lift `u_C = indPairingRight ∘ cupCochain(0,q)(x, u)`.
  -- Lift condition `(CFT.Foundations.shiftUpShortComplex C).g ∘ u_C = z`.
  have hu' : (CFT.Foundations.shiftUpShortComplex B).g.hom ∘ u = y := by
    rw [← groupCohomology.cochainsMap_id_f_apply]; exact hu
  have hlift : (groupCohomology.cochainsMap (MonoidHom.id G)
        (CFT.Foundations.shiftUpShortComplex C).g).f (0 + q)
        (fun g => (indPairingRight A B C φ).hom
          (cupCochain A (CFT.Foundations.ind B) 0 q (fun _ => (x : A)) u g))
      = (fun g => (shiftUpPairingRight A B C φ).hom
          (cupCochain A (CFT.Foundations.shiftUp B) 0 q (fun _ => (x : A)) y g)) := by
    rw [groupCohomology.cochainsMap_id_f_apply]
    funext gg
    simp only [Function.comp_apply]
    rw [pairing_cupCochain_zero, pairing_cupCochain_zero, leftCupHom_hom_apply,
      leftCupHom_hom_apply,
      ← congrFun hu' (fun j => gg (Fin.natAdd 0 j))]
    exact shiftUpShortComplex_g_indPairingRight_apply A B C φ (↑x)
      (u (fun j => gg (Fin.natAdd 0 j)))
  -- Coboundary condition `(CFT.Foundations.shiftUpShortComplex C).f ∘ x_C = ∂ u_C`.
  have hcomp : (CFT.Foundations.shiftUpShortComplex C).f.hom ∘ (fun g => φ.hom
        (cupCochain A B 0 (q + 1) (fun _ => (x : A)) x' g))
      = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d (0 + q) (0 + q + 1)
          (fun g => (indPairingRight A B C φ).hom
            (cupCochain A (CFT.Foundations.ind B) 0 q (fun _ => (x : A)) u g)) := by
    -- Right-hand side: `∂(P₂ ∘ cup) = P₂ ∘ ∂cup = P₂ ∘ cup(0,q+1)(x, ∂u)`.
    have hd := d_comp_cochain (indPairingRight A B C φ)
      (n := 0 + q) (cupCochain A (CFT.Foundations.ind B) 0 q (fun _ => (x : A)) u)
    -- Leibniz for `∂cup(0,q)(x,u)` (first term dies since `∂(fun _ => x) = 0`).
    have hleib := cupCochain_leibniz A (CFT.Foundations.ind B) 0 q
      (fun _ => (x : A)) u
    rw [hx0] at hleib
    simp only [map_zero, pow_zero, one_smul] at hleib
    -- Assemble.
    funext gg'
    have hL : (CFT.Foundations.shiftUpShortComplex C).f.hom
          (φ.hom ((↑x : A) ⊗ₜ[k] x' (fun j => gg' (Fin.natAdd 0 j))))
        = (indPairingRight A B C φ).hom
            ((↑x : A) ⊗ₜ[k] (shiftUpHom B).hom (x' (fun j => gg' (Fin.natAdd 0 j)))) :=
      shiftUpShortComplex_f_pairing_apply A B C φ (↑x) (x' (fun j => gg' (Fin.natAdd 0 j)))
    rw [Function.comp_apply, pairing_cupCochain_zero, leftCupHom_hom_apply, hL]
    -- LHS = P₂(x ⊗ f_B x'(reidx)); relate f_B x' to ∂u via hx'.
    have hxfd : (shiftUpHom B).hom (x' (fun j => gg' (Fin.natAdd 0 j)))
        = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind B)).d q (q + 1) u
            (fun j => gg' (Fin.natAdd 0 j)) := congrFun hx' _
    rw [hxfd]
    -- RHS via `hd` and `hleib`.
    have hdgg : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d (0 + q)
          (0 + q + 1)
          (fun g => (indPairingRight A B C φ).hom
            (cupCochain A (CFT.Foundations.ind B) 0 q (fun _ => (x : A)) u g)) gg'
        = (indPairingRight A B C φ).hom
            (cupCochain A (CFT.Foundations.ind B) 0 (q + 1) (fun _ => (x : A))
              ((inhomogeneousCochains.d (CFT.Foundations.ind B) q).hom u) gg') := by
      rw [show (fun g => (indPairingRight A B C φ).hom
            (cupCochain A (CFT.Foundations.ind B) 0 q (fun _ => (x : A)) u g))
          = ⇑(indPairingRight A B C φ).hom ∘
              cupCochain A (CFT.Foundations.ind B) 0 q (fun _ => (x : A)) u from rfl, hd,
        Function.comp_apply]
      congr 1
      exact congrFun (by
        rw [groupCohomology.inhomogeneousCochains.d_def]; exact hleib) gg'
    rw [hdgg, pairing_cupCochain_zero, leftCupHom_hom_apply]
    -- Both sides `P₂(x ⊗ (∂u)(reidx))`; match the two forms of `∂u`.
    congr 2
    rw [← groupCohomology.inhomogeneousCochains.d_def]
  -- Apply the snake computation.
  have hz_d : (groupCohomology.inhomogeneousCochains
        (CFT.Foundations.shiftUpShortComplex C).X₃).d (0 + q) (0 + q + 1)
      (fun g => (shiftUpPairingRight A B C φ).hom
        (cupCochain A (CFT.Foundations.shiftUp B) 0 q (fun _ => (x : A)) y g)) = 0 := by
    rw [groupCohomology.inhomogeneousCochains.d_def]
    exact d_cochain_comp_eq_zero (shiftUpPairingRight A B C φ) _
      (cupCochain_cocycle A (CFT.Foundations.shiftUp B) 0 q (fun _ => (x : A)) y hx0 hy)
  have := groupCohomology.δ_apply (CFT.Foundations.shiftUpShortComplex_shortExact C)
    (i := 0 + q) (j := 0 + q + 1) rfl
    (fun g => (shiftUpPairingRight A B C φ).hom
      (cupCochain A (CFT.Foundations.shiftUp B) 0 q (fun _ => (x : A)) y g)) hz_d
    (fun g => (indPairingRight A B C φ).hom
      (cupCochain A (CFT.Foundations.ind B) 0 q (fun _ => (x : A)) u g)) hlift
    (fun g => φ.hom (cupCochain A B 0 (q + 1) (fun _ => (x : A)) x' g)) hcomp
  exact this

/-! ## The explicit `p > 0` formula, via the ordinary cohomology-level cup -/


omit [Finite G] in
/-- **`(0, 0)` bridge lemma.** The paired ordinary cup product `cupHPairing`
in bidegree `(0, 0)` agrees with the degree-`0` invariants cup `invariantsCup`
(both are the pairing `φ` on invariants read through `H0Iso`).  This reconciles
the two degree-zero pairings that appear on the ordinary side of the mixed-degree
Tate cup identity. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii): (0,0) paired cup = invariants pairing
theorem cupHPairing_zero_zero_eq_invariantsCup (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : groupCohomology A 0) (y : groupCohomology B 0) :
    cupHPairing A B C φ 0 0 x y = invariantsCup A B C φ (x ⊗ₜ[k] y) := by
  obtain ⟨a, rfl⟩ : ∃ a, (groupCohomology.H0Iso A).inv.hom a = x :=
    ⟨(groupCohomology.H0Iso A).hom.hom x,
      congr($((groupCohomology.H0Iso A).hom_inv_id).hom x)⟩
  obtain ⟨b, rfl⟩ : ∃ b, (groupCohomology.H0Iso B).inv.hom b = y :=
    ⟨(groupCohomology.H0Iso B).hom.hom y,
      congr($((groupCohomology.H0Iso B).hom_inv_id).hom y)⟩
  rw [cupHPairing_apply, cupH_zero_zero, invariantsCup_apply]
  -- Compare through the injective `(H0Iso C).hom`.
  apply (ModuleCat.mono_iff_injective (groupCohomology.H0Iso C).hom).1 inferInstance
  simp only [Nat.add_zero]
  -- Naturality of `H0Iso` along `map (id) φ 0` (Mathlib `map_id_comp_H0Iso_hom`).
  rw [← ModuleCat.comp_apply, groupCohomology.map_id_comp_H0Iso_hom]
  rw [ModuleCat.comp_apply]
  simp only [Iso.inv_hom_id_apply]
  -- Remaining: `invariantsFunctor.map φ (cup00 a b) = invariantsBilin φ a b`.
  apply Subtype.ext
  simp only [invariantsBilin_coe]
  rfl

-- Long proof (87 lines), the three questions: (1) necessary? Yes: one second-slot dimension shift
-- (`δ`-preimage `β''`, `tateH0ToTateZero` preimage `b''`), `delta_right` of `tateCup` against
-- `degree_zero`, and the `0 → 1` comparison of the Tate and ordinary connecting maps. (2) lemma to
-- extract? The shared shift-up lemmas (`exists_tateδ_shiftUp_preimage`,
-- `groupCohomology_δ_hom_eq_tateδ`) sit after this declaration because they serve the `p > 0`
-- steps; the degree-zero half (`tateH0ToTateZero`) is specific to this rung. (3) suboptimal or
-- circular? No.
/-- **Mixed-degree `(0, 1)` rung of the `p > 0` explicit Tate cup formula**
(blueprint `cup:tate-explicit`, Prop. 2.14, `p > 0` branch, first rung of the
double dimension-shift proof of the `(1, 1)` base case).

For the first slot in degree `0` (norm-quotient regime `Ĥ⁰`, via
`CFT.Foundations.tateH0ToTateZero`) and the second slot in degree `1`
(`Ĥ¹ ≅ H¹` via `CFT.Foundations.tateCohomologyIsoGroupCohomology`), the Tate cup
agrees with the ordinary cohomology-level cup `CFT.Cup.cupH` pushed through the
pairing `φ`:
```
tateCup A B C φ 0 1 (tateH0ToTateZero A a ⊗ β)
  = (Ĥ ≅ H)⁻¹ (φ_* (cupH A B 0 1 a ((Ĥ ≅ H) β)))
```
for `a ∈ H⁰(G, A)` and `β ∈ Ĥ¹(G, B)`, where `φ_* := (groupCohomology.functor
k G 1).map φ` and the degree bridge `((0 + 1 : ℕ) : ℤ) = 0 + 1` is absorbed by
`eqToHom`.

Proof route: a single second-slot dimension shift *down* from `(0, 1)` to the
`(0, 0)` degree-zero base of `CFT.Cup.tateCup_isTateCup`
(`IsTateCup.degree_zero`, matched against `CFT.Cup.cupH_zero_zero` /
`CFT.Cup.cup00`).  The second short exact sequence
`CFT.Foundations.shiftUpShortComplex B` has Tate-acyclic middle term `Ind_G B`,
so `CFT.Cup.isIso_tateδ_of_acyclic_middle` makes `TateCohomology.δ` an iso
`Ĥ⁰(shiftUp B) ≅ Ĥ¹(B)`; write `β = TateCohomology.δ β''`.  `IsTateCup.delta_right` (sign
`(-1)^0 = 1`) and `CFT.Cup.cupH_delta_right` move the connecting maps across the
cup, and the `0 → 1` seam is intertwined by
`CFT.Foundations.tateH0ToTateZero_comp_tateδ` (second slot) and
`CFT.Foundations.tateδ_comp_isoGroupCohomology` (target, positive degree).  This
is the shape consumed by `cup-13-1-2-2` (first-slot reduction of the `(1, 1)`
base case).  No added hypotheses. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p > 0 branch, (0,1) mixed rung
theorem tateCup_explicit_zero_one (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (a : groupCohomology.H0 A)
    (β : tateCohomology B ((1 : ℕ) : ℤ)) :
    (tateCup (k := k) (G := G) A B C φ ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ)).hom
        ((CFT.Foundations.tateH0ToTateZero A).hom a ⊗ₜ[k] β) =
      (eqToHom (congrArg (tateCohomology C)
          (by norm_num : ((0 + 1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)))).hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology C (0 + 1)).inv.hom
          (((groupCohomology.functor k G (0 + 1)).map φ).hom
            (cupH A B 0 1 a
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology B 1).hom.hom β)))) := by
  -- The second-slot shift-up SES `0 → B → Ind_G B → shiftUp B → 0` (middle Tate-acyclic).
  have hSB := CFT.Foundations.shiftUpShortComplex_shortExact B
  have hSC := CFT.Foundations.shiftUpShortComplex_shortExact C
  have hacB : ∀ n, CategoryTheory.Limits.IsZero
      (tateCohomology (CFT.Foundations.shiftUpShortComplex B).X₂ n) :=
    fun n => CFT.Foundations.isZero_tateCohomology_ind_full B n
  have hisoB : IsIso (TateCohomology.δ hSB (0 : ℤ)) :=
    isIso_tateδ_of_acyclic_middle hSB hacB (0 : ℤ)
  -- Write `β = TateCohomology.δ β''` (degree-0 class) and `β'' = tateH0ToTateZero b''`.
  obtain ⟨β'', hβ''⟩ :
      ∃ β'', (TateCohomology.δ hSB (0 : ℤ)).hom β'' = β :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance _
  obtain ⟨b'', hb''⟩ :
      ∃ b'', (CFT.Foundations.tateH0ToTateZero
        (CFT.Foundations.shiftUpShortComplex B).X₃).hom b'' = β'' :=
    (ModuleCat.epi_iff_surjective _).1
      (CFT.Foundations.tateTyingExactRight _).2 _
  -- `delta_right` of `tateCup` for this SES (at `p = q = 0`).
  have hDR := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
      (indPairingRight A B C φ) φ (shiftUpPairingRight A B C φ)
      (by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
          MonoidalCategory.id_tensorHom] using shiftUp_ladder_right_f A B C φ)
      (by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
          MonoidalCategory.id_tensorHom] using (shiftUp_ladder_right_g A B C φ).symm)
      (0 : ℤ) (0 : ℤ)
  have hDRe := congr($(hDR).hom ((CFT.Foundations.tateH0ToTateZero A).hom a ⊗ₜ[k]
      (CFT.Foundations.tateH0ToTateZero (CFT.Foundations.shiftUpShortComplex B).X₃).hom b''))
  simp only [ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply,
    Int.natAbs_zero, pow_zero, one_smul] at hDRe
  rw [hb'', hβ''] at hDRe
  -- Inner `(0,0)` Tate cup via `degree_zero`.
  have hdze := congr($((tateCup_isTateCup (k := k) (G := G)).degree_zero A
      (CFT.Foundations.shiftUpShortComplex B).X₃
      (CFT.Foundations.shiftUpShortComplex C).X₃ (shiftUpPairingRight A B C φ)).hom
      (a ⊗ₜ[k] b''))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at hdze
  -- Name the degree-0 invariants class `z`.
  set z : groupCohomology (CFT.Foundations.shiftUpShortComplex C).X₃ 0 :=
    invariantsCup A (CFT.Foundations.shiftUpShortComplex B).X₃
      (CFT.Foundations.shiftUpShortComplex C).X₃ (shiftUpPairingRight A B C φ) (a ⊗ₜ[k] b'')
    with hz
  -- Seam for `SC` (0→1): `TateCohomology.δ (tH0 z) = (Ψ_C 1).inv (grpδ z)`.
  have hSCseam := congr($(CFT.Foundations.tateH0ToTateZero_comp_tateδ hSC).hom z)
  simp only [ModuleCat.comp_apply] at hSCseam
  -- Seam for `SB` (0→1): `TateCohomology.δ (tH0 b'') = (Ψ_B 1).inv (grpδ b'')`.
  have hSBseam := congr($(CFT.Foundations.tateH0ToTateZero_comp_tateδ hSB).hom b'')
  simp only [ModuleCat.comp_apply] at hSBseam
  -- `grpδ hSB 0 1 b''` in terms of `(Ψ_B 1).hom β`.
  have hgrpB : (groupCohomology.δ hSB 0 1 rfl).hom b''
      = (CFT.Foundations.tateCohomologyIsoGroupCohomology B 1).hom.hom β := by
    have h1 : β = (CFT.Foundations.tateCohomologyIsoGroupCohomology B 1).inv.hom
        ((groupCohomology.δ hSB 0 1 rfl).hom b'') := by
      have h0 := hSBseam; rw [hb'', hβ''] at h0; exact h0
    rw [h1, Iso.inv_hom_id_apply]
  -- `cupH_delta_right` at `p=q=0` on representatives `a`, `b''`.
  have hcdr := cupH_delta_right hSB hSC A (indPairingRight A B C φ) φ
      (shiftUpPairingRight A B C φ)
      (by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
          MonoidalCategory.id_tensorHom] using shiftUp_ladder_right_f A B C φ)
      (by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
          MonoidalCategory.id_tensorHom] using (shiftUp_ladder_right_g A B C φ).symm)
      0 0 a b''
  simp only [pow_zero, one_smul] at hcdr
  -- `grpδ hSC 0 1 z` computed via bridge + `cupH_delta_right` + `hgrpB`.
  have hgrpC : (groupCohomology.δ hSC 0 1 rfl).hom z
      = (groupCohomology.map (MonoidHom.id G) φ (0 + 1)).hom
          (cupH A B 0 1 a
            ((CFT.Foundations.tateCohomologyIsoGroupCohomology B 1).hom.hom β)) := by
    have hb := hcdr
    rw [hgrpB] at hb
    rw [hz, ← cupHPairing_zero_zero_eq_invariantsCup]
    exact hb
  -- Assemble the LHS: `tateCup … = eqToHom ((Ψ_C 1).inv (grpδ z))`.
  rw [groupCohomology.functor_map]
  rw [show (tateCup (k := k) (G := G) A B C φ ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ)).hom
        ((CFT.Foundations.tateH0ToTateZero A).hom a ⊗ₜ[k] β)
      = (tateCup (k := k) (G := G) A (CFT.Foundations.shiftUpShortComplex B).X₁
          (CFT.Foundations.shiftUpShortComplex C).X₁ φ (0 : ℤ) ((0 : ℤ) + 1)).hom
          ((CFT.Foundations.tateH0ToTateZero A).hom a ⊗ₜ[k] β)
        from rfl]
  rw [← hDRe, ← hb'', hdze]
  erw [hSCseam]
  rw [hgrpC]
  -- Collapse the `eqToHom` degree casts.
  simp only [← ModuleCat.comp_apply]
  rfl

-- Long proof (59 lines), the three questions: (1) necessary? Yes: it identifies the `q = 1`
-- explicit class with the `(0, 1)` rung `tateCup_explicit_zero_one` through `H0Iso` and the
-- `π`/`cocyclesMk` presentation. (2) lemma to extract? The cocycle side is
-- `d_const_invariant_eq_zero` + `cupCochain_cocycle`; the rest is the comparison `hRHS`, specific
-- to `q = 1`. (3) suboptimal or circular? No.
/-- **`q = 1` base case of `tateCup_explicit_p0`** (blueprint `cup:tate-explicit`,
Prop. 2.14, `p = 0` branch).

This is exactly the `q := 1` specialization of `tateCup_explicit_p0`.  It is a
*separate* lemma because the single second-slot dimension-shift step lemma
`tateCup_p0_shift_reduction` (cup-13-2-2-2) carries `NeZero q` and maps B-degree
`q + 1` to shiftUp-degree `q`, so its smallest reachable B-degree is `2`
(`q = 1`).  The theorem's `q = 1` case (B-degree `1`) is therefore *not*
reducible by that step lemma; it reduces instead to bidegree `(0, 0)` on
`shiftUp B`, a degree-`0` (non-`tateCohomologyIsoGroupCohomology`) situation
identified through `IsTateCup.degree_zero` and the invariants pairing
`invariantsCup`.

Route (see cup-13-2-3-1-1): use `IsTateCup.delta_right` of `tateCup_isTateCup` at
`p = 0`, `q = 0` on the second-slot dimension-shift SES
`shiftUpShortComplex B` / `shiftUpShortComplex C` with the shifted pairings
`indPairingRight` / `shiftUpPairingRight` (the degree-`0` analogue of
`tateCup_p0_shift_reduction`, proved inline), identify the shifted degree-`(0,0)`
cup via `tateCup_isTateCup.degree_zero`/`invariantsCup` through the norm quotients
(`tateH0Class` / `tateH0ToTateZero`), and obtain the snake-descent representative
of the arbitrary `1`-cocycle `y` via `CFT.Foundations.shiftUp_δ_surjective`
(degree `0`) with `tateδ_tateCocycleClass` and the cochain compatibility
`cupCochain_snake_descent_right` (at the `q = 0` analogue). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = 0 branch, q = 1 base case
theorem tateCup_explicit_p0_base_q1 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A.ρ.invariants)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (tateCup (k := k) (G := G) A B C φ 0 ((1 : ℕ) : ℤ)).hom
        (tateH0Class A x ⊗ₜ[k] tateCocycleClass B 1 y hy) =
      haveI : NeZero (0 + 1) := by rw [Nat.zero_add]; infer_instance
      have hcocycle : inhomogeneousCochains.d C (0 + 1)
          (fun g => φ.hom (cupCochain A B 0 1 (fun _ => (x : A)) y g)) = 0 := by
        have hx0 : (inhomogeneousCochains.d A 0).hom (fun _ => (x : A)) = 0 := by
          ext g
          simp [inhomogeneousCochains.d, x.2 (g 0), Pi.zero_apply (M := fun _ => A)]
        have hcup := cupCochain_cocycle A B 0 1 (fun _ => (x : A)) y hx0 hy
        exact d_cochain_comp_eq_zero φ (cupCochain A B 0 1 (fun _ => (x : A)) y) hcup
      (eqToHom (congrArg (tateCohomology C)
          (by norm_num : ((0 + 1 : ℕ) : ℤ) = ((0 : ℤ) + ((1 : ℕ) : ℤ))))).hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology C (0 + 1)).inv.hom
          ((groupCohomology.π C (0 + 1)).hom
            (groupCohomology.cocyclesMk
              (fun g => φ.hom (cupCochain A B 0 1 (fun _ => (x : A)) y g))
              hcocycle))) := by
  -- The `p = 0` cup at bidegree `(0, 1)` is already identified with the ordinary
  -- cohomology-level cup pushed through `φ` by `tateCup_explicit_zero_one`
  -- (`tateH0Class A x = tateH0ToTateZero A (H0Iso.inv x)` definitionally).  What
  -- remains is the cochain-level computation of that ordinary cup: `cupH A B 0 1`
  -- on explicit representatives (`cupH_π_π`) followed by `φ_* = map (id) φ`
  -- (`map_π_cocyclesMk`, `pull` at the identity) yields exactly the explicit
  -- `1`-cochain `g ↦ φ.hom (cupCochain A B 0 1 (fun _ => x) y g)`.
  have hx0 := d_const_invariant_eq_zero A x
  have hcocycle : inhomogeneousCochains.d C (0 + 1)
      (fun g => φ.hom (cupCochain A B 0 1 (fun _ => (x : A)) y g)) = 0 :=
    d_cochain_comp_eq_zero φ _ (cupCochain_cocycle A B 0 1 (fun _ => (x : A)) y hx0 hy)
  -- The residual cochain-level cup formula.
  have hRHS : ((groupCohomology.functor k G (0 + 1)).map φ).hom
        (cupH A B 0 1 ((groupCohomology.H0Iso A).inv.hom x)
          ((groupCohomology.π B 1).hom (groupCohomology.cocyclesMk y hy)))
      = (groupCohomology.π C (0 + 1)).hom
          (groupCohomology.cocyclesMk
            (fun g => φ.hom (cupCochain A B 0 1 (fun _ => (x : A)) y g)) hcocycle) := by
    rw [H0Iso_inv_eq_π A x, cupH_π_π]
    rw [show ((groupCohomology.functor k G (0 + 1)).map φ).hom
          ((groupCohomology.π (A ⊗ B) (0 + 1)).hom
            (groupCohomology.cocyclesMk
              (cupCochain A B 0 1 ((groupCohomology.cochainsIso₀ A).inv.hom (x : A)) y)
              (cupCochain_cocycle A B 0 1
                ((groupCohomology.cochainsIso₀ A).inv.hom (x : A)) y
                (d_cochainsIso₀_inv_invariant A x) hy)))
        = (groupCohomology.map (MonoidHom.id G) φ (0 + 1)).hom
            ((groupCohomology.π (A ⊗ B) (0 + 1)).hom
              (groupCohomology.cocyclesMk
                (cupCochain A B 0 1 ((groupCohomology.cochainsIso₀ A).inv.hom (x : A)) y)
                (cupCochain_cocycle A B 0 1
                  ((groupCohomology.cochainsIso₀ A).inv.hom (x : A)) y
                  (d_cochainsIso₀_inv_invariant A x) hy)))
        from rfl]
    rw [map_π_cocyclesMk]
    congr 1
  -- Specialize the `(0,1)` rung.
  have key := tateCup_explicit_zero_one A B C φ ((groupCohomology.H0Iso A).inv.hom x)
      (tateCocycleClass B 1 y hy)
  rw [show (CFT.Foundations.tateCohomologyIsoGroupCohomology B 1).hom.hom
        (tateCocycleClass B 1 y hy)
      = (groupCohomology.π B 1).hom (groupCohomology.cocyclesMk y hy) from by
        unfold tateCocycleClass; rw [ModuleCat.hom_inv_apply]] at key
  rw [hRHS] at key
  -- `tateH0Class A x = tateH0ToTateZero A (H0Iso.inv x)` is definitional; degrees
  -- `((0 : ℕ) : ℤ) = 0` are defeq, so `key` closes the goal.
  exact key

/-- The bridge `tateδ_comp_isoGroupCohomology` read on a Tate-`δ` preimage: if
`TateCohomology.δ a` is the class `b ∈ Ĥⁿ⁺¹(S.X₁)` (up to the degree cast), then the ordinary
`groupCohomology.δ` sends the representative of `a` to the representative of `b`.
(Shared step of `tateCup_explicit_pos_step_left` / `_right`.) -/
private theorem groupCohomology_δ_isoGroupCohomology_hom_of_tateδ {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (n : ℕ) [NeZero n] (a : tateCohomology S.X₃ (n : ℤ))
    (b : tateCohomology S.X₁ ((n + 1 : ℕ) : ℤ))
    (hX : tateCohomology S.X₁ ((n + 1 : ℕ) : ℤ) = tateCohomology S.X₁ ((n : ℤ) + 1))
    (hab : (TateCohomology.δ hS (n : ℤ)).hom a = (eqToHom hX).hom b) :
    (groupCohomology.δ hS n (n + 1) rfl).hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₃ n).hom.hom a) =
      (CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).hom.hom b := by
  have h := congr($(CFT.Foundations.tateδ_comp_isoGroupCohomology hS n).hom a)
  simp only [ModuleCat.comp_apply] at h
  rw [h, hab]
  congr 1

/-- Every class of `Ĥ^{d+1}(X)` is a Tate-`δ` image from `Ĥ^d(shiftUp X)`: the middle term
`Ind_G X` of the shift-up sequence is Tate-acyclic, so `TateCohomology.δ` is an isomorphism.
(Shared opening of `tateCup_explicit_pos_base` / `_pos_step_left` / `_pos_step_right`.) -/
private theorem exists_tateδ_shiftUp_preimage (X : Rep k G) (d : ℤ)
    (x : tateCohomology (CFT.Foundations.shiftUpShortComplex X).X₁ (d + 1)) :
    ∃ x'', (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact X) d).hom x'' = x := by
  have hS := CFT.Foundations.shiftUpShortComplex_shortExact X
  have hac : ∀ n, CategoryTheory.Limits.IsZero
      (tateCohomology (CFT.Foundations.shiftUpShortComplex X).X₂ n) :=
    fun n => CFT.Foundations.isZero_tateCohomology_ind_full X n
  have : IsIso (TateCohomology.δ hS d) := isIso_tateδ_of_acyclic_middle hS hac d
  exact (ModuleCat.epi_iff_surjective _).1 inferInstance _

omit [Finite G] in
/-- Degree-index reconciliation for the ordinary connecting map: `groupCohomology.δ` into a
degree `j = n + 1` is the one into `n + 1` followed by the `eqToHom` cast. -/
private theorem groupCohomology_δ_eq_comp_eqToHom {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (n j : ℕ) (h : n + 1 = j) :
    groupCohomology.δ hS n j h =
      groupCohomology.δ hS n (n + 1) rfl ≫ eqToHom (congrArg (groupCohomology S.X₁) h) := by
  subst h
  simp

/-- Round trip through `Ĥ ≅ H` across a degree cast `m = n` (`m, n ≥ 1`): it is the Tate-side
`eqToHom` cast. -/
private theorem isoGroupCohomology_inv_eqToHom_hom (X : Rep k G) (m n : ℕ) [NeZero m]
    [NeZero n] (h : m = n) (Z : tateCohomology X (m : ℤ)) :
    (CFT.Foundations.tateCohomologyIsoGroupCohomology X n).inv.hom
        ((eqToHom (congrArg (groupCohomology X) h)).hom
          ((CFT.Foundations.tateCohomologyIsoGroupCohomology X m).hom.hom Z)) =
      (eqToHom (congrArg (tateCohomology X) (congrArg Nat.cast h))).hom Z := by
  subst h
  simp

/-- Elementwise degree-naturality of the Tate connecting map: transporting a class of
`Ĥ^{d₁}(S.X₃)` along a degree identity `d₁ = d₂` commutes with `TateCohomology.δ`.
(Shared cast-alignment step of `tateCup_explicit_pos_step_left` / `_right`.) -/
private theorem tateδ_hom_eqToHom {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {d₁ d₂ : ℤ} (h : d₁ = d₂) (w : tateCohomology S.X₃ d₁) :
    (TateCohomology.δ hS d₂).hom ((eqToHom (congrArg (tateCohomology S.X₃) h)).hom w) =
      (eqToHom (congrArg (tateCohomology S.X₁) (congrArg (· + 1) h))).hom
        ((TateCohomology.δ hS d₁).hom w) := by
  subst h
  simp

/-- The bridge `tateδ_comp_isoGroupCohomology` read on a group-cohomology class `M`: the
ordinary connecting map `groupCohomology.δ` is the Tate connecting map conjugated by the
identifications `Ĥⁿ ≅ Hⁿ` (`n ≥ 1`).  (Shared step of `tateCup_explicit_pos_step_left` /
`_right`.) -/
private theorem groupCohomology_δ_hom_eq_tateδ {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (n : ℕ) [NeZero n] (M : groupCohomology S.X₃ n) :
    (groupCohomology.δ hS n (n + 1) rfl).hom M =
      (CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).hom.hom
        ((eqToHom (congrArg (tateCohomology S.X₁) (by push_cast; ring :
          (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ)))).hom
          ((TateCohomology.δ hS (n : ℤ)).hom
            ((CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₃ n).inv.hom M))) := by
  have h := congr($(CFT.Foundations.tateδ_comp_isoGroupCohomology hS n).hom
      ((CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₃ n).inv.hom M))
  simp only [ModuleCat.comp_apply] at h
  rw [show (CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₃ n).hom.hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₃ n).inv.hom M) = M from
      congr($((CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₃ n).inv_hom_id).hom M)] at h
  exact h

-- Long proof (91 lines), the three questions: (1) necessary? Mostly: one dimension shift of the
-- first slot (`δ`-preimage `α''`, then `tateH0ToTateZero` preimage `a''`), `delta_left` of
-- `tateCup` against `cupH_delta_left`, the mixed `(0, 1)` rung `tateCup_explicit_zero_one`, and the
-- degree-cast reassembly. (2) lemma to extract? Done in this pass: the `δ`-preimage
-- (`exists_tateδ_shiftUp_preimage`), the `Ĥ ≅ H` bridge of `δ` (`groupCohomology_δ_hom_eq_tateδ`),
-- the cast lemmas `tateδ_hom_eqToHom`, `groupCohomology_δ_eq_comp_eqToHom`,
-- `isoGroupCohomology_inv_eqToHom_hom` are shared with `tateCup_explicit_pos_step_left`/`_right`
-- (155 → 91 lines); what remains is the `0 → 1` seam `hgA` (through `tateH0ToTateZero_comp_tateδ`,
-- specific to the degree-zero source) and the final `rw` chain. No construction problem. (3)
-- suboptimal or circular? No: the base case is a single shift onto the already-proved `(0, 1)`
-- rung, not an induction.
/-- **Base case `(p, q) = (1, 1)` of the explicit Tate cup formula, `p > 0`
branch** (blueprint `cup:tate-explicit`, Prop. 2.14, `p > 0`).

This is the starting point for the double dimension-shift induction that proves
`CFT.Cup.tateCup_explicit_pos`.  It is the `(1, 1)` specialization of that
statement, phrased in exactly the same `.inv`/`eqToHom` shape so the assembly
child (`cup-13-1-5`) can rewrite with it: for `α ∈ Ĥ¹(G, A)`, `β ∈ Ĥ¹(G, B)`,
```
tateCup A B C φ 1 1 (α ⊗ β)
  = (Ĥ ≅ H)⁻¹ (φ_* (cupH A B 1 1 ((Ĥ ≅ H) α) ((Ĥ ≅ H) β)))
```
where `Ĥ ≅ H` is `CFT.Foundations.tateCohomologyIsoGroupCohomology` (degrees
`1`, `1`, `2 = 1 + 1`) and `φ_* := (groupCohomology.functor k G 2).map φ`.

Proof route (deferred): double dimension shift *down* to the `(0, 0)`
degree-zero base of `CFT.Cup.tateCup_isTateCup` (`IsTateCup.degree_zero`,
matched against `CFT.Cup.cupH_zero_zero` / `CFT.Cup.cup00`), transporting across
the `0/1` boundary with `IsTateCup.delta_left`/`delta_right` +
`CFT.Cup.cupH_delta_left`/`cupH_delta_right`, the δ-intertwining
`CFT.Foundations.tateδ_comp_isoGroupCohomology`, and the coefficient
intertwining `CFT.Foundations.tateCohomologyFunctor_map_comp_isoGroupCohomology`
(cup-13-1-1), reusing the φ-compatible `Ind_G` dimension-shift pairings from
cup-12-3-2.  No added hypotheses. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p > 0 branch, base case (1,1)
theorem tateCup_explicit_pos_base (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (α : tateCohomology A ((1 : ℕ) : ℤ))
    (β : tateCohomology B ((1 : ℕ) : ℤ)) :
    (tateCup (k := k) (G := G) A B C φ ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ)).hom (α ⊗ₜ[k] β) =
      (eqToHom (congrArg (tateCohomology C)
          (by norm_num : ((1 + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)))).hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology C (1 + 1)).inv.hom
          (((groupCohomology.functor k G (1 + 1)).map φ).hom
            (cupH A B 1 1
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology A 1).hom.hom α)
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology B 1).hom.hom β)))) := by
  -- The whole-group shift-up SES `0 → A → Ind_G A → shiftUp A → 0` (middle Tate-acyclic).
  have hSA := CFT.Foundations.shiftUpShortComplex_shortExact A
  have hSC := CFT.Foundations.shiftUpShortComplex_shortExact C
  -- `TateCohomology.δ hSA 0 : Ĥ⁰(shiftUp A) ≅ Ĥ¹(A)`; write `α = TateCohomology.δ hSA 0 α''`
  -- (degree-0 class),
  -- then `α'' = tateH0ToTateZero (shiftUp A) a''` (norm-quotient regime).
  obtain ⟨α'', hα''⟩ :
      ∃ α'', (TateCohomology.δ hSA (0 : ℤ)).hom α'' = α :=
    exists_tateδ_shiftUp_preimage A 0 _
  obtain ⟨a'', ha''⟩ :
      ∃ a'', (CFT.Foundations.tateH0ToTateZero
        (CFT.Foundations.shiftUpShortComplex A).X₃).hom a'' = α'' :=
    (ModuleCat.epi_iff_surjective _).1
      (CFT.Foundations.tateTyingExactRight _).2 _
  -- The two ladder squares of the left shift-up pairing (for `hDL` and `cupH_delta_left`).
  have hf := by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
      MonoidalCategory.tensorHom_id] using shiftUp_ladder_left_f A B C φ
  have hg := by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
      MonoidalCategory.tensorHom_id] using (shiftUp_ladder_left_g A B C φ).symm
  -- `delta_left` of `tateCup` for this SES at `p = 0`, `q = 1`.
  have hDL := (tateCup_isTateCup (k := k) (G := G)).delta_left hSA hSC B
      (indPairingLeft A B C φ) φ (shiftUpPairingLeft A B C φ)
      hf hg
      (0 : ℤ) (1 : ℤ)
  have hDLe := congr($(hDL).hom (α'' ⊗ₜ[k] β))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hDLe
  rw [hα''] at hDLe
  -- The inner shifted `(0,1)` cup is the mixed-degree base rung (cup-13-1-2-1).
  rw [← ha''] at hDLe
  erw [tateCup_explicit_zero_one (CFT.Foundations.shiftUpShortComplex A).X₃ B
    (CFT.Foundations.shiftUpShortComplex C).X₃ (shiftUpPairingLeft A B C φ) a'' β] at hDLe
  rw [groupCohomology.functor_map] at hDLe
  -- Second-slot ordinary representative.
  set yB : groupCohomology B 1 :=
    (CFT.Foundations.tateCohomologyIsoGroupCohomology B 1).hom.hom β with hyB
  -- (hgA) first-slot `0 → 1` seam: `grpδ hSA 0 1 a'' = (Ψ_A 1).hom α`.
  have hgA : (groupCohomology.δ hSA 0 1 rfl).hom a''
      = (CFT.Foundations.tateCohomologyIsoGroupCohomology A 1).hom.hom α := by
    have h1 : α = (CFT.Foundations.tateCohomologyIsoGroupCohomology A 1).inv.hom
        ((groupCohomology.δ hSA 0 1 rfl).hom a'') := by
      have h0 := congr($(CFT.Foundations.tateH0ToTateZero_comp_tateδ hSA).hom a'')
      simp only [ModuleCat.comp_apply] at h0
      rw [ha'', hα''] at h0
      exact h0
    rw [h1, Iso.inv_hom_id_apply]
  -- (I) `cupH_delta_left` at representatives `a''`, `yB` (p = 0, q = 1).
  have hcdl := cupH_delta_left hSA hSC B (indPairingLeft A B C φ) φ
      (shiftUpPairingLeft A B C φ)
      hf hg
      0 1 a'' yB
  rw [hgA] at hcdl
  -- Name the inner shifted-cup class `M` (in `map ∘ cupH` form, as it appears in `hDLe`).
  set M : groupCohomology (CFT.Foundations.shiftUpShortComplex C).X₃ (0 + 1) :=
    (groupCohomology.map (MonoidHom.id G) (shiftUpPairingLeft A B C φ) (0 + 1)).hom
      (cupH (CFT.Foundations.shiftUpShortComplex A).X₃ B 0 1 a'' yB)
    with hM
  -- (TL) Tate-`δ` ↔ group-`δ` bridge for `SC` at degree `0 + 1 = 1`, on `w := Ψ⁻¹ M`.
  have hTL := groupCohomology_δ_hom_eq_tateδ hSC (0 + 1) M
  -- (hRg) rewrite the goal's ordinary-cup RHS into `grpδ`-image form via `hcdl`.
  have hRg : ((groupCohomology.functor k G (1 + 1)).map φ).hom
        (cupH A B 1 1
          ((CFT.Foundations.tateCohomologyIsoGroupCohomology A 1).hom.hom α) yB)
      = (groupCohomology.δ hSC (0 + 1) (1 + 1) (by omega)).hom M := by
    rw [groupCohomology.functor_map]; exact hcdl.symm
  rw [hRg]
  -- (hL) LHS degree normalization to match `hDLe` (all defeq).
  have hL : (tateCup A B C φ ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ)).hom (α ⊗ₜ[k] β)
      = (tateCup (CFT.Foundations.shiftUpShortComplex A).X₁ B
          (CFT.Foundations.shiftUpShortComplex C).X₁ φ ((0 : ℤ) + 1) (1 : ℤ)).hom
          (α ⊗ₜ[k] β) := rfl
  -- (hpsi_el) elementwise group-side iso round-trip collapse (RHS).
  have hpsi_el : ∀ (Z : tateCohomology
        (CFT.Foundations.shiftUpShortComplex C).X₁ ((0 + 1 + 1 : ℕ) : ℤ)),
      (CFT.Foundations.tateCohomologyIsoGroupCohomology C (1 + 1)).inv.hom
          ((eqToHom (congrArg (groupCohomology (CFT.Foundations.shiftUpShortComplex C).X₁)
              (by omega : (0 + 1) + 1 = 1 + 1))).hom
            ((CFT.Foundations.tateCohomologyIsoGroupCohomology
              (CFT.Foundations.shiftUpShortComplex C).X₁ (0 + 1 + 1)).hom.hom Z))
        = (eqToHom (congrArg (tateCohomology
            (CFT.Foundations.shiftUpShortComplex C).X₁)
            (by norm_num : ((0 + 1 + 1 : ℕ) : ℤ) = ((1 + 1 : ℕ) : ℤ)))).hom Z :=
    fun Z => isoGroupCohomology_inv_eqToHom_hom _ (0 + 1 + 1) (1 + 1) (by omega) Z
  -- Assemble: LHS → `TateCohomology.δ` form; RHS group-`δ` → `TateCohomology.δ` form; then collapse
  -- casts.
  rw [hL, hDLe, groupCohomology_δ_eq_comp_eqToHom hSC (0 + 1) (1 + 1) (by omega)]
  simp only [ModuleCat.comp_apply]
  rw [hTL, hpsi_el, tateδ_hom_eqToHom hSC (d₁ := ((0 + 1 : ℕ) : ℤ)) (d₂ := (0 : ℤ) + 1)
    (by norm_num), hM]
  simp only [← ModuleCat.comp_apply, Category.assoc, eqToHom_trans]
  rfl

/-! ### Dimension-shift step lemmas for the `p > 0` explicit formula

The `p > 0` explicit formula `tateCup_explicit_pos` is proved (in the assembly
child `cup-13-1-5`) by a double `Nat.le_induction` in the two bidegrees, starting
from the base case at `(1, 1)` (`cup-13-1-2`) and propagating along the two
dimension-shift steps: first slot `(p, q) → (p+1, q)` (this section, `cup-13-1-4`)
and second slot `(p, q) → (p, q+1)` (`cup-13-1-3`).

To state the induction cleanly we package the explicit identity `(★)` at a fixed
bidegree `(p, q)`, quantified over **all** coefficient modules and pairings — the
form required so the dimension-shift argument (which replaces `A` by `shiftUp A`,
etc.) can invoke the induction hypothesis at the shifted modules. -/

/-- The explicit `p > 0` Tate cup formula `(★)` at bidegree `(p, q)`
(blueprint `cup:tate-explicit`, Prop. 2.14), quantified over all coefficient
modules `A, B, C` and all pairings `φ : A ⊗ B ⟶ C`.  This is the statement of
`tateCup_explicit_pos` at the single bidegree `(p, q)`, phrased as a `Prop` so it
can serve as both hypothesis and conclusion of the dimension-shift step lemmas
`tateCup_explicit_pos_step_left` / `tateCup_explicit_pos_step_right`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p > 0 branch, bidegree (p,q)
def TateCupExplicitPosStar (p q : ℕ) [NeZero p] [NeZero q] : Prop :=
  ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
      (α : tateCohomology A (p : ℤ))
      (β : tateCohomology B (q : ℤ)),
    (tateCup (k := k) (G := G) A B C φ (p : ℤ) (q : ℤ)).hom (α ⊗ₜ[k] β) =
      haveI : NeZero (p + q) :=
        ⟨by simpa using Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne p)) q |>.ne'⟩
      (eqToHom (congrArg (tateCohomology C)
          (by push_cast; ring : ((p + q : ℕ) : ℤ) = (p : ℤ) + (q : ℤ)))).hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology C (p + q)).inv.hom
          (((groupCohomology.functor k G (p + q)).map φ).hom
            (cupH A B p q
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology A p).hom.hom α)
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology B q).hom.hom β))))

-- Long proof (97 lines), the three questions: (1) necessary? Yes for the remaining part:
-- `delta_left` of `tateCup`, the induction hypothesis at the shifted modules, `cupH_delta_left` at
-- the representatives and the reassembly of three degree casts (`↑(p+1)` vs `↑p+1`, `↑(p+q)` vs
-- `↑p+↑q`, `p+q+1` vs `p+1+q`). (2) lemma to extract? Done: the opening `δ`-preimage, the
-- `grpδ`/Tate-`δ` bridges (`groupCohomology_δ_isoGroupCohomology_hom_of_tateδ`,
-- `groupCohomology_δ_hom_eq_tateδ`) and the three generic cast lemmas are shared with the twin
-- `tateCup_explicit_pos_step_right` and with `tateCup_explicit_pos_base` (171 → under 100 lines). A
-- single lemma for both slots would need the sign `(-1)^p` and two different `IsTateCup` fields, so
-- the two step proofs stay separate. (3) suboptimal or circular? No: it uses the hypothesis `hstep`
-- once, at the shifted modules.
/-- **First-slot dimension-shift step** for the `p > 0` explicit Tate cup formula
(blueprint `cup:tate-explicit`, Prop. 2.14).  For `p ≥ 1`, `q ≥ 1`, if the
explicit formula `(★)` holds at bidegree `(p, q)` (for all coefficient modules and
pairings), then it holds at bidegree `(p+1, q)`.

Proof route (dual, in the first slot, of `tateCup_explicit_pos_step_right`):
apply the whole-group dimension-shift short exact sequence
`0 → A → Ind_G A → shiftUp A → 0` (`CFT.Foundations.shiftUpShortComplex`) whose
middle term `Ind_G A` is Tate-acyclic, so `CFT.Cup.isIso_tateδ_of_acyclic_middle`
makes `TateCohomology.δ` an isomorphism `Ĥᵖ(shiftUp A) ≅ Ĥᵖ⁺¹(A)`; hence every degree-`(p+1)`
class in the first slot is a `δ`-image.  Transport `(★)` at `(p, q)` for
`shiftUp A` across the connecting maps using `IsTateCup.delta_left` of
`CFT.Cup.tateCup_isTateCup` together with `CFT.Cup.cupH_delta_left`, intertwining
the `Ĥ ≅ H` iso's `δ` via `CFT.Foundations.tateδ_comp_isoGroupCohomology` and its
coefficient functoriality `CFT.Foundations.tateCohomologyFunctor_map_comp_isoGroupCohomology`
(cup-13-1-1), reusing the first-slot `φ`-compatible pairings
(`CFT.Cup.indPairingLeft` / `CFT.Cup.shiftUpPairingLeft` with ladder squares
`shiftUp_ladder_left_f` / `shiftUp_ladder_left_g`) from cup-12-3-2.  `delta_left`
carries no sign.  No added hypotheses. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p > 0 branch, first-slot step
theorem tateCup_explicit_pos_step_left (p q : ℕ) [NeZero p] [NeZero q]
    (hstep : TateCupExplicitPosStar (k := k) (G := G) p q) :
    TateCupExplicitPosStar (k := k) (G := G) (p + 1) q := by
  have : NeZero (p + 1) := ⟨Nat.succ_ne_zero p⟩
  have : NeZero (p + q) :=
    ⟨by simpa using Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne p)) q |>.ne'⟩
  intro A B C φ α β
  -- The whole-group shift-up SES `0 → A → Ind_G A → shiftUp A → 0` (middle Tate-acyclic).
  have hSA := CFT.Foundations.shiftUpShortComplex_shortExact A
  have hSC := CFT.Foundations.shiftUpShortComplex_shortExact C
  -- Every degree-`(p+1)` first-slot class is a `TateCohomology.δ`-image: write `α =
  -- TateCohomology.δ α''`.
  -- (`TateCohomology.δ hSA p : Ĥᵖ(shiftUp A) ≅ Ĥᵖ⁺¹(A)`; degrees `↑(p+1)` and `↑p+1` bridged by
  -- `eqToHom`.)
  have hcastA : tateCohomology A ((p : ℤ) + 1)
      = tateCohomology A ((p + 1 : ℕ) : ℤ) :=
    congrArg (tateCohomology A) (by push_cast; ring)
  obtain ⟨α'', hα''⟩ :
      ∃ α'', (TateCohomology.δ hSA (p : ℤ)).hom α'' = (eqToHom hcastA.symm).hom α :=
    exists_tateδ_shiftUp_preimage A p _
  -- The two ladder squares of the left shift-up pairing (for `hDL` and `cupH_delta_left`).
  have hf := by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
      MonoidalCategory.tensorHom_id] using shiftUp_ladder_left_f A B C φ
  have hg := by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
      MonoidalCategory.tensorHom_id] using (shiftUp_ladder_left_g A B C φ).symm
  -- `delta_left` of `tateCup` for this SES (verbatim `isTateCup_step_left`, backward branch).
  have hDL := (tateCup_isTateCup (k := k) (G := G)).delta_left hSA hSC B
      (indPairingLeft A B C φ) φ (shiftUpPairingLeft A B C φ)
      hf hg
      (p : ℤ) (q : ℤ)
  -- Apply the morphism identity `hDL` to the element `α'' ⊗ₜ β`.
  have hDLe := congr($(hDL).hom (α'' ⊗ₜ[k] β))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hDLe
  rw [hα''] at hDLe
  -- Rewrite the inner shifted-module `tateCup` via the induction hypothesis `hstep`
  -- (stated at the shifted modules `SA.X₃ = shiftUp A`, `SC.X₃ = shiftUp C`).
  rw [hstep (CFT.Foundations.shiftUpShortComplex A).X₃ B
    (CFT.Foundations.shiftUpShortComplex C).X₃ (shiftUpPairingLeft A B C φ) α'' β] at hDLe
  rw [groupCohomology.functor_map] at hDLe
  -- Abbreviations for the two representative classes fed into the ordinary cup product.
  set xA : groupCohomology (CFT.Foundations.shiftUpShortComplex A).X₃ p :=
    (CFT.Foundations.tateCohomologyIsoGroupCohomology
      (CFT.Foundations.shiftUpShortComplex A).X₃ p).hom.hom α'' with hxA
  set yB : groupCohomology B q :=
    (CFT.Foundations.tateCohomologyIsoGroupCohomology B q).hom.hom β with hyB
  -- (hgA) `grpδ` sends the shifted class `xA` to the ordinary image of `α`.
  have hgA : (groupCohomology.δ hSA p (p + 1) rfl).hom xA
      = (CFT.Foundations.tateCohomologyIsoGroupCohomology A (p + 1)).hom.hom α :=
    groupCohomology_δ_isoGroupCohomology_hom_of_tateδ hSA p α'' α hcastA.symm hα''
  -- (I) `cupH_delta_left` at the representatives `xA`, `yB`.
  have hcdl := cupH_delta_left hSA hSC B (indPairingLeft A B C φ) φ
      (shiftUpPairingLeft A B C φ) hf hg p q xA yB
  rw [hgA] at hcdl
  -- After `rw [hgA]`, `hcdl` reads (using `SA.X₁ ≡ A`, `SC.X₁ ≡ C`,
  -- `SA.X₃ ≡ shiftUp A`, `SC.X₃ ≡ shiftUp C` definitionally):
  --   `grpδ hSC (p+q) (p+1+q) (cupHPairing (shiftUp A) B (shiftUp C) φ'' p q xA yB)`
  --     `= cupHPairing A B C φ (p+1) q ((Ψ_A (p+1)).hom α) yB`
  -- which is exactly the ordinary-cohomology `δ`-image identity feeding the RHS of
  -- the goal `(★)` at `(p+1, q)`.
  -- Name the inner shifted-cup class `M` (in `map ∘ cupH` form as it appears in
  -- `hDLe`; it is defeq to `cupHPairing (shiftUp A) B (shiftUp C) φ'' p q xA yB`).
  set M : groupCohomology (CFT.Foundations.shiftUpShortComplex C).X₃ (p + q) :=
    (groupCohomology.map (MonoidHom.id G) (shiftUpPairingLeft A B C φ) (p + q)).hom
      (cupH (CFT.Foundations.shiftUpShortComplex A).X₃ B p q xA yB)
    with hM
  -- (TL) Tate-`δ` ↔ group-`δ` bridge for `SC` at degree `p+q`, applied to
  -- `w := Ψ_{shiftUp C}(p+q).inv M`.
  have hTL := groupCohomology_δ_hom_eq_tateδ hSC (p + q) M
  -- (hRg) rewrite the goal's ordinary-cup RHS into `grpδ`-image form via `hcdl`.
  have hRg : ((groupCohomology.functor k G (p + 1 + q)).map φ).hom
        (cupH A B (p + 1) q
          ((CFT.Foundations.tateCohomologyIsoGroupCohomology A (p + 1)).hom.hom α) yB)
      = (groupCohomology.δ hSC (p + q) (p + 1 + q) (by omega)).hom M := hcdl.symm
  rw [hRg]
  -- (hL) LHS degree/class normalization to match `hDLe` (all defeq: `↑(p+1) = ↑p+1`,
  -- `SA.X₁ = A`, `SC.X₁ = C`, and `eqToHom` of a proof-irrelevant identity).
  have hL : (tateCup A B C φ ((p + 1 : ℕ) : ℤ) (q : ℤ)).hom (α ⊗ₜ[k] β)
      = (tateCup (CFT.Foundations.shiftUpShortComplex A).X₁ B
          (CFT.Foundations.shiftUpShortComplex C).X₁ φ ((p : ℤ) + 1) (q : ℤ)).hom
          ((eqToHom hcastA.symm).hom α ⊗ₜ[k] β) := rfl
  -- (hpsi_el) elementwise group-side iso round-trip collapse (RHS).
  have hpsi_el : ∀ (Z : tateCohomology
        (CFT.Foundations.shiftUpShortComplex C).X₁ ((p + q + 1 : ℕ) : ℤ)),
      (CFT.Foundations.tateCohomologyIsoGroupCohomology C (p + 1 + q)).inv.hom
          ((eqToHom (congrArg (groupCohomology (CFT.Foundations.shiftUpShortComplex C).X₁)
              (by omega : (p + q) + 1 = p + 1 + q))).hom
            ((CFT.Foundations.tateCohomologyIsoGroupCohomology
              (CFT.Foundations.shiftUpShortComplex C).X₁ (p + q + 1)).hom.hom Z))
        = (eqToHom (congrArg (tateCohomology
            (CFT.Foundations.shiftUpShortComplex C).X₁)
            (by push_cast; ring : ((p + q + 1 : ℕ) : ℤ) = ((p + 1 + q : ℕ) : ℤ)))).hom Z :=
    fun Z => isoGroupCohomology_inv_eqToHom_hom _ (p + q + 1) (p + 1 + q) (by omega) Z
  -- Assemble: LHS → `TateCohomology.δ` form; RHS group-`δ` → `TateCohomology.δ` form; then collapse
  -- casts.
  rw [hL, hDLe, groupCohomology_δ_eq_comp_eqToHom hSC (p + q) (p + 1 + q) (by omega)]
  simp only [ModuleCat.comp_apply]
  rw [hTL, hpsi_el, tateδ_hom_eqToHom hSC (Nat.cast_add p q), hM]
  simp only [← ModuleCat.comp_apply, Category.assoc, eqToHom_trans]
  rfl

-- Long proof (94 lines), the three questions: (1) necessary? Yes for the remaining part: dual of
-- `tateCup_explicit_pos_step_left` in the second slot (`delta_right`, `cupH_delta_right`, plus the
-- shared `(-1)^p` sign that is cancelled by `congr 1`). (2) lemma to extract? Done: the shift-up
-- preimage, the `grpδ`/Tate-`δ` bridges and the cast lemma `tateδ_hom_eqToHom` are shared with the
-- twin (139 → under 100 lines); the two ladder squares are proved once and fed to both
-- `delta_right` and `cupH_delta_right`. (3) suboptimal or circular? No: `hstep` is used once, at
-- the shifted modules.
/-- **Second-slot dimension-shift step** for the `p > 0` explicit Tate cup
formula (blueprint `cup:tate-explicit`, Prop. 2.14).  For `p ≥ 1`, `q ≥ 1`, if
the explicit formula `(★)` holds at bidegree `(p, q)` (for all coefficient
modules and pairings), then it holds at bidegree `(p, q+1)`.

Proof route (deferred to `cup-13-1-3`; dual in the second slot of
`tateCup_explicit_pos_step_left`).  Apply the second-slot dimension-shift short
exact sequence `0 → B → Ind_G B → shiftUp B → 0`
(`CFT.Foundations.shiftUpShortComplex`) whose middle term `Ind_G B` is
Tate-acyclic, so `CFT.Cup.isIso_tateδ_of_acyclic_middle` makes `TateCohomology.δ` an
isomorphism `Ĥᵍ(shiftUp B) ≅ Ĥᵍ⁺¹(B)`; hence every degree-`(q+1)` class in the
second slot is a `δ`-image.  Transport `(★)` at `(p, q)` for `shiftUp B` across
the connecting maps using `IsTateCup.delta_right` of `CFT.Cup.tateCup_isTateCup`
together with `CFT.Cup.cupH_delta_right`, intertwining the `Ĥ ≅ H` iso's `δ` via
`CFT.Foundations.tateδ_comp_isoGroupCohomology` and its coefficient
functoriality `CFT.Foundations.tateCohomologyFunctor_map_comp_isoGroupCohomology`
(cup-13-1-1), reusing the second-slot `φ`-compatible pairings
(`CFT.Cup.indPairingRight` / `CFT.Cup.shiftUpPairingRight`) from cup-12-3-2.
`delta_right` carries the `(-1)ᵖ` sign, which matches on both sides.  No added
hypotheses. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p > 0 branch, second-slot step
theorem tateCup_explicit_pos_step_right (p q : ℕ) [NeZero p] [NeZero q]
    (hstep : TateCupExplicitPosStar (k := k) (G := G) p q) :
    TateCupExplicitPosStar (k := k) (G := G) p (q + 1) := by
  have : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
  have : NeZero (p + q) :=
    ⟨by simpa using Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne p)) q |>.ne'⟩
  intro A B C φ α β
  -- The second-slot shift-up SES `0 → B → Ind_G B → shiftUp B → 0` (middle Tate-acyclic).
  have hSB := CFT.Foundations.shiftUpShortComplex_shortExact B
  have hSC := CFT.Foundations.shiftUpShortComplex_shortExact C
  -- Every degree-`(q+1)` second-slot class is a `TateCohomology.δ`-image: write `β =
  -- TateCohomology.δ β''`.
  have hcastB : tateCohomology B ((q : ℤ) + 1)
      = tateCohomology B ((q + 1 : ℕ) : ℤ) :=
    congrArg (tateCohomology B) (by push_cast; ring)
  obtain ⟨β'', hβ''⟩ :
      ∃ β'', (TateCohomology.δ hSB (q : ℤ)).hom β'' = (eqToHom hcastB.symm).hom β :=
    exists_tateδ_shiftUp_preimage B q _
  -- `delta_right` of `tateCup` for this SES (verbatim `isTateCup_agree_right_step`, shiftUp
  -- The two ladder squares of the right shift-up pairing (for `hDR` and `cupH_delta_right`).
  have hf := by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
      MonoidalCategory.id_tensorHom] using shiftUp_ladder_right_f A B C φ
  have hg := by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
      MonoidalCategory.id_tensorHom] using (shiftUp_ladder_right_g A B C φ).symm
  -- branch).
  have hDR := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
      (indPairingRight A B C φ) φ (shiftUpPairingRight A B C φ)
      hf hg
      (p : ℤ) (q : ℤ)
  -- Apply the morphism identity `hDR` to the element `α ⊗ₜ β''`.
  have hDRe := congr($(hDR).hom (α ⊗ₜ[k] β''))
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at hDRe
  rw [hβ''] at hDRe
  -- Rewrite the inner shifted-module `tateCup` via the induction hypothesis `hstep`
  -- (stated at the shifted modules `SB.X₃ = shiftUp B`, `SC.X₃ = shiftUp C`).
  rw [hstep A (CFT.Foundations.shiftUpShortComplex B).X₃
    (CFT.Foundations.shiftUpShortComplex C).X₃ (shiftUpPairingRight A B C φ) α β''] at hDRe
  rw [groupCohomology.functor_map] at hDRe
  -- Abbreviations for the two representative classes fed into the ordinary cup product.
  set xA : groupCohomology A p :=
    (CFT.Foundations.tateCohomologyIsoGroupCohomology A p).hom.hom α with hxA
  set yB : groupCohomology (CFT.Foundations.shiftUpShortComplex B).X₃ q :=
    (CFT.Foundations.tateCohomologyIsoGroupCohomology
      (CFT.Foundations.shiftUpShortComplex B).X₃ q).hom.hom β'' with hyB
  -- (hgB) `grpδ` sends the shifted class `yB` to the ordinary image of `β`.
  have hgB : (groupCohomology.δ hSB q (q + 1) rfl).hom yB
      = (CFT.Foundations.tateCohomologyIsoGroupCohomology B (q + 1)).hom.hom β :=
    groupCohomology_δ_isoGroupCohomology_hom_of_tateδ hSB q β'' β hcastB.symm hβ''
  -- (I) `cupH_delta_right` at the representatives `xA`, `yB`.
  have hcdr := cupH_delta_right hSB hSC A (indPairingRight A B C φ) φ
      (shiftUpPairingRight A B C φ) hf hg p q xA yB
  rw [hgB] at hcdr
  have : NeZero (p + q + 1) := ⟨Nat.succ_ne_zero _⟩
  -- Name the inner shifted-module cup class `M` (in `map ∘ cupH` form, as it appears in
  -- `hDRe` after `rw [groupCohomology.functor_map]`; defeq to
  -- `cupHPairing A SB.X₃ SC.X₃ φ'' p q xA yB`).
  set M : groupCohomology (CFT.Foundations.shiftUpShortComplex C).X₃ (p + q) :=
    (groupCohomology.map (MonoidHom.id G) (shiftUpPairingRight A B C φ) (p + q)).hom
      (cupH A (CFT.Foundations.shiftUpShortComplex B).X₃ p q xA yB)
    with hM
  -- (hTL) Tate-`δ` ↔ group-`δ` bridge for `SC` at degree `p+q`, applied to
  -- `Ψ_{shiftUp C}(p+q).inv M`.
  have hTL := groupCohomology_δ_hom_eq_tateδ hSC (p + q) M
  -- (hRg) rewrite the goal's ordinary-cup RHS into `(-1)^p • grpδ`-image form via `hcdr`.
  have hRg : ((groupCohomology.functor k G (p + (q + 1))).map φ).hom
        (cupH A B p (q + 1)
          ((CFT.Foundations.tateCohomologyIsoGroupCohomology A p).hom.hom α)
          ((CFT.Foundations.tateCohomologyIsoGroupCohomology B (q + 1)).hom.hom β))
      = ((-1 : k) ^ p) • (groupCohomology.δ hSC (p + q) (p + q + 1) rfl).hom M := hcdr.symm
  -- (hL) LHS degree/class normalization to match `hDRe` (all defeq: `↑(q+1) = ↑q+1`,
  -- `SB.X₁ = B`, `SC.X₁ = C`, and `eqToHom` of a proof-irrelevant identity).
  have hL : (tateCup A B C φ (p : ℤ) ((q + 1 : ℕ) : ℤ)).hom (α ⊗ₜ[k] β)
      = (tateCup A (CFT.Foundations.shiftUpShortComplex B).X₁
          (CFT.Foundations.shiftUpShortComplex C).X₁ φ (p : ℤ) ((q : ℤ) + 1)).hom
          (α ⊗ₜ[k] (eqToHom hcastB.symm).hom β) := rfl
  -- (hpsi_el) group-side iso round-trip collapse (RHS); `p+(q+1) ≡ p+q+1` defeq.
  have hpsi_el : ∀ (W : tateCohomology
        (CFT.Foundations.shiftUpShortComplex C).X₁ ((p + q + 1 : ℕ) : ℤ)),
      (CFT.Foundations.tateCohomologyIsoGroupCohomology C (p + (q + 1))).inv.hom
          ((CFT.Foundations.tateCohomologyIsoGroupCohomology
            (CFT.Foundations.shiftUpShortComplex C).X₁ (p + q + 1)).hom.hom W)
        = W := by
    intro W
    exact congr($((CFT.Foundations.tateCohomologyIsoGroupCohomology
      (CFT.Foundations.shiftUpShortComplex C).X₁ (p + q + 1)).hom_inv_id).hom W)
  -- Assemble: LHS → `TateCohomology.δ` form (via `delta_right`, orientation reversed); RHS
  -- group-`δ`
  -- → `TateCohomology.δ` form (via `hTL`); cancel the shared `(-1)^p` sign; collapse `eqToHom`
  -- casts.
  rw [hL, ← hDRe, hRg]
  rw [map_smul, map_smul]
  simp only [Int.natAbs_natCast]
  congr 1
  rw [tateδ_hom_eqToHom hSC (Nat.cast_add p q), hTL, hpsi_el]
  simp only [← ModuleCat.comp_apply, Category.assoc, eqToHom_trans]
  rfl

/-! ## Left-unitality of the Tate cup product (`1̄ ∪ β = β`) -/

/-- **Left-unitality of the Tate cup product** (general Cup-side prerequisite of
`tn:cup-delta-gamma`). Cupping with the degree-`0` generator `1̄ ∈ Ĥ⁰(G, 𝟙_)` of
the monoidal unit `𝟙_ (Rep k G) = Rep.trivial k G k`, through the left unitor
pairing `λ_ A : 𝟙_ ⊗ A ⟶ A`, is the identity on `Ĥⁿ(G, A)` in **every** degree
`n ∈ ℤ`: `1̄ ∪ β = β` (modulo the degree bookkeeping `0 + n = n`, absorbed by
`eqToHom`). Here `1̄ := tateH0Class (𝟙_) ⟨1, …⟩` is the class of the invariant
`1 : k`.

This is a general property of `CFT.Cup.tateCup` and belongs in the Cup module,
not locally in Part 5. It holds at bidegree `(0, 0)` by
`IsTateCup.degree_zero` (the invariants pairing with the unit is the identity via
`invariantsCup`/`H0Iso`) and propagates to all `n` by dimension shift through
`IsTateCup.delta_left`/`delta_right` applied to a short exact sequence with a
Tate-acyclic middle term (as in `tateCup_zero_negOne_of_acyclic_middle`), since
the unit generator is fixed by the connecting maps up to the induced module iso.

Specialized to `k = ℤ`, `G = ↥H`, `A = Rep.res H.subtype (Rep.trivial ℤ G ℤ)`
(which *is* `Rep.trivial ℤ ↥H ℤ`, the monoidal unit of `Rep ℤ ↥H`, whose
restricted left unitor coincides with `ρ_ (res ℤ)`), this yields the identity
`(tateCup (res ℤ) (res ℤ) (res ℤ) (ρ_ (res ℤ)).hom 0 n).hom (1̄ ⊗ₜ β) = β`
needed by `tate-nakayama-4-1-2-3`. -/
-- blueprint.tex cup:tate (Prop. 2.13); tn:cup-delta-gamma (a): unit acts as identity
theorem tateCup_one_left (A : Rep k G) (n : ℤ)
    (β : tateCohomology A n) :
    (tateCup (k := k) (G := G) (Rep.trivial k G k) A A (λ_ A).hom 0 n).hom
        (tateH0Class (Rep.trivial k G k)
            ⟨(1 : k), (Representation.mem_invariants _ _).2 (fun _ => rfl)⟩
          ⊗ₜ[k] β)
      = (eqToHom (congrArg (tateCohomology A)
          (by ring : n = (0 : ℤ) + n))).hom β := by
  -- The general left-unitality statement of the Tate cup product, evaluated at `β`,
  -- all worked out in the plain function-coe form so the `whiskerRight`/`leftUnitor`
  -- and `toSpanSingleton` computation lemmas apply cleanly; the final `exact` bridges
  -- the coe form to the `.hom` form (and `tateFundamentalClass` to `tateH0Class`) by defeq.
  have hkey : tateCohomology A (0 + n)
      = tateCohomology A n := by rw [zero_add]
  have hg : tateCohomology A n
      = tateCohomology A (0 + n) := by rw [zero_add]
  -- `oneHom` sends the scalar `1 : k` to the fundamental class `1̄ ∈ Ĥ⁰(G, 𝟙_)`.
  have hone : (ConcreteCategory.hom (oneHom (k := k) (G := G))) (1 : k)
      = tateFundamentalClass (k := k) (G := G) := by
    have h1 : (ConcreteCategory.hom (oneHom (k := k) (G := G))) (1 : k)
        = (1 : k) • tateFundamentalClass (k := k) (G := G) := rfl
    rw [h1, one_smul]
  have key := tateCup_left_unitor (k := k) (G := G) A n
  have hβ := congrArg
    (fun f : tateCohomology A n ⟶ tateCohomology A n => f β) key
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] at hβ
  rw [hone] at hβ
  -- `hβ : (eqToHom hkey) ((tateCup …) (tateFundamentalClass ⊗ₜ β)) = β`.
  have hβ2 : (tateCup (k := k) (G := G) (Rep.trivial k G k) A A (λ_ A).hom 0 n)
        (tateFundamentalClass (k := k) (G := G) ⊗ₜ[k] β)
      = (eqToHom hg) β := by
    conv_rhs => rw [← hβ]
    rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]
    -- `Rep.trivial k G k = 𝟙_ (Rep k G)` definitionally.
    rfl
  exact hβ2

/-! ## The single second-slot dimension-shift reduction step (`cup-13-2-2-2`)

Assembling the crux single-step reduction lemma for the `p = 0` branch of
`tateCup_explicit_p0` (blueprint `cup:tate-explicit`, Prop. 2.14) from the
available pieces: `IsTateCup.delta_right` (clause (iv)) of `tateCup_isTateCup`
and the cochain-level connecting-map computation `tateδ_tateCocycleClass`
(`cup-13-2-1`).  It expresses the degree-`(q+1)` Tate cup on `B` (on the
snake-descent cocycle representative) in terms of the degree-`q` Tate cup on the
shifted module `shiftUp B`, transported by the second-slot connecting map. -/

-- Long proof (71 lines), the three questions: (1) necessary? Yes: `delta_right` of `tateCup`
-- applied to the element, then `hgen`, which transports the cup across the degree cast `d = q + 1`
-- of its second argument (by `subst`), and the snake class identification. (2) lemma to extract?
-- `hgen` is specific to this cup and its arguments; the substantive inputs are lemmas
-- (`tateCup_isTateCup`, `tateδ_tateCocycleClass`). (3) suboptimal or circular? No.
open CFT.Foundations CategoryTheory.Limits in
/-- **Single second-slot dimension-shift reduction step for `tateCup (0, ·)` on
cocycle representatives** (blueprint `cup:tate-explicit`, Prop. 2.14, `p = 0`).

Fix a finite group `G`, a pairing `φ : A ⊗ B ⟶ C`, an invariant `x ∈ Aᴳ`, and
`q ≥ 1` (`NeZero q`).  Use the second-slot dimension-shift short exact sequence
`SB := shiftUpShortComplex B` (`0 → B → ind B → shiftUp B → 0`, middle term
`ind B` Tate-acyclic by `isZero_tateCohomology_ind_full`), its target
`SC := shiftUpShortComplex C`, and the `φ`-compatible shifted pairings
`indPairingRight` / `shiftUpPairingRight`.

Let `y' ∈ Zᵍ(G, shiftUp B)` be a `q`-cocycle representing a class in
`Ĥᵍ(G, shiftUp B)`, `u : Gᵍ → ind B` a cochain lift of `y'` along `SB.g`, and
`xB` its snake-descent `(q+1)`-cocycle along `SB.f` (`SB.f ∘ xB = ∂u`).  By
`tateδ_tateCocycleClass`, `[xB] = TateCohomology.δ SB [y']`, i.e. `[xB]` is the image of
`[y']` under the (inverse) dimension-shift connecting isomorphism
(`tateδIsoOfAcyclicMiddle` / `isIso_tateδ_of_acyclic_middle`).  Then the Tate cup
in bidegree `(0, q+1)` on the representative `[xB]` equals the second-slot
connecting map applied to the Tate cup in bidegree `(0, q)` on `[y']`:
```
tateCup A B C φ 0 (q+1) (x̄ ⊗ [xB])
  = TateCohomology.δ SC (0+q) (tateCup A (shiftUp B) (shiftUp C) (shiftUpPairingRight φ) 0 q (x̄ ⊗
  [y']))
```
(up to the degree-bridge `eqToHom` on `Ĥ(G, C)`).  This is `delta_right` at
`p = 0` (sign `(-1)^0 = 1`), `q → q`, in the shape used by
`tateCup_zero_negOne_of_acyclic_middle`, with the source connecting map on the
explicit cocycle class rewritten by `tateδ_tateCocycleClass`.  No added
hypotheses beyond the SES; keep `q ≥ 1` (`NeZero q`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = 0 second-slot dimension-shift reduction
theorem tateCup_p0_shift_reduction (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A.ρ.invariants) (q : ℕ) [NeZero q]
    (y' : (Fin q → G) → CFT.Foundations.shiftUp B)
    (hy' : inhomogeneousCochains.d (CFT.Foundations.shiftUp B) q y' = 0)
    (u : (Fin q → G) → CFT.Foundations.ind B)
    (hu : (groupCohomology.cochainsMap (MonoidHom.id G)
            (CFT.Foundations.shiftUpShortComplex B).g).f q u = y')
    (xB : (Fin (q + 1) → G) → B)
    (hxB : (CFT.Foundations.shiftUpShortComplex B).f.hom ∘ xB
            = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind B)).d q (q + 1) u)
    (hxBc : inhomogeneousCochains.d B (q + 1) xB = 0) :
    (tateCup (k := k) (G := G) A B C φ 0 ((q + 1 : ℕ) : ℤ)).hom
        (tateH0Class A x ⊗ₜ[k] tateCocycleClass B (q + 1) xB hxBc)
      = (eqToHom (congrArg (tateCohomology C)
          (by push_cast; ring : (0 + (q : ℤ)) + 1 = 0 + ((q + 1 : ℕ) : ℤ)))).hom
          ((TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact C)
              (0 + (q : ℤ))).hom
            ((eqToHom (show tateCohomology (CFT.Foundations.shiftUp C)
                  (0 + (q : ℤ))
                = tateCohomology (CFT.Foundations.shiftUpShortComplex C).X₃
                  (0 + (q : ℤ)) from rfl)).hom
              ((tateCup (k := k) (G := G) A (CFT.Foundations.shiftUp B)
                  (CFT.Foundations.shiftUp C) (shiftUpPairingRight A B C φ) 0 (q : ℤ)).hom
                (tateH0Class A x ⊗ₜ[k]
                  tateCocycleClass (CFT.Foundations.shiftUp B) q y' hy')))) := by
  have hSB := CFT.Foundations.shiftUpShortComplex_shortExact B
  have hSC := CFT.Foundations.shiftUpShortComplex_shortExact C
  -- A `(·).X₃`-typed handle on the shifted pairing.  Passing this (rather than
  -- `shiftUpPairingRight`, whose type is phrased with `shiftUp _`) into
  -- `delta_right` keeps the resulting connecting-composite well-typed under
  -- `instances` transparency, so `simp` can split it on elements without hitting
  -- the `shiftUp _ ≡ (shiftUpShortComplex _).X₃` defeq gap.
  let φ'' : A ⊗ (CFT.Foundations.shiftUpShortComplex B).X₃ ⟶
      (CFT.Foundations.shiftUpShortComplex C).X₃ := shiftUpPairingRight A B C φ
  let φ' : A ⊗ (CFT.Foundations.shiftUpShortComplex B).X₁ ⟶
      (CFT.Foundations.shiftUpShortComplex C).X₁ := φ
  -- Second-slot `δ`-compatibility (`delta_right`) at `(p, q) = (0, q)`.
  have hDR := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
    (indPairingRight A B C φ) φ' φ''
    (by change _ ≫ indPairingRight A B C φ = φ ≫ _
        simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
        MonoidalCategory.id_tensorHom] using shiftUp_ladder_right_f A B C φ)
    (by change indPairingRight A B C φ ≫ _ = _ ≫ shiftUpPairingRight A B C φ
        simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
        MonoidalCategory.id_tensorHom] using (shiftUp_ladder_right_g A B C φ).symm)
    0 (q : ℤ)
  rw [show ((-1 : k) ^ (0 : ℤ).natAbs) = 1 by norm_num, one_smul] at hDR
  -- Apply `delta_right` to the pure tensor `x̄ ⊗ [y']`.
  have happ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hDR)
    (tateH0Class A x ⊗ₜ[k]
      tateCocycleClass (CFT.Foundations.shiftUpShortComplex B).X₃ q y' hy')
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply] at happ
  simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at happ
  -- `happ : (eqToHom _) (TateCohomology.δ SC (0+q) (tateCup(shiftUp) 0 q (x̄ ⊗ [y'])))
  --          = tateCup(B) 0 (q+1) (x̄ ⊗ TateCohomology.δ SB q [y'])`.
  -- Rewrite the second-slot connecting map on `[y']` via the snake computation
  -- (`tateδ_tateCocycleClass`), phrased in the `ConcreteCategory` coercion form
  -- produced by the `simp` above (defeq to the `.hom` form of the lemma).
  rw [show (TateCohomology.δ hSB (q : ℤ))
        (tateCocycleClass (CFT.Foundations.shiftUpShortComplex B).X₃ q y' hy')
      = (eqToHom (congrArg (tateCohomology
            (CFT.Foundations.shiftUpShortComplex B).X₁)
            (by push_cast; ring : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1)))
          (tateCocycleClass (CFT.Foundations.shiftUpShortComplex B).X₁ (q + 1) xB hxBc)
      from tateδ_tateCocycleClass hSB q y' hy' u hu xB hxB hxBc] at happ
  -- Pull the tateCup family from ℤ-degree `q+1` to ℕ-degree `↑(q+1)`, absorbing
  -- the input `eqToHom` on the second tensor factor.
  have hgen : ∀ (d : ℤ) (hd : d = (q : ℤ) + 1)
      (b : tateCohomology (CFT.Foundations.shiftUpShortComplex B).X₁ d),
      (tateCup (k := k) (G := G) A (CFT.Foundations.shiftUpShortComplex B).X₁
          (CFT.Foundations.shiftUpShortComplex C).X₁ φ' 0 ((q : ℤ) + 1))
          (tateH0Class A x ⊗ₜ[k]
            (eqToHom (congrArg (tateCohomology
              (CFT.Foundations.shiftUpShortComplex B).X₁) hd)) b)
        = (eqToHom (congrArg (tateCohomology
              (CFT.Foundations.shiftUpShortComplex C).X₁) (by rw [hd])) :
              tateCohomology (CFT.Foundations.shiftUpShortComplex C).X₁ (0 + d)
                ⟶ _)
            ((tateCup (k := k) (G := G) A (CFT.Foundations.shiftUpShortComplex B).X₁
              (CFT.Foundations.shiftUpShortComplex C).X₁ φ' 0 d)
              (tateH0Class A x ⊗ₜ[k] b)) := by
    intro d hd b; subst hd
    simp only [eqToHom_refl, ModuleCat.id_apply]
  rw [hgen ((q + 1 : ℕ) : ℤ)
      (by push_cast; ring)
      (tateCocycleClass (CFT.Foundations.shiftUpShortComplex B).X₁ (q + 1) xB hxBc)] at happ
  -- Cancel the family-index `eqToHom` on the right of `happ` to isolate the
  -- `tateCup(B)` term, expressed via the source connecting map; the two residual
  -- `eqToHom`s on `Ĥ(G, C)` collapse (proof-irrelevance) to the stated one.
  have key := congrArg
    (fun z => (eqToHom (congrArg (tateCohomology C)
        (show (0 : ℤ) + ((q : ℤ) + 1) = 0 + ((q + 1 : ℕ) : ℤ) by push_cast; ring))) z)
    happ.symm
  simp only [← ModuleCat.comp_apply, eqToHom_refl] at key
  exact key

/-- **Degree-`0` cochain formula for the second-slot Tate connecting map on the
norm-quotient class of a `0`-cocycle** (blueprint `cup:tate-explicit`, `p = 0`,
`q = 0` induction base).

This is the degree-`0` analogue of `tateδ_tateCocycleClass`: `tateδ_tateCocycleClass`
carries `NeZero q` and intertwines with `groupCohomology.δ` through
`tateδ_comp_isoGroupCohomology`, neither of which is available at the seam degree
`0 → 1`.  Here the seam compatibility `tateH0ToTateZero_comp_tateδ` supplies the
same square at `0 → 1`, and the ordinary snake identity is `groupCohomology.δ_apply`
at `i = 0, j = 1`.

For a short exact sequence `S` and a `0`-cocycle `y' : G⁰ → S.X₃` (`hy'`), pick a
cochain lift `u : G⁰ → S.X₂` of `y'` along `S.g` (`hu`) and the snake-descent
`1`-cochain `xB : G¹ → S.X₁` with `S.f ∘ xB = ∂u` (`hxB`); then `xB` is a
`1`-cocycle (`hxBc`) and the Tate connecting map `TateCohomology.δ hS 0` sends the degree-`0`
Tate class of `y'` (the norm-quotient image `tateH0ToTateZero` of the `H⁰` class
`π (cocyclesMk y')`) to `tateCocycleClass S.X₁ 1 xB`.  No added hypotheses beyond
the SES data. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): degree-0 seam of the connecting map on cocycles
theorem tateδ_tateH0Class {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (y' : (Fin 0 → G) → S.X₃)
    (hy' : inhomogeneousCochains.d S.X₃ 0 y' = 0)
    (u : (Fin 0 → G) → S.X₂)
    (hu : (groupCohomology.cochainsMap (MonoidHom.id G) S.g).f 0 u = y')
    (xB : (Fin (0 + 1) → G) → S.X₁)
    (hxB : S.f.hom ∘ xB = (groupCohomology.inhomogeneousCochains S.X₂).d 0 (0 + 1) u)
    (hxBc : inhomogeneousCochains.d S.X₁ (0 + 1) xB = 0) :
    (TateCohomology.δ hS 0).hom
        ((CFT.Foundations.tateH0ToTateZero S.X₃).hom
          ((groupCohomology.π S.X₃ 0).hom
            (groupCohomology.cocyclesMk y'
              hy')))
      = tateCocycleClass S.X₁ (0 + 1) xB hxBc := by
  -- Ordinary degree-0 snake identity `δ [y'] = [xB]`.
  have hz : (groupCohomology.inhomogeneousCochains S.X₃).d 0 1 y' = 0 := by
    rw [groupCohomology.inhomogeneousCochains.d_def]; exact hy'
  have hδ := groupCohomology.δ_apply hS (i := 0) (j := 1) rfl y' hz u hu xB hxB
  -- Seam compatibility `tateH0ToTateZero ≫ TateCohomology.δ 0 = δ 0 1 ≫ (iso).inv`.
  have hseam := CFT.Foundations.tateH0ToTateZero_comp_tateδ hS
  -- Evaluate the seam square at the `H⁰`-class `π (cocyclesMk y')`.
  have happ := ConcreteCategory.congr_hom hseam
    ((groupCohomology.π S.X₃ 0) (groupCohomology.cocyclesMk y' hy'))
  simp only [ModuleCat.comp_apply] at happ
  -- `happ : TateCohomology.δ 0 (tateH0ToTateZero (π[y'])) = iso.inv (δ (π[y']))`.
  have h2 := congrArg
    (fun t => (CFT.Foundations.tateCohomologyIsoGroupCohomology S.X₁ 1).inv t) hδ
  exact happ.trans h2

-- Long proof (41 lines), the three questions: (1) necessary? Yes: the degree-zero twin of
-- `tateCup_p0_shift_reduction`, without the degree cast. (2) lemma to extract? The shared part is
-- `delta_right` + one `congrArg`; a common lemma would need the two degree conventions as
-- parameters. (3) suboptimal or circular? No.
/-- **Degree-`0` second-slot dimension-shift reduction step for the Tate cup**
(blueprint `cup:tate-explicit`, Prop. 2.14, `p = 0`, `q = 0` base).

The degree-`0` (`q = 0`) analogue of `tateCup_p0_shift_reduction`, which carries
`NeZero q` and only reaches B-degree `≥ 2`.  Where the parent uses
`tateCocycleClass`/`tateδ_tateCocycleClass` (both requiring `NeZero q`), here the
source degree-`0` class is the norm-quotient image `tateH0ToTateZero` of the `H⁰`
class `π (cocyclesMk y')` of the `0`-cocycle `y'`, and the connecting-map identity
`TateCohomology.δ hSB 0 [y'] = [xB]` is `tateδ_tateH0Class`.

The route exactly mirrors `tateCup_p0_shift_reduction`: `delta_right` at
`(p, q) = (0, 0)` (sign `(-1)^0 = 1`), split on the pure tensor, rewrite the
second-slot connecting map via `tateδ_tateH0Class`, and collapse the degree-bridge
`eqToHom`s on `Ĥ(G, C)`.  No added hypotheses beyond the SES data. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = 0, q = 0 second-slot dimension-shift base
theorem tateCup_p0_shift_reduction_base (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A.ρ.invariants)
    (y' : (Fin 0 → G) → CFT.Foundations.shiftUp B)
    (hy' : inhomogeneousCochains.d (CFT.Foundations.shiftUp B) 0 y' = 0)
    (u : (Fin 0 → G) → CFT.Foundations.ind B)
    (hu : (groupCohomology.cochainsMap (MonoidHom.id G)
            (CFT.Foundations.shiftUpShortComplex B).g).f 0 u = y')
    (xB : (Fin (0 + 1) → G) → B)
    (hxB : (CFT.Foundations.shiftUpShortComplex B).f.hom ∘ xB
            = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind B)).d 0 (0 + 1) u)
    (hxBc : inhomogeneousCochains.d B (0 + 1) xB = 0) :
    (tateCup (k := k) (G := G) A B C φ 0 ((0 + 1 : ℕ) : ℤ)).hom
        (tateH0Class A x ⊗ₜ[k] tateCocycleClass B (0 + 1) xB hxBc)
      = (eqToHom (congrArg (tateCohomology C)
          (by norm_num : (0 + (0 : ℤ)) + 1 = 0 + ((0 + 1 : ℕ) : ℤ)))).hom
          ((TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact C)
              (0 + (0 : ℤ))).hom
            ((eqToHom (show tateCohomology (CFT.Foundations.shiftUp C)
                  (0 + (0 : ℤ))
                = tateCohomology (CFT.Foundations.shiftUpShortComplex C).X₃
                  (0 + (0 : ℤ)) from rfl)).hom
              ((tateCup (k := k) (G := G) A (CFT.Foundations.shiftUp B)
                  (CFT.Foundations.shiftUp C) (shiftUpPairingRight A B C φ) 0 (0 : ℤ)).hom
                (tateH0Class A x ⊗ₜ[k]
                  (CFT.Foundations.tateH0ToTateZero (CFT.Foundations.shiftUp B)).hom
                    ((groupCohomology.π (CFT.Foundations.shiftUp B) 0).hom
                      (groupCohomology.cocyclesMk y' hy')))))) := by
  have hSB := CFT.Foundations.shiftUpShortComplex_shortExact B
  have hSC := CFT.Foundations.shiftUpShortComplex_shortExact C
  let φ'' : A ⊗ (CFT.Foundations.shiftUpShortComplex B).X₃ ⟶
      (CFT.Foundations.shiftUpShortComplex C).X₃ := shiftUpPairingRight A B C φ
  let φ' : A ⊗ (CFT.Foundations.shiftUpShortComplex B).X₁ ⟶
      (CFT.Foundations.shiftUpShortComplex C).X₁ := φ
  -- Second-slot `δ`-compatibility (`delta_right`) at `(p, q) = (0, 0)`.
  have hDR := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
    (indPairingRight A B C φ) φ' φ''
    (by change _ ≫ indPairingRight A B C φ = φ ≫ _
        simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
        MonoidalCategory.id_tensorHom] using shiftUp_ladder_right_f A B C φ)
    (by change indPairingRight A B C φ ≫ _ = _ ≫ shiftUpPairingRight A B C φ
        simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
        MonoidalCategory.id_tensorHom] using (shiftUp_ladder_right_g A B C φ).symm)
    0 (0 : ℤ)
  rw [show ((-1 : k) ^ (0 : ℤ).natAbs) = 1 by norm_num, one_smul] at hDR
  -- Apply `delta_right` to the pure tensor `x̄ ⊗ [y']` (degree-0 second slot).
  have happ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hDR)
    (tateH0Class A x ⊗ₜ[k]
      (CFT.Foundations.tateH0ToTateZero (CFT.Foundations.shiftUpShortComplex B).X₃).hom
        ((groupCohomology.π (CFT.Foundations.shiftUpShortComplex B).X₃ 0).hom
          (groupCohomology.cocyclesMk y' hy')))
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply] at happ
  simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at happ
  -- Rewrite the second-slot connecting map on `[y']` via the degree-0 snake
  -- identity `TateCohomology.δ hSB 0 [y'] = [xB]`.
  rw [show (TateCohomology.δ hSB (0 : ℤ))
        ((CFT.Foundations.tateH0ToTateZero (CFT.Foundations.shiftUpShortComplex B).X₃).hom
          ((groupCohomology.π (CFT.Foundations.shiftUpShortComplex B).X₃ 0).hom
            (groupCohomology.cocyclesMk y' hy')))
      = tateCocycleClass (CFT.Foundations.shiftUpShortComplex B).X₁ (0 + 1) xB hxBc
      from tateδ_tateH0Class hSB y' hy' u hu xB hxB hxBc] at happ
  -- Collapse the residual degree-bridge `eqToHom`s on `Ĥ(G, C)`.
  have key := congrArg
    (fun z => (eqToHom (congrArg (tateCohomology C)
        (show (0 : ℤ) + ((0 : ℤ) + 1) = 0 + ((0 + 1 : ℕ) : ℤ) by norm_num))) z)
    happ.symm
  simp only [← ModuleCat.comp_apply, eqToHom_refl] at key
  exact key

/-! ## Snake-descent representative reduction for an arbitrary `q`-cocycle (`p = 0`)

The step lemma `tateCup_p0_shift_reduction` consumes an *explicit snake descent*
`xB` (with `(shiftUpShortComplex B).f ∘ xB = ∂u`, `u` a lift of a `q`-cocycle
`y'` in `shiftUp B`).  But `tateCup_explicit_p0` is stated for an *arbitrary*
`(q+1)`-cocycle `y` in `B`.  Both sides of `tateCup_explicit_p0` depend only on
the cohomology class `[y]`, so it suffices to replace `y` by a snake-descent
representative of the *same* class.  This block delivers that reduction
(`cup-13-2-3-2`). -/

/-- Every class of `Ĥ^q(S)`, `q ≥ 1`, is the class of an inhomogeneous cocycle: `Ĥ^q ≅ H^q`
is a quotient of the cocycles via the epi `π`. -/
private theorem exists_tateCocycleClass (S : Rep k G) (q : ℕ) [NeZero q]
    (w : tateCohomology S (q : ℤ)) :
    ∃ (y' : (Fin q → G) → S) (hy' : inhomogeneousCochains.d S q y' = 0),
      w = tateCocycleClass S q y' hy' := by
  set e := CFT.Foundations.tateCohomologyIsoGroupCohomology S q with he
  have : Epi (groupCohomology.π S q) := by
    change Epi ((groupCohomology.inhomogeneousCochains S).homologyπ q)
    infer_instance
  obtain ⟨c, hc⟩ :=
    (ModuleCat.epi_iff_surjective (groupCohomology.π S q)).1 inferInstance (e.hom w)
  have hy'0 : inhomogeneousCochains.d S q (groupCohomology.iCocycles S q c) = 0 := by
    have h := (groupCohomology.inhomogeneousCochains S).iCycles_d (i := q) (j := q + 1)
    have h2 := congrArg (fun m : groupCohomology.cocycles S q ⟶ _ => m.hom c) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, CochainComplex.of.d] at h2
    exact h2
  refine ⟨groupCohomology.iCocycles S q c, hy'0, ?_⟩
  have hmk : groupCohomology.cocyclesMk (groupCohomology.iCocycles S q c) hy'0 = c := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles S q)).1 inferInstance
    rw [groupCohomology.iCocycles_mk]
  rw [tateCocycleClass, hmk, hc, he, ModuleCat.inv_hom_apply]

-- Long proof (75 lines), the three questions: (1) necessary? Yes: `δ`-preimage of the class, a
-- cocycle representative (`exists_tateCocycleClass`, extracted in this pass), a cochain lift `u`,
-- its snake descent `xB`, the cocycle check of `xB` through injectivity of `f`, and the class
-- identity `tateδ_tateCocycleClass`. 103 → 75 lines. (2) lemma to extract? Done
-- (`exists_tateCocycleClass`; the opening uses `exists_tateδ_shiftUp_preimage`). (3) suboptimal or
-- circular? No.
-- `hy'`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **Snake-descent representative of a `(q+1)`-cocycle** (blueprint
`cup:tate-explicit`, `p = 0` branch, Prop. 2.14).

For `q ≥ 1` and an inhomogeneous `(q+1)`-cocycle `y ∈ Z^{q+1}(G, B)`, produce a
`q`-cocycle `y' ∈ Zᵍ(G, shiftUp B)`, a cochain lift `u : Gᵍ → ind B` of `y'`
along `(shiftUpShortComplex B).g`, and the snake-descent `(q+1)`-cocycle
`xB ∈ Z^{q+1}(G, B)` with `(shiftUpShortComplex B).f ∘ xB = ∂u`, such that `xB`
is cohomologous to `y` (equal Tate/cohomology classes).

Route: the dimension-shift connecting map `TateCohomology.δ (shiftUpShortComplex_shortExact
B) q` is an isomorphism (middle term `ind B` Tate-acyclic,
`isIso_tateδ_of_acyclic_middle` + `isZero_tateCohomology_ind_full`), so
`[y] = TateCohomology.δ [w]` for some `w ∈ Ĥᵍ(G, shiftUp B)`; pick a cocycle representative
`y'` (`exists_tateCocycleClass`), a cochain lift `u` (epi of
`(shiftUpShortComplex B).g` at the cochain level) and the snake descent `xB`
(exactness + mono of `f`); then `tateδ_tateCocycleClass` gives
`[xB] = TateCohomology.δ [y'] = [y]`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = 0, snake-descent representative
theorem tateCup_p0_snake_representative (B : Rep k G) (q : ℕ) [NeZero q]
    (y : (Fin (q + 1) → G) → B) (hy : inhomogeneousCochains.d B (q + 1) y = 0) :
    ∃ (y' : (Fin q → G) → CFT.Foundations.shiftUp B)
      (hy' : inhomogeneousCochains.d (CFT.Foundations.shiftUp B) q y' = 0)
      (u : (Fin q → G) → CFT.Foundations.ind B)
      (_hu : (groupCohomology.cochainsMap (MonoidHom.id G)
              (CFT.Foundations.shiftUpShortComplex B).g).f q u = y')
      (xB : (Fin (q + 1) → G) → B)
      (_hxB : (CFT.Foundations.shiftUpShortComplex B).f.hom ∘ xB
              = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind B)).d q (q + 1) u)
      (hxBc : inhomogeneousCochains.d B (q + 1) xB = 0),
      tateCocycleClass B (q + 1) y hy = tateCocycleClass B (q + 1) xB hxBc := by
  classical
  have hSB := CFT.Foundations.shiftUpShortComplex_shortExact B
  -- Degree bridge `↑(q+1) = ↑q + 1`.
  have hcast : tateCohomology B ((q : ℤ) + 1)
      = tateCohomology B ((q + 1 : ℕ) : ℤ) :=
    congrArg (tateCohomology B) (by push_cast; ring)
  -- `TateCohomology.δ` is epi, so `[y]` is a `TateCohomology.δ`-image `TateCohomology.δ [w]`.
  obtain ⟨w, hw⟩ :
      ∃ w, (TateCohomology.δ hSB (q : ℤ)).hom w
        = (eqToHom hcast.symm).hom (tateCocycleClass B (q + 1) y hy) :=
    exists_tateδ_shiftUp_preimage B q _
  -- A cocycle representative `y'` of `w` (`Ĥ^q ≅ H^q` is a quotient of the cocycles, `q ≥ 1`).
  obtain ⟨y', hy', hyrep⟩ := exists_tateCocycleClass (CFT.Foundations.shiftUp B) q w
  -- Cochain lift `u` of `y'` along the epi `g`.
  have hgsurj : Function.Surjective (CFT.Foundations.shiftUpShortComplex B).g.hom :=
    (Rep.epi_iff_surjective _).1 hSB.epi_g
  obtain ⟨u, hu0⟩ := hgsurj.comp_left (α := Fin q → G) y'
  beta_reduce at hu0
  have hu : (groupCohomology.cochainsMap (MonoidHom.id G)
        (CFT.Foundations.shiftUpShortComplex B).g).f q u = y' := by
    rw [groupCohomology.cochainsMap_id_f_apply]; exact hu0
  -- The snake coboundary `∂u`, computed in `X₂ = Ind_G B`.
  set du := (groupCohomology.inhomogeneousCochains
      (CFT.Foundations.shiftUpShortComplex B).X₂).d q (q + 1) u with hdu
  -- `g ∘ ∂u = ∂(g ∘ u) = ∂ y' = 0`.
  have hgdu : (CFT.Foundations.shiftUpShortComplex B).g.hom ∘ du = 0 := by
    rw [hdu, ← CFT.Foundations.d_comp_cochain
      (CFT.Foundations.shiftUpShortComplex B).g (n := q) u, hu0,
      groupCohomology.inhomogeneousCochains.d_def]
    exact hy'
  -- Snake descent `xB` with `f ∘ xB = ∂u` (exactness of the SES, `f` mono).
  obtain ⟨xB, hxB⟩ : ∃ xB : (Fin (q + 1) → G) → (CFT.Foundations.shiftUpShortComplex B).X₁,
      (CFT.Foundations.shiftUpShortComplex B).f.hom ∘ xB = du := by
    have hE := CFT.Foundations.shortExact_function_exact hSB
    choose xB hxB using fun c => (hE (du c)).1 (congr_fun hgdu c)
    exact ⟨xB, funext hxB⟩
  have hfinj : Function.Injective (CFT.Foundations.shiftUpShortComplex B).f.hom :=
    (Rep.mono_iff_injective _).1 hSB.mono_f
  -- `xB` is a cocycle: `f ∘ ∂xB = ∂(f ∘ xB) = ∂∂u = 0`, and `f` is injective.
  have hxBc : inhomogeneousCochains.d B (q + 1) xB = 0 := by
    have hdc := CFT.Foundations.d_comp_cochain
      (CFT.Foundations.shiftUpShortComplex B).f (n := q + 1) xB
    rw [hxB, hdu] at hdc
    have hdd : (groupCohomology.inhomogeneousCochains
          (CFT.Foundations.shiftUpShortComplex B).X₂).d (q + 1) (q + 1 + 1)
        ((groupCohomology.inhomogeneousCochains
          (CFT.Foundations.shiftUpShortComplex B).X₂).d q (q + 1) u) = 0 := by
      have := congr($((groupCohomology.inhomogeneousCochains
        (CFT.Foundations.shiftUpShortComplex B).X₂).d_comp_d q (q + 1) (q + 1 + 1)) u)
      simpa [ModuleCat.comp_apply] using this
    rw [hdd] at hdc
    have hcomp := hdc.symm
    have hzero : (groupCohomology.inhomogeneousCochains
        (CFT.Foundations.shiftUpShortComplex B).X₁).d (q + 1) (q + 1 + 1) xB = 0 := by
      funext σ
      have hσ : (CFT.Foundations.shiftUpShortComplex B).f.hom
          (((groupCohomology.inhomogeneousCochains
            (CFT.Foundations.shiftUpShortComplex B).X₁).d (q + 1) (q + 1 + 1) xB) σ)
          = (CFT.Foundations.shiftUpShortComplex B).f.hom 0 := by
        rw [map_zero]; exact congr_fun hcomp σ
      exact hfinj hσ
    rw [← groupCohomology.inhomogeneousCochains.d_def]
    exact hzero
  refine ⟨y', hy', u, hu, xB, hxB, hxBc, ?_⟩
  -- Class equality via `tateδ_tateCocycleClass` and the surjectivity witness `hw`.
  have hδcls := tateδ_tateCocycleClass hSB q y' hy' u hu xB hxB hxBc
  have e1 : (TateCohomology.δ hSB (q : ℤ)).hom
        (tateCocycleClass (CFT.Foundations.shiftUpShortComplex B).X₃ q y' hy')
      = (eqToHom hcast.symm).hom (tateCocycleClass B (q + 1) y hy) := by
    rw [show tateCocycleClass (CFT.Foundations.shiftUpShortComplex B).X₃ q y' hy'
          = w from hyrep.symm]
    exact hw
  apply (ModuleCat.mono_iff_injective (eqToHom hcast.symm)).1 inferInstance
  rw [← e1]
  exact hδcls

-- Long proof (79 lines), the three questions: (1) necessary? Yes: the statement is about the
-- classes of two cochains whose degrees differ by `0 + n` vs `n`; `dcast`, `hπtrans` and
-- `cmk_congr` are the transport lemmas for this cast, `key` the core computation. (2) lemma to
-- extract? The cast lemmas are generic but have no consumer outside this proof. (3) suboptimal or
-- circular? No.
omit [Finite G] in
/-- **Cohomologous cocycles cup to cohomologous cochains** (blueprint
`cup:tate-explicit`, `p = 0` branch, Prop. 2.14).

For an invariant `x ∈ Aᴳ` and two cohomologous `n`-cocycles `y, z ∈ Zⁿ(G, B)`
(`n ≥ 1`, equal classes in `Hⁿ(G, B)`), the explicit `p = 0` cup cochains
`g ↦ φ.hom (cupCochain A B 0 n (fun _ => x) y g)` and the same for `z` are
cohomologous (equal classes in `H^{0+n}(G, C)`).

Route: cupping in the first slot with the invariant `x` is the degreewise fixed
`Rep` morphism `leftCupHom φ x : B ⟶ C` (`pairing_cupCochain_zero`), whose
induced map on `Hⁿ` (`groupCohomology.map (MonoidHom.id G) (leftCupHom φ x)`,
`map_π_cocyclesMk`) sends `[y] = [z]` to the two cup-cochain classes, modulo the
`0 + n = n` degree relabelling and the `Fin (0 + n) ≃ Fin n` reindex
(`eqRec_cochain`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = 0, cup(0,·) is class-functorial
theorem cupCochain_zero_class_congr (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A.ρ.invariants) (n : ℕ) [NeZero n]
    (y z : (Fin n → G) → B)
    (hy : inhomogeneousCochains.d B n y = 0)
    (hz : inhomogeneousCochains.d B n z = 0)
    (hcls : (groupCohomology.π B n).hom (groupCohomology.cocyclesMk y hy)
          = (groupCohomology.π B n).hom (groupCohomology.cocyclesMk z hz)) :
    haveI : NeZero (0 + n) := by rw [Nat.zero_add]; infer_instance
    have hx0 : (inhomogeneousCochains.d A 0).hom (fun _ => (x : A)) = 0 := by
      ext g
      simp [inhomogeneousCochains.d, x.2 (g 0), Pi.zero_apply (M := fun _ => A)]
    have hcocy : inhomogeneousCochains.d C (0 + n)
        (fun g => φ.hom (cupCochain A B 0 n (fun _ => (x : A)) y g)) = 0 :=
      d_cochain_comp_eq_zero φ _ (cupCochain_cocycle A B 0 n (fun _ => (x : A)) y hx0 hy)
    have hcocz : inhomogeneousCochains.d C (0 + n)
        (fun g => φ.hom (cupCochain A B 0 n (fun _ => (x : A)) z g)) = 0 :=
      d_cochain_comp_eq_zero φ _ (cupCochain_cocycle A B 0 n (fun _ => (x : A)) z hx0 hz)
    (groupCohomology.π C (0 + n)).hom
        (groupCohomology.cocyclesMk
          (fun g => φ.hom (cupCochain A B 0 n (fun _ => (x : A)) y g)) hcocy)
      = (groupCohomology.π C (0 + n)).hom
          (groupCohomology.cocyclesMk
            (fun g => φ.hom (cupCochain A B 0 n (fun _ => (x : A)) z g)) hcocz) := by
  -- Reindex bridge: `n = 0 + n`, matching the `Fin.natAdd 0` reindex of
  -- `pairing_cupCochain_zero` with the `Fin.cast` reindex of `eqRec_cochain`.
  have hn0 : n = 0 + n := (Nat.zero_add n).symm
  -- Cupping in the first slot with the invariant `x` is the fixed `Rep` morphism
  -- `leftCupHom φ x : B ⟶ C`, i.e. the explicit `p = 0` cup cochain of `m` is the
  -- pullback (`pull`) of `hn0 ▸ m` along `MonoidHom.id G` and `leftCupHom φ x`.
  have hcochain : ∀ (m : (Fin n → G) → B),
      (fun g : Fin (0 + n) → G => φ.hom (cupCochain A B 0 n (fun _ => (x : A)) m g))
        = pull (MonoidHom.id G) (leftCupHom φ x) (0 + n) (hn0 ▸ m) := by
    intro m
    funext g
    rw [pairing_cupCochain_zero, pull, eqRec_cochain]
    simp only [MonoidHom.id_apply]
    have harg : (fun j => g (Fin.natAdd 0 j)) = (fun i : Fin n => g (Fin.cast hn0 i)) := by
      funext j; congr 1; apply Fin.ext; simp [Fin.natAdd]
    rw [harg]
    rfl
  -- Transport of cocycle membership along a degree equality.
  have dcast : ∀ (m : (Fin n → G) → B), inhomogeneousCochains.d B n m = 0 →
      ∀ (b : ℕ) (h : n = b), inhomogeneousCochains.d B b (h ▸ m) = 0 := by
    intro m hm b h; subst h; exact hm
  -- Transport of `π`-classes along the degree equality `n = 0 + n`.
  have hπtrans : ∀ (b : ℕ) (h : n = b) (m : (Fin n → G) → B)
      (hm : inhomogeneousCochains.d B n m = 0)
      (hm' : inhomogeneousCochains.d B b (h ▸ m) = 0),
      (groupCohomology.π B b).hom (groupCohomology.cocyclesMk (h ▸ m) hm')
        = (eqToHom (congrArg (groupCohomology B) h)).hom
            ((groupCohomology.π B n).hom (groupCohomology.cocyclesMk m hm)) := by
    intro b h; subst h; intro m hm hm'; simp
  -- Congruence for `cocyclesMk` under equality of the underlying cochain.
  have cmk_congr : ∀ {a b : (Fin (0 + n) → G) → C}
      (ha : inhomogeneousCochains.d C (0 + n) a = 0)
      (hb : inhomogeneousCochains.d C (0 + n) b = 0),
      a = b → groupCohomology.cocyclesMk a ha = groupCohomology.cocyclesMk b hb := by
    intro a b ha hb hab; subst hab; rfl
  -- Key: the `p = 0` cup-cochain class of a cocycle `m` is the induced map
  -- `groupCohomology.map (id) (leftCupHom φ x)` applied to the degree-transported
  -- class `[m]`.
  have key : ∀ (m : (Fin n → G) → B) (hm : inhomogeneousCochains.d B n m = 0)
      (hcoc : inhomogeneousCochains.d C (0 + n)
        (fun g => φ.hom (cupCochain A B 0 n (fun _ => (x : A)) m g)) = 0),
      (groupCohomology.π C (0 + n)).hom
          (groupCohomology.cocyclesMk
            (fun g => φ.hom (cupCochain A B 0 n (fun _ => (x : A)) m g)) hcoc)
        = (groupCohomology.map (MonoidHom.id G) (leftCupHom φ x) (0 + n)).hom
            ((eqToHom (congrArg (groupCohomology B) hn0)).hom
              ((groupCohomology.π B n).hom (groupCohomology.cocyclesMk m hm))) := by
    intro m hm hcoc
    have hm'' : inhomogeneousCochains.d B (0 + n) (hn0 ▸ m) = 0 := dcast m hm (0 + n) hn0
    have hd : inhomogeneousCochains.d C (0 + n)
        (pull (MonoidHom.id G) (leftCupHom φ x) (0 + n) (hn0 ▸ m)) = 0 := by
      rw [← hcochain m]; exact hcoc
    have step1 : (groupCohomology.π C (0 + n)).hom
        (groupCohomology.cocyclesMk
          (fun g => φ.hom (cupCochain A B 0 n (fun _ => (x : A)) m g)) hcoc)
          = (groupCohomology.π C (0 + n)).hom
              (groupCohomology.cocyclesMk
                (pull (MonoidHom.id G) (leftCupHom φ x) (0 + n) (hn0 ▸ m)) hd) :=
      congrArg (fun z => (groupCohomology.π C (0 + n)).hom z)
        (cmk_congr hcoc hd (hcochain m))
    rw [step1, ← map_π_cocyclesMk (MonoidHom.id G) (leftCupHom φ x) (0 + n) (hn0 ▸ m) hm'',
      hπtrans (0 + n) hn0 m hm hm'']
  refine (key y hy _).trans (Eq.trans ?_ (key z hz _).symm)
  exact congrArg (fun w => (groupCohomology.map (MonoidHom.id G) (leftCupHom φ x) (0 + n)).hom
      ((eqToHom (congrArg (groupCohomology B) hn0)).hom w)) hcls

-- `hy'`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **Snake-descent representative reduction for `tateCup_explicit_p0`**
(blueprint `cup:tate-explicit`, `p = 0` branch, Prop. 2.14).

For `q ≥ 1`, a pairing `φ : A ⊗ B ⟶ C`, an invariant `x ∈ Aᴳ` and an arbitrary
`(q+1)`-cocycle `y ∈ Z^{q+1}(G, B)`, produce a snake-descent representative
`(y', u, xB)` of the class `[y]` (as in `tateCup_p0_snake_representative`,
compatible with the inputs of `tateCup_p0_shift_reduction`) together with the two
class-equalities letting the caller swap `y` for `xB`:
* `tateCocycleClass B (q+1) y = tateCocycleClass B (q+1) xB` (cohomologous), and
* the explicit `p = 0` cup cochains of `y` and `xB` have equal classes in
  `H^{0+(q+1)}(G, C)`.

This is the arbitrary-cocycle → snake-descent bridge required to feed
`tateCup_p0_shift_reduction` inside the induction `cup-13-2-3-3`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = 0, arbitrary-cocycle snake reduction
theorem tateCup_explicit_p0_snake_reduction (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A.ρ.invariants) (q : ℕ) [NeZero q]
    (y : (Fin (q + 1) → G) → B) (hy : inhomogeneousCochains.d B (q + 1) y = 0) :
    ∃ (y' : (Fin q → G) → CFT.Foundations.shiftUp B)
      (hy' : inhomogeneousCochains.d (CFT.Foundations.shiftUp B) q y' = 0)
      (u : (Fin q → G) → CFT.Foundations.ind B)
      (_hu : (groupCohomology.cochainsMap (MonoidHom.id G)
              (CFT.Foundations.shiftUpShortComplex B).g).f q u = y')
      (xB : (Fin (q + 1) → G) → B)
      (_hxB : (CFT.Foundations.shiftUpShortComplex B).f.hom ∘ xB
              = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind B)).d q (q + 1) u)
      (hxBc : inhomogeneousCochains.d B (q + 1) xB = 0),
      tateCocycleClass B (q + 1) y hy = tateCocycleClass B (q + 1) xB hxBc ∧
      haveI : NeZero (0 + (q + 1)) := by rw [Nat.zero_add]; infer_instance
      have hx0 : (inhomogeneousCochains.d A 0).hom (fun _ => (x : A)) = 0 := by
        ext g
        simp [inhomogeneousCochains.d, x.2 (g 0), Pi.zero_apply (M := fun _ => A)]
      have hcocy : inhomogeneousCochains.d C (0 + (q + 1))
          (fun g => φ.hom (cupCochain A B 0 (q + 1) (fun _ => (x : A)) y g)) = 0 :=
        d_cochain_comp_eq_zero φ _
          (cupCochain_cocycle A B 0 (q + 1) (fun _ => (x : A)) y hx0 hy)
      have hcocxB : inhomogeneousCochains.d C (0 + (q + 1))
          (fun g => φ.hom (cupCochain A B 0 (q + 1) (fun _ => (x : A)) xB g)) = 0 :=
        d_cochain_comp_eq_zero φ _
          (cupCochain_cocycle A B 0 (q + 1) (fun _ => (x : A)) xB hx0 hxBc)
      (groupCohomology.π C (0 + (q + 1))).hom
          (groupCohomology.cocyclesMk
            (fun g => φ.hom (cupCochain A B 0 (q + 1) (fun _ => (x : A)) y g)) hcocy)
        = (groupCohomology.π C (0 + (q + 1))).hom
            (groupCohomology.cocyclesMk
              (fun g => φ.hom (cupCochain A B 0 (q + 1) (fun _ => (x : A)) xB g)) hcocxB) := by
  obtain ⟨y', hy', u, hu, xB, hxB, hxBc, heq1⟩ :=
    tateCup_p0_snake_representative B q y hy
  refine ⟨y', hy', u, hu, xB, hxB, hxBc, heq1, ?_⟩
  -- The Tate-class equality descends to an ordinary `Hⁿ` class equality by
  -- applying the comparison iso `Ĥ ≅ H` and cancelling `iso.hom (iso.inv _)`.
  have hcls : (groupCohomology.π B (q + 1)).hom (groupCohomology.cocyclesMk y hy)
      = (groupCohomology.π B (q + 1)).hom (groupCohomology.cocyclesMk xB hxBc) := by
    have e := congrArg
      (fun z => (CFT.Foundations.tateCohomologyIsoGroupCohomology B (q + 1)).hom.hom z) heq1
    simpa only [tateCocycleClass, ModuleCat.hom_inv_apply] using e
  exact cupCochain_zero_class_congr A B C φ x (q + 1) y xB hy hxBc hcls

/-- **Explicit Tate cup formula, `p > 0` branch** (blueprint `cup:tate-explicit`).

For a finite group `G`, a pairing `φ : A ⊗ B ⟶ C`, and degrees `p ≥ 1`, `q ≥ 1`,
both extremal degrees are ordinary (`Ĥⁿ ≅ Hⁿ`), so the Tate cup agrees with the
ordinary cohomology-level cup product `CFT.Cup.cupH` through the Tate/ordinary
identification `CFT.Foundations.tateCohomologyIsoGroupCohomology` in degrees `p`,
`q`, `p + q`.  Precisely, for `α ∈ Ĥᵖ(G, A)` and `β ∈ Ĥᵍ(G, B)`,
```
tateCup A B C φ p q (α ⊗ β)
  = (Ĥ ≅ H)⁻¹ (φ_* (cupH A B p q ((Ĥ ≅ H) α) ((Ĥ ≅ H) β)))
```
where `φ_* := (groupCohomology.functor k G (p+q)).map φ` is the map on
`H^{p+q}` induced by the pairing `φ`, and the degree bridge
`((p + q : ℕ) : ℤ) = (p : ℤ) + (q : ℤ)` is absorbed by `eqToHom`.

The explicit cochain formula
`(x∪y)(σ₁…σ_{p+q}) = x(σ₁…σ_p) ⊗ σ₁⋯σ_p·y(σ_{p+1}…σ_{p+q})` is exactly the
cochain representative computed by `cupH` (via `CFT.Cup.cupH_π_π` and
`CFT.Cup.cupCochain`), so this statement is the faithful cohomology-level form of
the blueprint's `p > 0` formula.

Do **not** weaken `p ≥ 1` or `q ≥ 1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p > 0 branch
theorem tateCup_explicit_pos (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p q : ℕ) [NeZero p] [NeZero q]
    (α : tateCohomology A (p : ℤ))
    (β : tateCohomology B (q : ℤ)) :
    (tateCup (k := k) (G := G) A B C φ (p : ℤ) (q : ℤ)).hom (α ⊗ₜ[k] β) =
      haveI : NeZero (p + q) :=
        ⟨by simpa using Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne p)) q |>.ne'⟩
      (eqToHom (congrArg (tateCohomology C)
          (by push_cast; ring : ((p + q : ℕ) : ℤ) = (p : ℤ) + (q : ℤ)))).hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology C (p + q)).inv.hom
          (((groupCohomology.functor k G (p + q)).map φ).hom
            (cupH A B p q
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology A p).hom.hom α)
              ((CFT.Foundations.tateCohomologyIsoGroupCohomology B q).hom.hom β)))) := by
  -- The base case `(1,1)` gives `TateCupExplicitPosStar 1 1`.
  have base : TateCupExplicitPosStar (k := k) (G := G) 1 1 := by
    intro A B C φ α β
    exact tateCup_explicit_pos_base A B C φ α β
  -- Double induction (phrased on `p+1`, `q+1` so `NeZero` synthesizes): peel `q`
  -- down to `1` (right step), then `p` down to `1` (left step).
  have key : ∀ p q : ℕ, TateCupExplicitPosStar (k := k) (G := G) (p + 1) (q + 1) := by
    intro p
    induction p with
    | zero =>
      intro q
      induction q with
      | zero => exact base
      | succ q ih => exact tateCup_explicit_pos_step_right 1 (q + 1) ih
    | succ p ihp =>
      intro q
      exact tateCup_explicit_pos_step_left (p + 1) (q + 1) (ihp q)
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  exact key p' q' A B C φ α β

-- Long proof (148 lines), the three questions: (1) necessary? Mostly: the `suffices key` restates
-- the whole statement at `q = m + 1` for every coefficient module (27 lines) because the statement
-- carries `[NeZero q]` and an in-term `have hcocycle`, so Nat induction needs that generalised
-- form; the `succ` case is one cast chase through `tateδ_comp_isoGroupCohomology` and the snake
-- identity `cupCochain_snake_descent_right`. (2) lemma to extract? Attempted: the `succ` endgame as
-- a lemma, but its goal contains the statement's in-term cocycle proofs (`hcocycle`, `hz`, `hxc`)
-- and degree casts, so the lemma would restate them; the reusable steps are already lemmas
-- (`tateCup_explicit_p0_snake_reduction`, `tateCup_p0_shift_reduction`,
-- `d_const_invariant_eq_zero`). Intrinsic length, justified here. (3) suboptimal or circular? No:
-- the induction hypothesis is used once, at the shifted modules.
/-- **Explicit Tate cup formula, `p = 0` branch** (blueprint `cup:tate-explicit`).

For a finite group `G`, a pairing `φ : A ⊗ B ⟶ C`, an invariant `x ∈ Aᴳ`
representing `x̄ ∈ Ĥ⁰(G, A)`, and an inhomogeneous `q`-cocycle `y ∈ Zᵍ(G, B)`
(`q ≥ 1`) representing `ȳ ∈ Hᵍ(G, B)`, the Tate cup `tateCup A B C φ 0 q` applied
to `x̄ ⊗ ȳ` equals the Tate class (in degree `q ≥ 1`, via
`tateCohomologyIsoGroupCohomology`) of the explicit inhomogeneous cochain
`(x ∪ y)(σ₁,…,σ_q) = φ(x ⊗ y(σ₁,…,σ_q))`, i.e. `cupCochain A B 0 q` (the `p = 0`
specialization) composed with `φ.hom`.

The explicit cochain `n ↦ φ.hom (cupCochain A B 0 q (fun _ => x) y n)` is a
`(0 + q)`-cocycle; its cocycle-ness is *part of the assertion* (established
inside the statement via `have hcocycle : … = 0`, discharged with the rest in
`cup-13`) rather than an added premise — the theorem is stated unconditionally,
with no auxiliary hypotheses beyond `hy` (which defines `ȳ`) and `q ≥ 1`. The
degree bridge `(0 : ℤ) + q = ↑(0 + q)` is absorbed by `eqToHom`.

Do **not** weaken `q ≥ 1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = 0 branch
theorem tateCup_explicit_p0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A.ρ.invariants) (q : ℕ) [NeZero q]
    (y : (Fin q → G) → B) (hy : inhomogeneousCochains.d B q y = 0) :
    (tateCup (k := k) (G := G) A B C φ 0 (q : ℤ)).hom
        (tateH0Class A x ⊗ₜ[k] tateCocycleClass B q y hy) =
      haveI : NeZero (0 + q) := by rw [Nat.zero_add]; infer_instance
      have hcocycle : inhomogeneousCochains.d C (0 + q)
          (fun g => φ.hom (cupCochain A B 0 q (fun _ => (x : A)) y g)) = 0 := by
        -- The constant `0`-cochain `fun _ => x` attached to the invariant `x` is a
        -- `0`-cocycle (`d₀` vanishes because `A.ρ (g 0) x = x`).
        have hx0 : (inhomogeneousCochains.d A 0).hom (fun _ => (x : A)) = 0 := by
          ext g
          simp [inhomogeneousCochains.d, x.2 (g 0), Pi.zero_apply (M := fun _ => A)]
        -- Cupping two cocycles yields a cocycle (`cupCochain_cocycle`), and
        -- post-composition by the pairing `φ` preserves the cocycle condition
        -- (`d_cochain_comp_eq_zero`, the chain-map property of `φ`).
        have hcup := cupCochain_cocycle A B 0 q (fun _ => (x : A)) y hx0 hy
        exact d_cochain_comp_eq_zero φ (cupCochain A B 0 q (fun _ => (x : A)) y) hcup
      (eqToHom (congrArg (tateCohomology C)
          (by push_cast; ring : ((0 + q : ℕ) : ℤ) = ((0 : ℤ) + (q : ℤ))))).hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology C (0 + q)).inv.hom
          ((groupCohomology.π C (0 + q)).hom
            (groupCohomology.cocyclesMk
              (fun g => φ.hom (cupCochain A B 0 q (fun _ => (x : A)) y g))
              hcocycle))) := by
  -- Strong induction on `q ≥ 1`, generalized over all data so the induction
  -- hypothesis applies to the shifted modules `shiftUp B` / `shiftUp C`.
  suffices key : ∀ (m : ℕ) (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (x : A.ρ.invariants)
      (y : (Fin (m + 1) → G) → B) (hy : inhomogeneousCochains.d B (m + 1) y = 0),
      (tateCup (k := k) (G := G) A B C φ 0 ((m + 1 : ℕ) : ℤ)).hom
          (tateH0Class A x ⊗ₜ[k] tateCocycleClass B (m + 1) y hy) =
        haveI : NeZero (0 + (m + 1)) := by rw [Nat.zero_add]; infer_instance
        have hcocycle : inhomogeneousCochains.d C (0 + (m + 1))
            (fun g => φ.hom (cupCochain A B 0 (m + 1) (fun _ => (x : A)) y g)) = 0 := by
          have hx0 := d_const_invariant_eq_zero A x
          exact d_cochain_comp_eq_zero φ (cupCochain A B 0 (m + 1) (fun _ => (x : A)) y)
            (cupCochain_cocycle A B 0 (m + 1) (fun _ => (x : A)) y hx0 hy)
        (eqToHom (congrArg (tateCohomology C)
            (by push_cast; ring : ((0 + (m + 1) : ℕ) : ℤ) = ((0 : ℤ) + ((m + 1 : ℕ) : ℤ))))).hom
          ((CFT.Foundations.tateCohomologyIsoGroupCohomology C (0 + (m + 1))).inv.hom
            ((groupCohomology.π C (0 + (m + 1))).hom
              (groupCohomology.cocyclesMk
                (fun g => φ.hom (cupCochain A B 0 (m + 1) (fun _ => (x : A)) y g))
                hcocycle))) by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
    exact key n A B C φ x y hy
  clear hy y x φ A B C
  intro m
  induction m with
  | zero =>
    intro A B C φ x y hy
    exact tateCup_explicit_p0_base_q1 A B C φ x y hy
  | succ n ih =>
    intro A B C φ x y hy
    obtain ⟨y', hy', u, hu, xB, hxB, hxBc, heq1, heq2⟩ :=
      tateCup_explicit_p0_snake_reduction A B C φ x (n + 1) y hy
    rw [heq1]
    refine Eq.trans ?_ (congrArg (fun z => (eqToHom (congrArg (tateCohomology C)
        (show ((0 + (n + 1 + 1) : ℕ) : ℤ) = ((0 : ℤ) + ((n + 1 + 1 : ℕ) : ℤ)) by
          push_cast; ring))).hom
      ((CFT.Foundations.tateCohomologyIsoGroupCohomology C (0 + (n + 1 + 1))).inv.hom z)) heq2.symm)
    rw [tateCup_p0_shift_reduction A B C φ x (n + 1) y' hy' u hu xB hxB hxBc]
    rw [ih A (CFT.Foundations.shiftUp B) (CFT.Foundations.shiftUp C)
      (shiftUpPairingRight A B C φ) x y' hy']
    -- Remaining goal (both sides now on the snake-descent representative `xB`):
    --   `eqToHom (TateCohomology.δ (shiftUpShortComplex_shortExact C) (0+↑(n+1))
    --       (eqToHom (eqToHom (tateCocycleClass (shiftUp C) (0+(n+1)) (shifted cup)))))
    --     = eqToHom (tateCocycleClass C (0+(n+1+1)) (φ ∘ cup xB))`.
    -- This is the `TateCohomology.δ ↔ groupCohomology.δ` identification of the shifted cup class
    -- with the `φ`-side cup class, via `cupCochain_snake_descent_right` and
    -- `tateδ_comp_isoGroupCohomology`, modulo collapsing the degree-bridge `eqToHom`s.
    -- Endgame: `TateCohomology.δ` of the shifted explicit-cup class equals the `φ`-side class.
    have : NeZero (0 + (n + 1)) := by rw [Nat.zero_add]; infer_instance
    have : NeZero (0 + (n + 1 + 1)) := ⟨by omega⟩
    have hSC := CFT.Foundations.shiftUpShortComplex_shortExact C
    have hx0 := d_const_invariant_eq_zero A x
    -- Cocycle proofs for the two representative cochains.
    have hz : inhomogeneousCochains.d (CFT.Foundations.shiftUp C) (0 + (n + 1))
        (fun g => (shiftUpPairingRight A B C φ).hom
          (cupCochain A (CFT.Foundations.shiftUp B) 0 (n + 1) (fun _ => (x : A)) y' g)) = 0 :=
      d_cochain_comp_eq_zero (shiftUpPairingRight A B C φ) _
        (cupCochain_cocycle A (CFT.Foundations.shiftUp B) 0 (n + 1) (fun _ => (x : A)) y' hx0 hy')
    have hxc : inhomogeneousCochains.d C (0 + (n + 1 + 1))
        (fun g => φ.hom (cupCochain A B 0 (n + 1 + 1) (fun _ => (x : A)) xB g)) = 0 :=
      d_cochain_comp_eq_zero φ _
        (cupCochain_cocycle A B 0 (n + 1 + 1) (fun _ => (x : A)) xB hx0 hxBc)
    have hsnake := cupCochain_snake_descent_right A B C φ x (n + 1) y' hy' u hu xB hxB hxBc
    -- Comparison square applied to the shifted-cup Tate class.
    have hcomp := CFT.Foundations.tateδ_comp_isoGroupCohomology hSC (0 + (n + 1))
    have happ := congrArg
      (fun m : tateCohomology (CFT.Foundations.shiftUpShortComplex C).X₃
          ((0 + (n + 1) : ℕ) : ℤ) ⟶ _ =>
        m.hom (tateCocycleClass (CFT.Foundations.shiftUp C) (0 + (n + 1))
          (fun g => (shiftUpPairingRight A B C φ).hom
            (cupCochain A (CFT.Foundations.shiftUp B) 0 (n + 1) (fun _ => (x : A)) y' g)) hz)) hcomp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
    -- Cheap object bridge: rephrase the `X₃`-typed iso of `happ` through `shiftUp C`
    -- so no expensive `X₃ ≡ shiftUp C` defeq on the big `tateCocycleClass` term is forced.
    rw [show CFT.Foundations.tateCohomologyIsoGroupCohomology
            (CFT.Foundations.shiftUpShortComplex C).X₃ (0 + (n + 1))
          = CFT.Foundations.tateCohomologyIsoGroupCohomology
            (CFT.Foundations.shiftUp C) (0 + (n + 1)) from rfl] at happ
    -- Collapse `iso.hom (iso.inv (π …))` to `π (cocyclesMk …)`, then apply the snake
    -- computation to turn the ordinary connecting map into the `φ`-side class.
    unfold tateCocycleClass at happ
    rw [ModuleCat.hom_inv_apply] at happ
    rw [show (groupCohomology.δ hSC (0 + (n + 1)) (0 + (n + 1) + 1) rfl).hom
            ((groupCohomology.π (CFT.Foundations.shiftUp C) (0 + (n + 1))).hom
              (groupCohomology.cocyclesMk (fun g => (shiftUpPairingRight A B C φ).hom
                (cupCochain A (CFT.Foundations.shiftUp B) 0 (n + 1) (fun _ => (x : A)) y' g)) hz))
          = (groupCohomology.π C (0 + (n + 1 + 1))).hom
              (groupCohomology.cocyclesMk (fun g => φ.hom
                (cupCochain A B 0 (n + 1 + 1) (fun _ => (x : A)) xB g)) hxc)
        from hsnake] at happ
    -- `happ : π C [ccup] = iso.hom (eqToHom (TateCohomology.δ (iso.inv (π [scup]))))`.
    -- Feed `happ` into the goal's `φ`-side class and cancel `iso.inv (iso.hom _)`.
    rw [happ]
    rw [show CFT.Foundations.tateCohomologyIsoGroupCohomology C (0 + (n + 1 + 1))
          = CFT.Foundations.tateCohomologyIsoGroupCohomology
            (CFT.Foundations.shiftUpShortComplex C).X₁ (0 + (n + 1) + 1) from rfl]
    rw [ModuleCat.inv_hom_apply]
    -- Move the two inner degree/object `eqToHom`s across `TateCohomology.δ` on the left, so both
    -- sides read `eqToHom (TateCohomology.δ hSC ↑(0+(n+1)) (iso.inv (π [scup])))`.
    -- `htδ` is phrased through `(shiftUpShortComplex C).X₃` (the *domain* of `TateCohomology.δ`),
    -- not `shiftUp C`, so that after merging the two inner `eqToHom`s (a degree bridge
    -- on `shiftUp C` followed by the `shiftUp C ≡ X₃` object bridge) the resulting
    -- single `eqToHom` matches `congrArg (tateCohomology X₃) hd` up to the (defeq,
    -- proof-irrelevant) domain object.
    have htδ : ∀ (d : ℤ) (hd : ((0 + (n + 1) : ℕ) : ℤ) = d)
        (t : tateCohomology (CFT.Foundations.shiftUp C) ((0 + (n + 1) : ℕ) : ℤ)),
        (TateCohomology.δ hSC d).hom
            ((eqToHom (by subst hd; rfl :
                tateCohomology (CFT.Foundations.shiftUp C) ((0 + (n + 1) : ℕ) : ℤ)
              = tateCohomology (CFT.Foundations.shiftUpShortComplex C).X₃ d)).hom t)
          = (eqToHom (congrArg (tateCohomology
              (CFT.Foundations.shiftUpShortComplex C).X₁) (by omega))).hom
              ((TateCohomology.δ hSC ((0 + (n + 1) : ℕ) : ℤ)).hom t) := by
      intro d hd t; subst hd; rfl
    -- Merge the inner object/degree `eqToHom`s of the left side into one, then transport
    -- it across `TateCohomology.δ`, so both sides read a single `eqToHom` around
    -- `TateCohomology.δ hSC ↑(0+(n+1)) (iso.inv (π [scup]))`.
    rw [← ModuleCat.comp_apply
        (f := eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftUp C))
          (by push_cast; ring : ((0 + (n + 1) : ℕ) : ℤ) = (0 : ℤ) + ((n + 1 : ℕ) : ℤ))))
        (g := eqToHom (show tateCohomology (CFT.Foundations.shiftUp C)
              ((0 : ℤ) + ((n + 1 : ℕ) : ℤ))
            = tateCohomology (CFT.Foundations.shiftUpShortComplex C).X₃
              ((0 : ℤ) + ((n + 1 : ℕ) : ℤ)) from rfl)),
      eqToHom_trans]
    rw [htδ ((0 : ℤ) + ((n + 1 : ℕ) : ℤ))
      (by push_cast; ring : ((0 + (n + 1) : ℕ) : ℤ) = (0 : ℤ) + ((n + 1 : ℕ) : ℤ))
      ((CFT.Foundations.tateCohomologyIsoGroupCohomology (CFT.Foundations.shiftUp C)
            (0 + (n + 1))).inv.hom
        ((groupCohomology.π (CFT.Foundations.shiftUp C) (0 + (n + 1))).hom
          (groupCohomology.cocyclesMk (fun g => (shiftUpPairingRight A B C φ).hom
            (cupCochain A (CFT.Foundations.shiftUp B) 0 (n + 1) (fun _ => (x : A)) y' g)) hz)))]

/-! ## Element-level formulas for the `p = -1` shiftDown transport (`cup-13-3-2-2-1`)

Reusable element-level helpers feeding the deliverable (b) transport of
`cup-13-3-2-2` (blueprint `cup:tate-explicit`, Prop. 2.14, `p = -1` branch).
Two independent facts about the first-slot dimension-shift data:

* the explicit `Ind_G A`-image of the `negSeamPullback` element produced at the
  seam by `tateδ_tateNegOneClass` (deliverable (a));
* the on-elements action of the shifted-target pairing `shiftDownPairingLeft`.
-/

open CFT.Foundations CategoryTheory.Limits

/-- **On-elements action of `indPairingLeft`.** For `x : G → A` and `b : B`, the
induced middle pairing sends `x ⊗ b` to the function `τ ↦ φ(x τ ⊗ b)`.  This is
the element-level unfolding of `indPairingLeft = indTensorFirstIso.hom ≫ indMap φ`
via `indTensorFirstIso_hom_apply` and `indMap_hom_apply`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); cup:tate-explicit (Prop. 2.14, p = -1)
theorem indPairingLeft_hom_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : G → A) (b : B) (τ : G) :
    ((indPairingLeft A B C φ).hom (x ⊗ₜ[k] b)) τ = φ.hom (x τ ⊗ₜ[k] b) := by
  rw [indPairingLeft, Rep.hom_comp]
  rw [Representation.IntertwiningMap.comp_apply, indMap_hom_apply,
    indTensorFirstIso_hom_apply]

/-- **On-elements action of `shiftDownPairingLeft`** (deliverable (2) of
`cup-13-3-2-2-1`).  Postcomposing the shifted-target pairing
`shiftDownPairingLeft A B C φ : shiftDown A ⊗ B ⟶ shiftDown C` with the kernel
inclusion `kernel.ι (normHom C)` and evaluating at `τ ∈ G`, the value on a pure
tensor `w ⊗ b` (with `w : shiftDown A`, `b : B`) is
`φ((kernel.ι (normHom A)) w τ ⊗ b)`.  This is the on-elements corollary of the
injection ladder square `shiftDown_ladder_left_f`, combined with
`indPairingLeft_hom_apply`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); cup:tate-explicit (Prop. 2.14, p = -1)
theorem shiftDownPairingLeft_kernelι_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (w : shiftDown A) (b : B) (τ : G) :
    ((kernel.ι (normHom C)).hom ((shiftDownPairingLeft A B C φ).hom (w ⊗ₜ[k] b))) τ
      = φ.hom (((kernel.ι (normHom A)).hom w) τ ⊗ₜ[k] b) := by
  have e := congrArg (fun m : shiftDown A ⊗ B ⟶ ind C => (Rep.Hom.hom m) (w ⊗ₜ[k] b) τ)
    (shiftDown_ladder_left_f A B C φ)
  -- `Rep.hom_comp` and whiskerRight are `rfl`, so we can transcribe `e` into the
  -- fully-applied `indPairingLeft` form definitionally.
  have step1 : ((kernel.ι (normHom C)).hom ((shiftDownPairingLeft A B C φ).hom (w ⊗ₜ[k] b))) τ
      = (indPairingLeft A B C φ).hom (((kernel.ι (normHom A)).hom w) ⊗ₜ[k] b) τ := e
  rw [step1, indPairingLeft_hom_apply]

/-- **Function-level form of the shifted cup `0`-cochain (S1 of
`cup-13-5-2-3-2-2`).**  For `A B C : Rep k G`, `φ : A ⊗ B ⟶ C`,
`φ' = shiftDownPairingLeft A B C φ`, a first-slot seam element `r : shiftDown A`
and a `1`-cochain `y : (Fin 1 → G) → B`, the shifted `p = -1` cup `0`-cochain
`b = tateNegOneCupCochain (shiftDown A) B (shiftDown C) φ' 0 r y (fun _ => 1)`
pushed through the mono `kernel.ι (normHom C)` and evaluated at `τ' : G` is
```
Σ_{τ:G} φ.hom ((kernel.ι (normHom A)) ((shiftDown A).ρ τ r) τ' ⊗ B.ρ τ (y (fun _ => τ⁻¹))).
```
Pure unfold: `tateNegOneCupCochain_apply`, the `Fin.cons τ⁻¹ (σ : Fin 0 → G) =
fun _ => τ⁻¹` reduction, and `shiftDownPairingLeft_kernelι_apply`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch); (-2,1) target seam
theorem kernelι_shiftDown_tateNegOneCupCochain_apply (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (r : CFT.Foundations.shiftDown A) (y : (Fin 1 → G) → B)
    (τ' : G) :
    ((kernel.ι (normHom C)).hom
        (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
          (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0 r y
          (fun _ => 1))) τ'
      = ∑ τ : G, φ.hom
          (((kernel.ι (normHom A)).hom ((CFT.Foundations.shiftDown A).ρ τ r)) τ'
            ⊗ₜ[k] B.ρ τ (y (fun _ => τ⁻¹))) := by
  have key : (kernel.ι (normHom C)).hom
      (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) 0 r y (fun _ => 1))
      = ∑ τ : G, (kernel.ι (normHom C)).hom
          ((shiftDownPairingLeft A B C φ).hom
            ((CFT.Foundations.shiftDown A).ρ τ r
              ⊗ₜ[k] B.ρ τ (y (Fin.cons τ⁻¹ (fun _ => 1))))) := by
    rw [tateNegOneCupCochain_apply]; exact map_sum _ _ _
  rw [key]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hcons : (Fin.cons τ⁻¹ (fun _ => (1 : G)) : Fin 1 → G) = fun _ => τ⁻¹ := by
    funext i; fin_cases i; rfl
  rw [hcons, shiftDownPairingLeft_kernelι_apply]

/-- **General-`m`, general-face form of `kernelι_shiftDown_tateNegOneCupCochain_apply`.**
Same kernel-image unfold as the `m = 0`, face-`(fun _ => 1)` instance, but keeping
the general first-slot degree `m` and an arbitrary face `g : Fin m → G`: the seam
cup cochain `tateNegOneCupCochain (shiftDown A) B (shiftDown C)
(shiftDownPairingLeft …) m r y g` pushed through the mono `kernel.ι (normHom C)`
and evaluated at `τ' : G` is
`∑_{τ:G} φ.hom ((kernel.ι (normHom A)) ((shiftDown A).ρ τ r) τ' ⊗ B.ρ τ (y (Fin.cons τ⁻¹ g)))`.
Pure unfold (`tateNegOneCupCochain_apply`, `map_sum`, `Finset.sum_apply`,
`shiftDownPairingLeft_kernelι_apply`); the `m = 0` face-`1` lemma is the special
case after the `Fin.cons τ⁻¹ (fun _ => 1) = fun _ => τ⁻¹` collapse. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch); (p ≤ -2) target seam, n = 1
theorem kernelι_shiftDown_tateNegOneCupCochain_face_apply (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (m : ℕ) (r : CFT.Foundations.shiftDown A)
    (y : (Fin (m + 1) → G) → B) (g : Fin m → G) (τ' : G) :
    ((kernel.ι (normHom C)).hom
        (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
          (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) m r y g)) τ'
      = ∑ τ : G, φ.hom
          (((kernel.ι (normHom A)).hom ((CFT.Foundations.shiftDown A).ρ τ r)) τ'
            ⊗ₜ[k] B.ρ τ (y (Fin.cons τ⁻¹ g))) := by
  have key : (kernel.ι (normHom C)).hom
      (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) m r y g)
      = ∑ τ : G, (kernel.ι (normHom C)).hom
          ((shiftDownPairingLeft A B C φ).hom
            ((CFT.Foundations.shiftDown A).ρ τ r
              ⊗ₜ[k] B.ρ τ (y (Fin.cons τ⁻¹ g)))) := by
    rw [tateNegOneCupCochain_apply]; exact map_sum _ _ _
  rw [key]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [shiftDownPairingLeft_kernelι_apply]

/-- **Explicit `Ind_G A`-image of the negative-seam pullback** (deliverable (1)
of `cup-13-3-2-2-1`).  For the first-slot dimension-shift sequence
`SA = shiftDownShortComplex A` (`SA.f = kernel.ι (normHom A)`, `SA.X₂ = Ind_G A`),
the `G`-invariant element `negSeamPullback (shiftDownShortComplex_shortExact A) ā`
produced at the seam has explicit image in `Ind_G A` given by `N_G` of the chosen
lift `negSeamLift … ā.1` of the coinvariant class.  This is the specialization of
`negSeamPullback_spec` to `SA`, using that `SA.f = kernel.ι (normHom A)` and
`negSeamNorm hS ā.1 = (Ind_G A).ρ.norm (lift)`. -/
-- blueprint.tex foundations:dim-shift; cup:tate-explicit (Prop. 2.14, p = -1)
theorem kernelι_negSeamPullback_shiftDown (A : Rep k G)
    (ā : LinearMap.ker (normCoinvariantsToInvariants A).hom) :
    (kernel.ι (normHom A)).hom
        (negSeamPullback (shiftDownShortComplex_shortExact A) ā)
      = (ind A).ρ.norm (negSeamLift (shiftDownShortComplex_shortExact A) ā.1) :=
  negSeamPullback_spec (shiftDownShortComplex_shortExact A) ā

/-- **Pointwise form of `kernelι_negSeamPullback_shiftDown`.** The `Ind_G A`-image
of the negative-seam pullback, evaluated at `τ ∈ G`, is
`Σ_{σ ∈ G} A.ρ σ (c (σ⁻¹ τ))` where `c = negSeamLift … ā.1` is the chosen lift
of the coinvariant class through `Ind_G A ↠ A`.  This is the concrete `G → A`
function fed to `shiftDownPairingLeft_kernelι_apply` downstream. -/
-- blueprint.tex foundations:dim-shift; cup:tate-explicit (Prop. 2.14, p = -1)
theorem kernelι_negSeamPullback_shiftDown_apply (A : Rep k G)
    (ā : LinearMap.ker (normCoinvariantsToInvariants A).hom) (τ : G) :
    ((kernel.ι (normHom A)).hom
        (negSeamPullback (shiftDownShortComplex_shortExact A) ā)) τ
      = ∑ σ : G, A.ρ σ
          (negSeamLift (shiftDownShortComplex_shortExact A) ā.1 (σ⁻¹ * τ)) := by
  rw [kernelι_negSeamPullback_shiftDown, Representation.norm, LinearMap.sum_apply]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun σ _ =>
    ind_ρ_apply A σ τ (negSeamLift (shiftDownShortComplex_shortExact A) ā.1)

/-- **`(-2,1)`-seam negative-seam pullback, function form (deliverable of
`cup-13-5-2-3-2-2-2`).**  With `E = tateNegTwoQ1CupElement A B C φ x y` the
contraction element and `hEker = tateNegTwoQ1CupElement_mem_kerNorm …` its
norm-kernel membership, the seam pullback
`a := negSeamPullback hSC ⟨mk E, hEker⟩` (for `hSC = shiftDownShortComplex_shortExact C`)
has, through the mono `kernel.ι (normHom C)`, the pointwise value at `τ' : G`
`Σ_{σ:G} C.ρ σ (negSeamLift hSC (mk E) (σ⁻¹ τ'))`.  This is the specialization of
`kernelι_negSeamPullback_shiftDown_apply` to the `C`-slot with the coinvariant
class `mk E` of the `(-2,1)` cup element. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1);
-- foundations:dim-shift
theorem kernelι_negSeamPullback_tateNegTwoQ1CupElement (A B C : Rep k G)
    [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) (τ' : G) :
    ((kernel.ι (normHom C)).hom
        (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
          ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
            LinearMap.mem_ker.2
              (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩)) τ'
      = ∑ σ : G, C.ρ σ
          (CFT.Foundations.negSeamLift (shiftDownShortComplex_shortExact C)
            (((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y))
            (σ⁻¹ * τ')) :=
  kernelι_negSeamPullback_shiftDown_apply C
    ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
      LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩ τ'

/-- **`G`-invariance of the `(-2,1)`-seam negative-seam pullback element.**  The
seam pullback `a := negSeamPullback hSC ⟨mk E, hEker⟩` at the `(-2,1)` cup element
is a `G`-invariant element of `shiftDown C = ker N_G`.  Specialization of
`negSeamPullback_mem_invariants` to the `C`-slot. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1);
-- foundations:dim-shift
theorem negSeamPullback_tateNegTwoQ1CupElement_mem_invariants (A B C : Rep k G)
    [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
        ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
          LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩
      ∈ (shiftDown C).ρ.invariants :=
  CFT.Foundations.negSeamPullback_mem_invariants (shiftDownShortComplex_shortExact C)
    ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
      LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩

/-- **Equivariant `C.ρ`-form of the shifted `p = -1` cup `0`-cochain with the
seam-shifted first slot `r` (partial step toward `cup-13-5-2-3-2-2-3-1`).**
Specialising S1 (`kernelι_shiftDown_tateNegOneCupCochain_apply`) to the
first-slot seam element `r = negDegSeamPullback (…A) 0 x hx (fun _ => 1)`, the
value of `b` through the mono `kernel.ι (normHom C)` at `τ' : G` is
```
Σ_{τ:G} C.ρ τ (φ((negDegSeamDiff (…A) 0 x (fun _=>1))(τ⁻¹τ') ⊗ y(fun _=>τ⁻¹))).
```
This exposes the `A`-slot factor as the genuine seam differential `negDegSeamDiff`
(via `negDegSeamPullback_spec`, since `(shiftDownShortComplex A).f =
kernel.ι (normHom A)`) and pulls the pointwise `ρ`-twist out as an outer
`C.ρ τ` (via equivariance of `kernel.ι` and of `φ`), the form in which `a - b`
is compared to a norm `(ind C).ρ.norm w0`.  Verified reduction step; the residual
section-cancellation crux (producing `w0`) remains open. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1);
-- foundations:dim-shift
theorem kernelι_shiftDown_tateNegOneCupCochain_negDegSeamPullback_apply
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (τ' : G) :
    ((kernel.ι (normHom C)).hom
        (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
          (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
          ((CFT.Foundations.negDegSeamPullback
              (shiftDownShortComplex_shortExact A) 0 x hx :
              (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y
          (fun _ => 1))) τ'
      = ∑ τ : G, C.ρ τ
          (φ.hom ((CFT.Foundations.negDegSeamDiff
              (shiftDownShortComplex_shortExact A) 0 x (fun _ => 1)) (τ⁻¹ * τ')
            ⊗ₜ[k] y (fun _ => τ⁻¹))) := by
  rw [kernelι_shiftDown_tateNegOneCupCochain_apply]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  set r := (CFT.Foundations.negDegSeamPullback
      (shiftDownShortComplex_shortExact A) 0 x hx :
      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1) with hr
  have hcomm : (kernel.ι (normHom A)).hom ((CFT.Foundations.shiftDown A).ρ τ r)
      = (ind A).ρ τ ((kernel.ι (normHom A)).hom r) := Rep.hom_comm_apply _ _ _
  have hspec : (kernel.ι (normHom A)).hom r
      = CFT.Foundations.negDegSeamDiff (shiftDownShortComplex_shortExact A) 0 x
          (fun _ => 1) :=
    CFT.Foundations.negDegSeamPullback_spec
      (shiftDownShortComplex_shortExact A) 0 x hx (fun _ => 1)
  rw [hcomm, hspec, ind_ρ_apply, ← Rep.hom_comm_apply φ τ]
  congr 1

/-- **`(-2,1)` target-seam difference `a - b`, explicit two-sum form (partial step
toward `cup-13-5-2-3-2-2-3-1`).**  Combining S2
(`kernelι_negSeamPullback_tateNegTwoQ1CupElement`, the norm-form of
`a := negSeamPullback hSC ⟨mk E, hEker⟩`) with the landed equivariant form of
`b := tateNegOneCupCochain … r y (fun _ => 1)`
(`kernelι_shiftDown_tateNegOneCupCochain_negDegSeamPullback_apply`), the value of
`a - b` through the mono `kernel.ι (normHom C)` at `τ' : G` is the difference of
the two explicit `C.ρ`-summed cochains.  This packages the comparison object on
which the residual section-cancellation crux (exhibiting the single norm
`(ind C).ρ.norm w0`) operates.  Verified reduction step; the norm collapse
remains open. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1);
-- foundations:dim-shift
theorem kernelι_negSeamPullback_sub_tateNegOneCupCochain_apply
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) (τ' : G) :
    (((kernel.ι (normHom C)).hom
        (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
            ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
              LinearMap.mem_ker.2
                (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩)) τ')
        - ((kernel.ι (normHom C)).hom
              (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx :
                    (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y
                (fun _ => 1))) τ'
      = (∑ σ : G, C.ρ σ
            (CFT.Foundations.negSeamLift (shiftDownShortComplex_shortExact C)
              (((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y))
              (σ⁻¹ * τ')))
        - ∑ τ : G, C.ρ τ
            (φ.hom ((CFT.Foundations.negDegSeamDiff
                (shiftDownShortComplex_shortExact A) 0 x (fun _ => 1)) (τ⁻¹ * τ')
              ⊗ₜ[k] y (fun _ => τ⁻¹))) := by
  rw [kernelι_negSeamPullback_tateNegTwoQ1CupElement A B C φ x hx y hy τ',
    kernelι_shiftDown_tateNegOneCupCochain_negDegSeamPullback_apply A B C φ x hx y τ']

/-- **`a` is a genuine norm element (partial step toward `cup-13-5-2-3-2-2-3-1`).**
The first summand `a := negSeamPullback hSC ⟨mk E, hEker⟩` of the `(-2,1)`
target-seam comparison object is, through the mono `kernel.ι (normHom C)`,
*exactly* the norm `(ind C).ρ.norm L` of the chosen seam lift
`L := negSeamLift hSC (mk E)` — not merely pointwise but as a global equality of
induced-module elements.  This upgrades S2
(`kernelι_negSeamPullback_tateNegTwoQ1CupElement`, the pointwise
`∑_σ C.ρ σ (L (σ⁻¹ τ'))` form) to the norm form via `norm_ind_apply`
(`∑_g A.ρ g (x (g⁻¹ τ)) = ((ind A).ρ.norm x) τ`), isolating the genuinely easy
half of the crux: `a` is already a norm, so exhibiting `a - b` as `(ind C).ρ.norm w0`
reduces to computing the residual contribution of `b`.  Sorry-free structural step. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1);
-- foundations:dim-shift
theorem kernelι_negSeamPullback_tateNegTwoQ1CupElement_eq_norm (A B C : Rep k G)
    [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (kernel.ι (normHom C)).hom
        (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
          ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
            LinearMap.mem_ker.2
              (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩)
      = (ind C).ρ.norm
          (CFT.Foundations.negSeamLift (shiftDownShortComplex_shortExact C)
            (((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y))) := by
  funext τ'
  rw [kernelι_negSeamPullback_tateNegTwoQ1CupElement A B C φ x hx y hy τ',
    CFT.Foundations.norm_ind_apply]

/-- **Degree-0 invariance of the explicit `p = -1` cup element.**  The `0`-cochain
`(x ∪ y)() = tateNegOneCupCochain A B C φ 0 x y (fun _ => 1)` is `G`-invariant
whenever the norm class of `x` vanishes (`hx`) and `y` is a `1`-cocycle (`hy`).
This is the degree-`0` companion of `tateNegOneCupCochain_isCocycle` (a genuine
cocycle at degree `0` is exactly an invariant), extracted as a reusable lemma so
the induced-module acyclicity route can invoke it on the shifted complexes. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch, q = 1): degree-0 invariance
theorem tateNegOneCupCochain_zero_mem_invariants (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    tateNegOneCupCochain A B C φ 0 x y (fun _ => 1) ∈ C.ρ.invariants := by
  rw [Representation.mem_invariants]
  intro g
  have hcons : ∀ τ : G,
      (Fin.cons τ⁻¹ (fun _ : Fin 0 => (1 : G)) : Fin 1 → G) = fun _ => τ⁻¹ := by
    intro τ; funext i; fin_cases i; rfl
  rw [tateNegOneCupCochain_apply]
  simp only [hcons]
  rw [map_sum]
  have step : ∀ τ : G,
      C.ρ g (φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹)))
        = φ.hom (A.ρ (g * τ) x ⊗ₜ[k] B.ρ (g * τ) (y fun _ => τ⁻¹)) := by
    intro τ
    rw [← Rep.hom_comm_apply]
    congr 1
    rw [Rep.tensor_ρ, Representation.tprod_apply]
    simp [TensorProduct.map_tmul, map_mul]
  simp only [step]
  have hBcancel : ∀ τ : G, B.ρ τ (B.ρ τ⁻¹ (y fun _ => g)) = (y fun _ => g) := by
    intro τ
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have htarget : ∀ τ : G,
      φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹ * g))
        = φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹))
            + φ.hom (A.ρ τ x ⊗ₜ[k] (y fun _ => g)) := by
    intro τ
    have hcoc := cocycle_one_relation B y hy τ⁻¹ g
    rw [← hcoc, map_add, TensorProduct.tmul_add, map_add, hBcancel τ]
    abel
  have hzero : (∑ τ : G, φ.hom (A.ρ τ x ⊗ₜ[k] (y fun _ => g))) = 0 := by
    rw [← map_sum, ← TensorProduct.sum_tmul,
      sum_rho_eq_zero_of_normCoinvariants_eq_zero A x hx,
      TensorProduct.zero_tmul, map_zero]
  rw [Fintype.sum_equiv (Equiv.mulLeft g)
      (fun τ => φ.hom (A.ρ (g * τ) x ⊗ₜ[k] B.ρ (g * τ) (y fun _ => τ⁻¹)))
      (fun τ => φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹ * g)))
      (by intro τ; simp only [Equiv.coe_mulLeft]
          rw [show (g * τ)⁻¹ * g = τ⁻¹ by group])]
  simp only [htarget]
  rw [Finset.sum_add_distrib, hzero, add_zero]

/-- `kernel.ι (normHom C)` sends `G`-invariants of `shiftDown C` to `G`-invariants of `ind C`. -/
private theorem kernelι_normHom_mem_invariants (C : Rep k G) (v : (shiftDownShortComplex C).X₁)
    (hv : v ∈ (shiftDownShortComplex C).X₁.ρ.invariants) :
    (kernel.ι (normHom C)).hom v ∈ (ind C).ρ.invariants := by
  rw [Representation.mem_invariants]
  intro g
  rw [← Rep.hom_comm_apply (kernel.ι (normHom C)) g]
  congr 1
  exact (Representation.mem_invariants _ _).1 hv g

/-- Acyclicity of `ind C` in degree `0`: every `G`-invariant is a norm, with the explicit
`Pi.single 1` preimage. -/
private theorem exists_norm_eq_of_mem_invariants_ind (C : Rep k G) (v : ind C)
    (hv : v ∈ (ind C).ρ.invariants) : ∃ p : G → C.V, (ind C).ρ.norm p = v := by
  classical
  refine ⟨Pi.single 1 (v 1), ?_⟩
  funext τ
  rw [CFT.Foundations.norm_ind_apply, Finset.sum_eq_single τ]
  · rw [inv_mul_cancel, Pi.single_eq_same]
    have hinv := congrFun ((Representation.mem_invariants _ _).1 hv τ) τ
    rw [CFT.Foundations.ind_ρ_apply, inv_mul_cancel] at hinv
    exact hinv
  · intro g _ hg
    rw [Pi.single_eq_of_ne (fun he : g⁻¹ * τ = 1 => hg (inv_mul_eq_one.1 he)), map_zero]
  · intro h; exact absurd (Finset.mem_univ τ) h

-- Long proof (75 lines), the three questions: (1) necessary? Yes: both seam elements are invariant
-- (`ha_inv`, `hb_inv`), so are their `kernel.ι` images, invariants of `ind C` are norms, and the
-- difference is matched through `kernelι_negSeamPullback_tateNegTwoQ1CupElement_eq_norm`. (2) lemma
-- to extract? Done in this pass: the two general facts (`kernelι_normHom_mem_invariants`,
-- `exists_norm_eq_of_mem_invariants_ind`) are shared with the twin
-- `kernelι_negSeamPullback_sub_tateNegOneCupCochain_eq_norm`. (3) suboptimal or circular? No.
/-- **Target-seam (`m = 0`) section-cancellation identity via induced-module
acyclicity (`cup-13-5-2-3-2-2-3-1-1`).**  The `τ`-summed `φ`-contraction of the
seam differential `negDegSeamDiff` against the `1`-cocycle `y` equals the norm of
the seam lift `L = negSeamLift hSC (mk E)` minus a pointwise norm `∑_σ C.ρ σ (w0 …)`.

Key structural insight (superseding the direct section-cancellation route of prior
sessions): `ind C` is Tate-acyclic, so its norm map `(ind C)_G → (ind C)ᴳ` is an
iso (`isIso_normCoinvariantsToInvariants_ind`); hence *every* `G`-invariant
element of `ind C` is a norm.  Writing `a := negSeamPullback hSC ⟨mk E,_⟩` and
`b := tateNegOneCupCochain …` (both in `shiftDown C = ker (normHom C)`), `a` is
invariant (`negSeamPullback_mem_invariants`) and `b` is invariant
(`tateNegOneCupCochain_zero_mem_invariants`, using that the seam pullback has zero
norm class, `negDegSeamPullback_zero_mem_kerN`), so `kernel.ι (a - b)` is an
invariant element of `ind C` and is therefore a norm — the witness is the explicit
`w0 = Pi.single 1 ((kernel.ι (a - b)) 1)`.  No section-cancellation computation of
`w0` is needed: the non-canonical `negSeamSection` inside `negDegSeamDiff` never
has to be eliminated by hand, only the (structurally simpler) invariance of `b`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1);
-- foundations:ind-acyclic (Prop. 1.10)
theorem negSeamSection_cancellation_m0 (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    ∃ w0 : G → C.V,
      ∀ τ' : G,
        (∑ τ : G, C.ρ τ
            (φ.hom ((CFT.Foundations.negDegSeamDiff
                (shiftDownShortComplex_shortExact A) 0 x (fun _ => 1)) (τ⁻¹ * τ')
              ⊗ₜ[k] y (fun _ => τ⁻¹))))
          = (∑ σ : G, C.ρ σ
              (CFT.Foundations.negSeamLift (shiftDownShortComplex_shortExact C)
                (((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y))
                (σ⁻¹ * τ')))
            - ∑ σ : G, C.ρ σ (w0 (σ⁻¹ * τ')) := by
  classical
  -- `a` (the seam pullback of the cup element `E`) is `G`-invariant.
  have ha_inv := CFT.Foundations.negSeamPullback_mem_invariants
    (shiftDownShortComplex_shortExact C)
    ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
      LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩
  -- `b` (the explicit `p = -1` cup `0`-cochain) is `G`-invariant, because the seam
  -- pullback `x'` has zero norm class (`negDegSeamPullback_zero_mem_kerN`).
  have hb_inv : tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
        (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
        ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
          (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1)
      ∈ (shiftDownShortComplex C).X₁.ρ.invariants :=
    tateNegOneCupCochain_zero_mem_invariants (CFT.Foundations.shiftDown A) B
      (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ)
      ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
        (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
      (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
        (shiftDownShortComplex_shortExact A) x hx)
      y hy
  -- `kernel.ι` sends `G`-invariants to `G`-invariants.
  have hmap_inv := kernelι_normHom_mem_invariants C
  have hka_inv := hmap_inv _ ha_inv
  have hkb_inv := hmap_inv _ hb_inv
  -- Acyclicity of `ind C`: every invariant is a norm.
  have hsingle := exists_norm_eq_of_mem_invariants_ind C
  obtain ⟨pa, hpa⟩ := hsingle _ hka_inv
  obtain ⟨pb, hpb⟩ := hsingle _ hkb_inv
  -- `a` is the norm of the seam lift `L` (landed).
  have ha := kernelι_negSeamPullback_tateNegTwoQ1CupElement_eq_norm A B C φ x hx y hy
  -- The witness `w0 = pa - pb` is a genuine `G → C` function (subtraction of the
  -- two `Pi.single` preimages), so `N_G w0 = kernel.ι a - kernel.ι b`.
  refine ⟨pa - pb, fun τ' => ?_⟩
  have hbval := kernelι_shiftDown_tateNegOneCupCochain_negDegSeamPullback_apply A B C φ x hx y τ'
  have key : ∑ σ : G, C.ρ σ ((pa - pb) (σ⁻¹ * τ'))
      = (∑ σ : G, C.ρ σ
          (CFT.Foundations.negSeamLift (shiftDownShortComplex_shortExact C)
            (((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y))
            (σ⁻¹ * τ')))
        - ∑ τ : G, C.ρ τ
            (φ.hom ((CFT.Foundations.negDegSeamDiff
                (shiftDownShortComplex_shortExact A) 0 x (fun _ => 1)) (τ⁻¹ * τ')
              ⊗ₜ[k] y (fun _ => τ⁻¹))) := by
    have e1 : ∑ σ : G, C.ρ σ ((pa - pb) (σ⁻¹ * τ'))
        = (∑ σ : G, C.ρ σ (pa (σ⁻¹ * τ'))) - ∑ σ : G, C.ρ σ (pb (σ⁻¹ * τ')) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Pi.sub_apply, map_sub]
    rw [e1, ← CFT.Foundations.norm_ind_apply C pa τ',
      ← CFT.Foundations.norm_ind_apply C pb τ', hpa, hpb, ha,
      CFT.Foundations.norm_ind_apply, hbval]
  rw [key, sub_sub_cancel]

-- Long proof (29 lines), the three questions: (1) necessary? Yes: both seam elements are invariant
-- (Foundations `negSeamPullback_mem_invariants`, `tateNegOneCupCochain_zero_mem_invariants`), their
-- difference is an invariant of `ind C`, hence a norm. (2) lemma to extract? Done in this pass: the
-- two general facts (`kernelι_normHom_mem_invariants`, `exists_norm_eq_of_mem_invariants_ind`) are
-- shared with the twin `negSeamSection_cancellation_m0`; what remains is the long statement of the
-- two invariance witnesses. (3) suboptimal or circular? No.
/-- **The `(-2,1)` target-seam difference `a - b` is a norm (`cup-13-5-2-3-2-2-3-1`).**
The deliverable of the `(-2,1)` target-seam crux: writing
`a := negSeamPullback hSC ⟨mk E, hEker⟩` and
`b := tateNegOneCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
  0 r y (fun _ => 1)` (with `r = negDegSeamPullback (…A) 0 x hx (fun _ => 1)`,
`E = tateNegTwoQ1CupElement A B C φ x y`), the difference `a - b`, pushed through
the equivariant mono `kernel.ι (normHom C)`, is *exactly* the norm
`(ind C).ρ.norm w0` of an explicit `0`-cochain `w0 : G → C`.  Hence `a - b` is a
norm element of `shiftDown C` (by injectivity of `kernel.ι (normHom C)`).

Structural proof (superseding the direct section-cancellation route of prior
sessions, and mirroring `negSeamSection_cancellation_m0`): both `a` and `b` are
`G`-invariant elements of `shiftDown C`
(`negSeamPullback_mem_invariants`; `tateNegOneCupCochain_zero_mem_invariants` via
`negDegSeamPullback_zero_mem_kerN`), so `a - b` is invariant, hence so is
`kernel.ι (a - b)` as an element of the Tate-acyclic module `ind C`; every
invariant of `ind C` is a norm (`isIso_normCoinvariantsToInvariants_ind`), with
explicit `Pi.single`-preimage.  So the non-canonical `negSeamSection` inside
`negDegSeamDiff` never has to be eliminated by hand — only the invariance of `b`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1);
-- foundations:ind-acyclic (Prop. 1.10)
theorem kernelι_negSeamPullback_sub_tateNegOneCupCochain_eq_norm
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    ∃ w0 : G → C.V,
      (kernel.ι (normHom C)).hom
            (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
              ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
                LinearMap.mem_ker.2
                  (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩)
          - (kernel.ι (normHom C)).hom
              (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx :
                    (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y
                (fun _ => 1))
        = (ind C).ρ.norm w0 := by
  classical
  -- `a` (the seam pullback of the cup element `E`) is `G`-invariant.
  have ha_inv := CFT.Foundations.negSeamPullback_mem_invariants
    (shiftDownShortComplex_shortExact C)
    ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
      LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩
  -- `b` (the explicit `p = -1` cup `0`-cochain) is `G`-invariant.
  have hb_inv : tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
        (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
        ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
          (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1)
      ∈ (shiftDownShortComplex C).X₁.ρ.invariants :=
    tateNegOneCupCochain_zero_mem_invariants (CFT.Foundations.shiftDown A) B
      (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ)
      ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
        (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
      (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
        (shiftDownShortComplex_shortExact A) x hx)
      y hy
  -- `kernel.ι` sends `G`-invariants to `G`-invariants.
  have hmap_inv := kernelι_normHom_mem_invariants C
  have hka_inv := hmap_inv _ ha_inv
  have hkb_inv := hmap_inv _ hb_inv
  -- Acyclicity of `ind C`: every invariant is a norm.
  have hsingle := exists_norm_eq_of_mem_invariants_ind C
  -- `kernel.ι a - kernel.ι b` is invariant (difference of invariants), hence a norm.
  have hab_inv := Submodule.sub_mem (ind C).ρ.invariants hka_inv hkb_inv
  obtain ⟨w0, hw0⟩ := hsingle _ hab_inv
  exact ⟨w0, hw0.symm⟩

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
set_option linter.unusedDecidableInType false in
/-- **`Ĥ⁻¹(Ind_G C) = 0` at the cochain level (equal-norms form).**  Two
induced-module `0`-cochains with the *same* induced-module norm have the same
coinvariants class in `(Ind_G C)_G`.  This is the norm-injectivity half of the
Tate-acyclicity of induced modules (`isIso_normCoinvariantsToInvariants_ind`),
spelled out via `mk_eq_single_norm`: `[v] = [Pi.single 1 ((N_G v) 1)]`, so equal
norms give equal single-supported representatives. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
theorem mk_ind_eq_of_norm_eq (C : Rep k G) [DecidableEq G] (c c₀ : G → C.V)
    (h : (ind C).ρ.norm c = (ind C).ρ.norm c₀) :
    Representation.Coinvariants.mk (ind C).ρ c
      = Representation.Coinvariants.mk (ind C).ρ c₀ := by
  rw [mk_eq_single_norm C c, mk_eq_single_norm C c₀]
  have h1 : ((ind C).ρ.norm c) 1 = ((ind C).ρ.norm c₀) 1 := congrFun h 1
  have e : (∑ g : G, C.ρ g (c g⁻¹)) = (∑ g : G, C.ρ g (c₀ g⁻¹)) := by
    rw [norm_ind_apply, norm_ind_apply] at h1
    simpa using h1
  rw [e]

/-- **Coinvariants naturality of `normHom C`.**  The coinvariants class of
`normHom C v = ∑_σ v σ` in `C_G` is the image of the coinvariants class of `v` in
`(Ind_G C)_G` under the descended equivariant map `normHom C`
(`Representation.Coinvariants.map_mk`). -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
theorem mk_normHom_map (C : Rep k G) (v : G → C.V) :
    Representation.Coinvariants.mk C.ρ ((normHom C).hom v)
      = Representation.Coinvariants.map (ind C).ρ C.ρ (normHom C).hom
          (Representation.Coinvariants.mk (ind C).ρ v) :=
  (Representation.Coinvariants.map_mk (normHom C).hom v).symm

/-- **Invariance of the shifted `p = -1` cup `0`-cochain `b` (`cup-13-5-2-3-2-2-3-2`,
step (a)).**  The `b` of the `(-2,1)` target-seam comparison —
`b := tateNegOneCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
0 r y (fun _ => 1)` with `r = negDegSeamPullback (…A) 0 x hx (fun _ => 1)` — is a
`G`-invariant element of `shiftDown C`.  This is the `hv`-analog paired with the
`a`-invariance `negSeamPullback_tateNegTwoQ1CupElement_mem_invariants`; it is
the specialisation of `tateNegOneCupCochain_zero_mem_invariants` (which needs the
first-slot element to lie in `ker N_G`) to the seam pullback `r`, whose norm
class vanishes by `negDegSeamPullback_zero_mem_kerN`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1)
theorem tateNegOneCupCochain_negDegSeamPullback_mem_invariants (A B C : Rep k G)
    [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
        (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
        ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
          (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1)
      ∈ (CFT.Foundations.shiftDown C).ρ.invariants :=
  tateNegOneCupCochain_zero_mem_invariants (CFT.Foundations.shiftDown A) B
    (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ)
    ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
    (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
      (shiftDownShortComplex_shortExact A) x hx)
    y hy

/-! ## Target-seam `TateCohomology.δ` identity for the `p = -1` shiftDown transport
(`cup-13-3-2-2-2-1-2`) -/

/-- **The pushed `p = 0` explicit cupCochain is a genuine cocycle.**  This is the
`hP` obligation feeding the target-seam `TateCohomology.δ` identity: the first-slot seam
element `x' = negSeamPullback (shiftDownShortComplex_shortExact A) ⟨mk x, _⟩`
is `G`-invariant (`negSeamPullback_mem_invariants`), so the constant `0`-cochain
`fun _ => x'` is a `0`-cocycle; cupping it with the `(m+2)`-cocycle `y` and
pushing along `shiftDownPairingLeft` preserves cocycle-ness
(`cupCochain_cocycle` + `d_cochain_comp_eq_zero`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch)
theorem shiftDownPairingLeft_negSeamCupCochain_isCocycle (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (0 + (m + 2))
        (fun g => (shiftDownPairingLeft A B C φ).hom
          (cupCochain (CFT.Foundations.shiftDown A) B 0 (m + 2)
            (fun _ => CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
              ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩) y g)) = 0 := by
  have hx0 : (inhomogeneousCochains.d (CFT.Foundations.shiftDown A) 0).hom
      (fun _ => CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
        ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩) = 0 := by
    ext g
    have hinv : ((CFT.Foundations.shiftDown A).ρ (g 0))
        (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
          ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩)
        = CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
            ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩ :=
      CFT.Foundations.negSeamPullback_mem_invariants (shiftDownShortComplex_shortExact A) _ (g 0)
    -- Exclude the `shiftDownShortComplex_X₁/_X₃` `@[simp]` lemmas from `CFT.Cup.TransportApi`
    -- (now transitively in scope via the slot-A migration): they rewrite inside the
    -- `negSeamPullback` argument and desync it from `hinv`, leaving `ρ(g0)X + -X = 0`
    -- unclosed.  Excluding them restores the pre-migration `simp` behaviour.
    -- BUMP (A.1): `simp` now also normalises `((coinvariantsMk k G).app A).hom x` to
    -- `Coinvariants.mk A.ρ x` inside the `negSeamPullback` argument, so `hinv` no longer
    -- fires as a simp lemma; close the residual `ρ(g0)X + -X = 0` with `hinv` by `exact`.
    simp only [Nat.reduceAdd, inhomogeneousCochains.d, Fin.isValue, Finset.univ_unique,
      Fin.default_eq_zero, Fin.val_eq_zero, zero_add, pow_one, neg_smul, one_smul,
      Finset.sum_neg_distrib, Finset.sum_singleton, ConcreteCategory.hom_ofHom,
      Rep.coinvariantsFunctor_obj_carrier, Rep.forget₂_moduleCat_obj, Rep.coinvariantsMk_app_hom,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply (M := fun _ => CFT.Foundations.shiftDown A)]
    exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.mpr hinv)
  exact d_cochain_comp_eq_zero (shiftDownPairingLeft A B C φ) _
    (cupCochain_cocycle (CFT.Foundations.shiftDown A) B 0 (m + 2) _ y hx0 hy)

/-! ## The naive `Ind_G C` lift `L(a)` of `tateNegOneCupCochain` (`cup-13-3-2-2-2-1-2-1-1-1`)

Core naive lift machinery consumed by the target-seam snake descent for the
`p = -1` branch (blueprint `cup:tate-explicit`, Prop. 2.14, `p = -1`).  The
definition `negSeamNaiveLift` produces the `Ind_G C`-valued `(m+1)`-cochain
`L(a) σ t := φ(τ·a ⊗ τ·y(cons t⁻¹ σ))`; its `normHom`-image is exactly
`tateNegOneCupCochain … a y` (`normHom_negSeamNaiveLift`), and its differential
is the elementary shiftDown cochain `t ↦ φ(t·a ⊗ y g)` (`d_negSeamNaiveLift`). -/

section NegSeamNaiveLift

open CFT.Foundations

/-- **Naive `Ind_G C` lift `L(a)` of `tateNegOneCupCochain`.**  For `a : A` and an
inhomogeneous `(m+2)`-cochain `y : (Fin (m+2) → G) → B`, this is the
`Ind_G C`-valued `(m+1)`-cochain
`L(a) σ := fun t => φ.hom (A.ρ t a ⊗ₜ B.ρ t (y (Fin.cons t⁻¹ σ)))`,
k-linear in `a`.  It is the one-level-up analogue in `Ind_G C` of
`tateNegOneCupCochain`: applying `normHom C` (summing over `t ∈ G`) recovers
`tateNegOneCupCochain A B C φ (m+1) a y` (see `normHom_negSeamNaiveLift`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): naive ind lift L(a)
noncomputable def negSeamNaiveLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (a : A) (y : (Fin (m + 2) → G) → B) :
    (Fin (m + 1) → G) → ind C :=
  fun σ t => φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons t⁻¹ σ)))

omit [Finite G] in
@[simp]
theorem negSeamNaiveLift_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (a : A) (y : (Fin (m + 2) → G) → B) (σ : Fin (m + 1) → G) (t : G) :
    negSeamNaiveLift A B C φ m a y σ t
      = φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons t⁻¹ σ))) := rfl

/-- **LIFT-for-`a`.**  `normHom C ∘ (L a) = tateNegOneCupCochain A B C φ (m+1) a y`,
in `cochainsMap` form.  Immediate: `normHom C (L a σ) = Σ_t (L a σ) t`
(`normHom_hom_apply`) is exactly the `t`-sum defining `tateNegOneCupCochain`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): LIFT of naive ind lift
theorem normHom_negSeamNaiveLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (a : A) (y : (Fin (m + 2) → G) → B) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f (m + 1)
        (negSeamNaiveLift A B C φ m a y)
      = tateNegOneCupCochain A B C φ (m + 1) a y := by
  funext σ
  rw [groupCohomology.cochainsMap_id_f_apply]
  simp only [Function.comp_apply, normHom_hom_apply, negSeamNaiveLift_apply,
    tateNegOneCupCochain_apply]

-- Long proof (72 lines), the three questions: (1) necessary? Yes: the coboundary of the naive lift
-- is computed face by face: the leading face `hlead` (induced action), the alternating faces
-- `hfaces`, and the cocycle relation `hcocyc` of `y`, which collapses them to the elementary
-- formula. (2) lemma to extract? `d_negSeamNaiveLift0` and `d_negDegSeamNaiveLift` follow the same
-- four steps; a shared lemma would have to be stated over the general `negDegSeamNaiveLift` with
-- the `m`/`q` shapes of all three lifts, which are different definitions. Kept as three proofs. (3)
-- suboptimal or circular? No.
omit [Finite G] in
/-- **∂-FORMULA for the naive lift.**  Assuming `y` is an `(m+2)`-cocycle
(`hy`), the `Ind_G C` differential of `L a` is the elementary shiftDown cochain
`fun t => φ.hom (A.ρ t a ⊗ₜ (y g))`.  This is the one-level-up analogue in
`Ind_G C` of `tateNegOneCupCochain_isCocycle`: the leading (`ind`-action) face
gives `φ(t·a ⊗ t·y(cons (t⁻¹ g 0) g'))` at each `t` (via `ind_ρ_apply` and
`φ`-equivariance), while the alternating faces, after the SAME cocycle
face-collapse `hcocyc`, give `φ(t·a ⊗ y g) − φ(t·a ⊗ t·y(cons (t⁻¹ g 0) g'))`;
the two `cons (t⁻¹ g 0) g'` terms cancel, leaving `φ(t·a ⊗ y g)`.  Note the
norm-kernel hypothesis on `a` is *not* needed here. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): ∂-formula of naive ind lift
theorem d_negSeamNaiveLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (a : A) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0)
    (g : Fin (m + 2) → G) :
    (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
        (negSeamNaiveLift A B C φ m a y) g
      = fun t => φ.hom (A.ρ t a ⊗ₜ[k] (y g)) := by
  have hdd : (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
      = inhomogeneousCochains.d (ind C) (m + 1) :=
    groupCohomology.inhomogeneousCochains.d_def (ind C) (m + 1)
  rw [hdd]
  -- The `(m+2)`-cocycle relation on the reindexed tuples (identical to `isCocycle`).
  have hcocyc : ∀ τ : G,
      (∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
          y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g)))
        = B.ρ τ⁻¹ (y g) - y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)) := by
    intro τ
    have h := congrFun hy (Fin.cons τ⁻¹ g)
    simp only [inhomogeneousCochains.d_hom_apply] at h
    change _ = 0 at h
    rw [Fin.sum_univ_succ] at h
    have e1 : (fun i : Fin (m + 2) => (Fin.cons τ⁻¹ g : Fin (m + 3) → G) i.succ) = g := by
      funext i; rw [Fin.cons_succ]
    rw [Fin.cons_zero, e1, CFT.Foundations.contractNth_zero_cons] at h
    rw [show (Fin.tail g) = (fun i : Fin (m + 1) => g i.succ) from funext (fun i => rfl)] at h
    have hF : ∀ i : Fin (m + 2),
        (-1 : k) ^ (((i.succ : Fin (m + 3)) : ℕ) + 1) •
            y (Fin.contractNth i.succ (· * ·) (Fin.cons τ⁻¹ g))
          = -((-1 : k) ^ ((i : ℕ) + 1) • y (Fin.cons τ⁻¹ (Fin.contractNth i (· * ·) g))) := by
      intro i
      rw [CFT.Foundations.contractNth_succ_cons, Fin.val_succ, pow_succ, mul_smul,
        neg_one_smul, smul_neg]
    rw [Finset.sum_congr rfl (fun i _ => hF i), Finset.sum_neg_distrib] at h
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul] at h
    rw [← sub_eq_zero,
      show (∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
              y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g)))
            - (B.ρ τ⁻¹ (y g) - y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)))
          = -(B.ρ τ⁻¹ (y g) + (-y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)) +
              -(∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
                y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g))))) from by abel,
      h, neg_zero]
  rw [inhomogeneousCochains.d_hom_apply]
  funext t
  rw [Pi.add_apply]
  -- Leading `ind`-action face at `t`.
  have hlead : ((ind C).ρ (g 0) (negSeamNaiveLift A B C φ m a y (fun i => g i.succ))) t
      = φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons (t⁻¹ * g 0) (fun i => g i.succ)))) := by
    rw [ind_ρ_apply, negSeamNaiveLift_apply, ← Rep.hom_comm_apply]
    congr 1
    rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
    congr 1
    · rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    · rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      congr 2
      rw [mul_inv_rev, inv_inv]
  -- Alternating faces at `t`, collapsed via `hcocyc`.
  have hfaces : (∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
        negSeamNaiveLift A B C φ m a y (Fin.contractNth j (· * ·) g)) t
      = φ.hom (A.ρ t a ⊗ₜ[k] (y g))
          - φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons (t⁻¹ * g 0) (fun i => g i.succ)))) := by
    have hterm : (∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
          negSeamNaiveLift A B C φ m a y (Fin.contractNth j (· * ·) g)) t
        = ∑ j : Fin (m + 2), (-1 : k) ^ ((j : ℕ) + 1) •
            φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons t⁻¹ (Fin.contractNth j (· * ·) g)))) := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Pi.smul_apply]
      rw [negSeamNaiveLift_apply]
    rw [hterm]
    have push : ∀ (c : k) (w : B),
        c • φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t w) = φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (c • w)) := by
      intro c w; rw [← map_smul, ← TensorProduct.tmul_smul, ← map_smul]
    simp only [push]
    rw [← map_sum, ← TensorProduct.tmul_sum, ← map_sum, hcocyc t, map_sub,
      ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      TensorProduct.tmul_sub, map_sub]
  rw [hlead, hfaces]
  abel

/-! ### Degree-0 base case of the naive ind-lift family (`cup-13-4-2-2-1-1-1-1-1`)

The `negSeamNaiveLift` family above is indexed so that its produced `Ind_G C`
cochain has degree `m + 1 ≥ 1` (consuming an `(m + 2)`-cocycle `y`, degree ≥ 2).
The `p = -1, q = 1` seam needs the **base case**: a degree-`0` (`Fin 0 → G`) lift
built from `a : A` and a `1`-cochain `y : (Fin 1 → G) → B`, the `m = -1`
specialisation which the `m`-indexing cannot express.  These three declarations
record that base case with the same formula and the same proofs (index-shifted). -/

/-- **Degree-0 base case of `negSeamNaiveLift`.**  For `a : A` and a `1`-cochain
`y : (Fin 1 → G) → B`, the `Ind_G C`-valued `0`-cochain
`L₀(a) σ := fun t => φ.hom (A.ρ t a ⊗ₜ B.ρ t (y (Fin.cons t⁻¹ σ)))`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): degree-0 naive ind lift
noncomputable def negSeamNaiveLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (a : A) (y : (Fin 1 → G) → B) :
    (Fin 0 → G) → ind C :=
  fun σ t => φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons t⁻¹ σ)))

omit [Finite G] in
@[simp]
theorem negSeamNaiveLift0_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (a : A) (y : (Fin 1 → G) → B) (σ : Fin 0 → G) (t : G) :
    negSeamNaiveLift0 A B C φ a y σ t
      = φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons t⁻¹ σ))) := rfl

/-- **LIFT-for-`a`, base case.**  `normHom C ∘ (L₀ a) = tateNegOneCupCochain A B C φ 0 a y`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): LIFT of degree-0 naive ind lift
theorem normHom_negSeamNaiveLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (a : A) (y : (Fin 1 → G) → B) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
        (negSeamNaiveLift0 A B C φ a y)
      = tateNegOneCupCochain A B C φ 0 a y := by
  funext σ
  rw [groupCohomology.cochainsMap_id_f_apply]
  simp only [Function.comp_apply, normHom_hom_apply, negSeamNaiveLift0_apply,
    tateNegOneCupCochain_apply]

-- Long proof (69 lines), the three questions: (1) necessary? Yes: the base-case (`Fin 1`) twin of
-- `d_negSeamNaiveLift`: leading face, the single alternating face, and the `1`-cocycle relation of
-- `y`. (2) lemma to extract? The face steps are the same as in `d_negSeamNaiveLift` but on
-- `negSeamNaiveLift0`, a separate definition (the degree-`0` source has no `m + 1` form), so no
-- shared statement exists. (3) suboptimal or circular? No.
omit [Finite G] in
/-- **∂-FORMULA for the naive lift, base case.**  Assuming `y` is a `1`-cocycle
(`hy`), the `Ind_G C` differential of `L₀ a` is the elementary shiftDown cochain
`fun t => φ.hom (A.ρ t a ⊗ₜ (y g))`.  Degree-0 analogue of `d_negSeamNaiveLift`:
the inhomogeneous `d^0` has only the leading (`ind`-action) face plus the single
alternating face, and the `Fin.cons`-terms cancel via the `1`-cocycle relation. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): ∂-formula of degree-0 naive ind lift
theorem d_negSeamNaiveLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (a : A) (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0)
    (g : Fin 1 → G) :
    (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
        (negSeamNaiveLift0 A B C φ a y) g
      = fun t => φ.hom (A.ρ t a ⊗ₜ[k] (y g)) := by
  have hdd : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
      = inhomogeneousCochains.d (ind C) 0 :=
    groupCohomology.inhomogeneousCochains.d_def (ind C) 0
  rw [hdd]
  have hcocyc : ∀ τ : G,
      (∑ j : Fin 1, (-1 : k) ^ ((j : ℕ) + 1) •
          y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g)))
        = B.ρ τ⁻¹ (y g) - y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)) := by
    intro τ
    have h := congrFun hy (Fin.cons τ⁻¹ g)
    simp only [inhomogeneousCochains.d_hom_apply] at h
    change _ = 0 at h
    rw [Fin.sum_univ_succ] at h
    have e1 : (fun i : Fin 1 => (Fin.cons τ⁻¹ g : Fin 2 → G) i.succ) = g := by
      funext i; rw [Fin.cons_succ]
    rw [Fin.cons_zero, e1, CFT.Foundations.contractNth_zero_cons] at h
    rw [show (Fin.tail g) = (fun i : Fin 0 => g i.succ) from funext (fun i => rfl)] at h
    have hF : ∀ i : Fin 1,
        (-1 : k) ^ (((i.succ : Fin 2) : ℕ) + 1) •
            y (Fin.contractNth i.succ (· * ·) (Fin.cons τ⁻¹ g))
          = -((-1 : k) ^ ((i : ℕ) + 1) • y (Fin.cons τ⁻¹ (Fin.contractNth i (· * ·) g))) := by
      intro i
      rw [CFT.Foundations.contractNth_succ_cons, Fin.val_succ, pow_succ, mul_smul,
        neg_one_smul, smul_neg]
    rw [Finset.sum_congr rfl (fun i _ => hF i), Finset.sum_neg_distrib] at h
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul] at h
    rw [← sub_eq_zero,
      show (∑ j : Fin 1, (-1 : k) ^ ((j : ℕ) + 1) •
              y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g)))
            - (B.ρ τ⁻¹ (y g) - y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)))
          = -(B.ρ τ⁻¹ (y g) + (-y (Fin.cons (τ⁻¹ * g 0) (fun i => g i.succ)) +
              -(∑ j : Fin 1, (-1 : k) ^ ((j : ℕ) + 1) •
                y (Fin.cons τ⁻¹ (Fin.contractNth j (· * ·) g))))) from by abel,
      h, neg_zero]
  rw [inhomogeneousCochains.d_hom_apply]
  funext t
  rw [Pi.add_apply]
  have hlead : ((ind C).ρ (g 0) (negSeamNaiveLift0 A B C φ a y (fun i => g i.succ))) t
      = φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons (t⁻¹ * g 0) (fun i => g i.succ)))) := by
    rw [ind_ρ_apply, negSeamNaiveLift0_apply, ← Rep.hom_comm_apply]
    congr 1
    rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
    congr 1
    · rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    · rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      congr 2
      rw [mul_inv_rev, inv_inv]
  have hfaces : (∑ j : Fin 1, (-1 : k) ^ ((j : ℕ) + 1) •
        negSeamNaiveLift0 A B C φ a y (Fin.contractNth j (· * ·) g)) t
      = φ.hom (A.ρ t a ⊗ₜ[k] (y g))
          - φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons (t⁻¹ * g 0) (fun i => g i.succ)))) := by
    have hterm : (∑ j : Fin 1, (-1 : k) ^ ((j : ℕ) + 1) •
          negSeamNaiveLift0 A B C φ a y (Fin.contractNth j (· * ·) g)) t
        = ∑ j : Fin 1, (-1 : k) ^ ((j : ℕ) + 1) •
            φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (y (Fin.cons t⁻¹ (Fin.contractNth j (· * ·) g)))) := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Pi.smul_apply]
      rw [negSeamNaiveLift0_apply]
    rw [hterm]
    have push : ∀ (c : k) (w : B),
        c • φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t w) = φ.hom (A.ρ t a ⊗ₜ[k] B.ρ t (c • w)) := by
      intro c w; rw [← map_smul, ← TensorProduct.tmul_smul, ← map_smul]
    simp only [push]
    rw [← map_sum, ← TensorProduct.tmul_sum, ← map_sum, hcocyc t, map_sub,
      ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      TensorProduct.tmul_sub, map_sub]
  rw [hlead, hfaces]
  abel

end NegSeamNaiveLift

/-! ## The naive `Ind_G C` lift of the general-`n` (`p ≤ -2`) negative cup cochain
(`profinite-cup-1-1-1-1-3-2-3-2-1`)

General-first-slot-degree analogue of the `n = 0` `negSeamNaiveLift` chain above
(blueprint `cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`).  In the `n = 0` branch
the first-slot input is a single element `a : A`; the general `p = -(m+2) ≤ -2`
case has a first-slot COCHAIN `x : (Fin (m+2) → G) → A` (in practice the
seam-shifted representative `x' = negDegSeamPullback … m x hx` on `shiftDown A`),
so the source cup cochain is the τ-summed `tateNegCupCochain A B C φ (m+2) q x y`.
The naive lift splits the leading `τ`-coordinate off as the induced-module
coordinate `t : G` (via `Fin.cons`), summing the remaining `Fin (m+1) → G` block. -/

section NegDegSeamNaiveLift

open CFT.Foundations

/-- **Naive `Ind_G C` lift of `tateNegCupCochain` (general `p ≤ -2` degree).**  For a
first-slot complete-resolution cochain `x : (Fin (m+2) → G) → A` and an
inhomogeneous `((m+2)+(q+1))`-cochain `y`, this is the `Ind_G C`-valued
`(q+1)`-cochain
`L σ := fun t => ∑_{τ' : Fin (m+1) → G} φ.hom (x (cons t τ') ⊗ₜ y (append (cons t τ').rev σ))`.
It is the general-degree analogue in `Ind_G C` of `tateNegCupCochain`: applying
`normHom C` (summing over the induced coordinate `t ∈ G`) recombines `(t, τ')` into
the full first-slot tuple `τ : Fin (m+2) → G` and recovers
`tateNegCupCochain A B C φ (m+2) q x y` (see `normHom_negDegSeamNaiveLift`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): naive ind lift
noncomputable def negDegSeamNaiveLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m q : ℕ) (x : (Fin (m + 2) → G) → A)
    (y : (Fin ((m + 2) + (q + 1)) → G) → B) :
    (Fin (q + 1) → G) → ind C :=
  fun σ t => ∑ τ' : Fin (m + 1) → G,
    φ.hom (x (Fin.cons t τ')
      ⊗ₜ[k] y (Fin.append (fun i => (Fin.cons t τ' : Fin (m + 2) → G) i.rev) σ))

@[simp]
theorem negDegSeamNaiveLift_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m q : ℕ) (x : (Fin (m + 2) → G) → A)
    (y : (Fin ((m + 2) + (q + 1)) → G) → B) (σ : Fin (q + 1) → G) (t : G) :
    negDegSeamNaiveLift A B C φ m q x y σ t
      = ∑ τ' : Fin (m + 1) → G,
          φ.hom (x (Fin.cons t τ')
            ⊗ₜ[k] y (Fin.append (fun i => (Fin.cons t τ' : Fin (m + 2) → G) i.rev) σ)) :=
  rfl

/-- **LIFT for the general-`n` naive lift.**
`normHom C ∘ L = tateNegCupCochain A B C φ (m+2) q x y`, in `cochainsMap` form.
Immediate: `normHom C (L σ) = ∑_t (L σ) t = ∑_t ∑_{τ'} φ(x (cons t τ') ⊗ …)`
(`normHom_hom_apply`), and the `cons` bijection `(t, τ') ↔ τ` (`Fin.consEquiv`)
recombines the double sum into the single `τ`-sum defining `tateNegCupCochain`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): LIFT of naive ind lift
theorem normHom_negDegSeamNaiveLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m q : ℕ) (x : (Fin (m + 2) → G) → A)
    (y : (Fin ((m + 2) + (q + 1)) → G) → B) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f (q + 1)
        (negDegSeamNaiveLift A B C φ m q x y)
      = tateNegCupCochain A B C φ (m + 2) q x y := by
  funext σ
  rw [groupCohomology.cochainsMap_id_f_apply]
  simp only [Function.comp_apply, normHom_hom_apply, negDegSeamNaiveLift_apply,
    tateNegCupCochain_apply]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 2) => G)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]

omit [Finite G] in
/-- **Alternating `g`-block contract-face collapse** (`profinite-cup-1-1-1-1-3-2-3-2-7-1-2`).
Extracted, reusable form of the `hALTy` block inside `d_negDegSeamNaiveLift`.
For a cocycle `y` (`hy`) and any first-block tuple `τ : Fin (m+2) → G`, the
alternating sum over the *second-block* `contractNth` faces of `Fin.append τ.rev g`
collapses — via the `((m+2)+(q+1))`-cocycle relation
(`tateNegCupCochain_cocycle_faceSum`) and the `Fin.sum_univ_add` block split
(`contractNth_append_natAdd`) — to the leading `B.ρ`-face minus the first-block
(`castAdd`) contraction residual, scaled by `(-1)^(m+2)`.

This is *exactly* the collapsed second tensor slot of RHS term 2 in
`d_negDegSeamNaiveLift` / `negDegSeamDescent_faceSum` (with `τ = Fin.cons t τ'`),
so it is the reusable handle both proofs cite; naming it separates this pure
cocycle/block-split content from the coupled section-reconstruction core of the
descent faceSum. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): g-block contract-face collapse
lemma negDegSeamNaiveLift_gContractFace_collapse (B : Rep k G) (m q : ℕ)
    (y : (Fin ((m + 2) + (q + 1)) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + (q + 1)) y = 0)
    (g : Fin (q + 2) → G) (τ : Fin (m + 2) → G) :
    (∑ p : Fin (q + 1 + 1), (-1 : k) ^ ((p : ℕ) + 1) •
        y (@Fin.append (m + 2) (q + 1) G (fun i => τ i.rev)
            (Fin.contractNth p (· * ·) g)))
      = (-1 : k) ^ (m + 2) •
          (- B.ρ ((@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g) 0)
                (y (fun i => (@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g) i.succ))
            - ∑ a : Fin (m + 2), (-1 : k) ^ ((a : ℕ) + 1) •
                y (Fin.contractNth (Fin.castAdd (q + 1 + 1) a) (· * ·)
                    (@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g))) := by
    have hfs := tateNegCupCochain_cocycle_faceSum B (m + 1) q y hy g τ
    have hsplit :
        (∑ P : Fin (m + 2 + (q + 1) + 1), (-1 : k) ^ ((P : ℕ) + 1) •
            y (Fin.contractNth P (· * ·)
                (@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g)))
          = (∑ a : Fin (m + 2),
                (-1 : k) ^ (((Fin.castAdd (q + 1 + 1) a : Fin ((m + 2) + (q + 1 + 1))) : ℕ) + 1) •
                  y (Fin.contractNth (Fin.castAdd (q + 1 + 1) a) (· * ·)
                      (@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g)))
            + (∑ b : Fin (q + 1 + 1),
                (-1 : k) ^ (((Fin.natAdd (m + 2) b : Fin ((m + 2) + (q + 1 + 1))) : ℕ) + 1) •
                  y (Fin.contractNth (Fin.natAdd (m + 2) b) (· * ·)
                      (@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g))) :=
      @Fin.sum_univ_add _ _ (m + 2) (q + 1 + 1) _
    rw [hsplit] at hfs
    have hright : ∀ b : Fin (q + 1 + 1),
        (-1 : k) ^ (((Fin.natAdd (m + 2) b : Fin ((m + 2) + (q + 1 + 1))) : ℕ) + 1) •
            y (Fin.contractNth (Fin.natAdd (m + 2) b) (· * ·)
                (@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g))
          = (-1 : k) ^ (m + 2) • ((-1 : k) ^ ((b : ℕ) + 1) •
              y (@Fin.append (m + 2) (q + 1) G (fun i => τ i.rev)
                  (Fin.contractNth b (· * ·) g))) := by
      intro b
      rw [CFT.Foundations.contractNth_append_natAdd, Fin.val_natAdd,
        show m + 2 + (b : ℕ) + 1 = (m + 2) + ((b : ℕ) + 1) by ring, pow_add, mul_smul]
    rw [Finset.sum_congr rfl (fun b _ => hright b), ← Finset.smul_sum] at hfs
    simp only [Fin.val_castAdd] at hfs
    rw [add_comm] at hfs
    have hR := eq_sub_of_add_eq hfs
    rw [← hR, smul_smul, ← pow_add,
      show (m + 2) + (m + 2) = 2 * (m + 2) by ring, pow_mul, neg_one_sq, one_pow, one_smul]

-- Long proof (70 lines), the three questions: (1) necessary? Yes: the general-`n` analogue of
-- `d_negSeamNaiveLift`: leading face, alternating faces, and the alternating cocycle relation
-- `hALTy` of `y`. (2) lemma to extract? `hALTy` is the pointwise unfolding of `hy` for this
-- argument shape; no other consumer. (3) suboptimal or circular? No.
/-- **∂-FORMULA for the general-`n` naive lift.**  Assuming `y` is an
`((m+2)+(q+1))`-cocycle (`hy`), the `Ind_G C` differential of
`negDegSeamNaiveLift A B C φ m q x y` is given, pointwise in the induced
coordinate `t : G`, by the leading `ind`-action face plus the alternating faces
collapsed via the cocycle relation on `y`.

Unlike the `p = -1` case (`d_negSeamNaiveLift`, whose twisted first slot makes the
leading face recombine and cancel cleanly to `fun t => φ(A.ρ t a ⊗ y g)`), the
first slot here is an *untwisted* cochain `x`, so the leading `ind`-face keeps its
`A.ρ (g 0)`-twist on `x` and no `hx`-cancellation is available (none is assumed).
The faithful right-hand side is therefore exactly what the differential produces:
the `τ'`-summed leading face `φ(A.ρ (g 0) x(cons (g 0⁻¹ t) τ') ⊗ B.ρ (g 0) y …)`
plus the `τ'`-summed alternating-face residual obtained from the
`((m+2)+(q+1))`-cocycle relation on `y` (via
`tateNegCupCochain_cocycle_faceSum`, block-split with
`contractNth_append_natAdd`). The norm-kernel hypothesis on the first slot is
*not* needed (as in the `p = -1` case). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): ∂-formula of naive ind lift
theorem d_negDegSeamNaiveLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m q : ℕ) (x : (Fin (m + 2) → G) → A)
    (y : (Fin ((m + 2) + (q + 1)) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + (q + 1)) y = 0)
    (g : Fin (q + 2) → G) :
    (groupCohomology.inhomogeneousCochains (ind C)).d (q + 1) (q + 2)
        (negDegSeamNaiveLift A B C φ m q x y) g
      = fun t : G =>
          (∑ τ' : Fin (m + 1) → G,
              φ.hom (A.ρ (g 0) (x (Fin.cons ((g 0)⁻¹ * t) τ'))
                ⊗ₜ[k] B.ρ (g 0)
                  (y (Fin.append
                      (fun i => (Fin.cons ((g 0)⁻¹ * t) τ' : Fin (m + 2) → G) i.rev)
                      (fun i => g i.succ)))))
            + (∑ τ' : Fin (m + 1) → G,
                φ.hom (x (Fin.cons t τ')
                  ⊗ₜ[k] ((-1 : k) ^ (m + 2) •
                    (- B.ρ ((@Fin.append (m + 2) (q + 1 + 1) G
                              (fun i => (Fin.cons t τ' : Fin (m + 2) → G) i.rev) g) 0)
                            (y (fun i => (@Fin.append (m + 2) (q + 1 + 1) G
                                (fun i => (Fin.cons t τ' : Fin (m + 2) → G) i.rev) g) i.succ))
                        - ∑ a : Fin (m + 2), (-1 : k) ^ ((a : ℕ) + 1) •
                            y (Fin.contractNth (Fin.castAdd (q + 1 + 1) a) (· * ·)
                                (@Fin.append (m + 2) (q + 1 + 1) G
                                  (fun i => (Fin.cons t τ' : Fin (m + 2) → G) i.rev) g)))))) := by
  have hdd : (groupCohomology.inhomogeneousCochains (ind C)).d (q + 1) (q + 2)
      = inhomogeneousCochains.d (ind C) (q + 1) :=
    groupCohomology.inhomogeneousCochains.d_def (ind C) (q + 1)
  rw [hdd]
  -- Per full first-slot tuple `τ = cons t τ'`, the alternating `y`-face sum
  -- collapses (via `tateNegCupCochain_cocycle_faceSum` + the `Fin.append` block
  -- split) to the leading `B.ρ`-face plus the left-block (`castAdd`) contractions.
  have hALTy : ∀ τ : Fin (m + 2) → G,
      (∑ p : Fin (q + 1 + 1), (-1 : k) ^ ((p : ℕ) + 1) •
          y (@Fin.append (m + 2) (q + 1) G (fun i => τ i.rev)
              (Fin.contractNth p (· * ·) g)))
        = (-1 : k) ^ (m + 2) •
            (- B.ρ ((@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g) 0)
                  (y (fun i => (@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g) i.succ))
              - ∑ a : Fin (m + 2), (-1 : k) ^ ((a : ℕ) + 1) •
                  y (Fin.contractNth (Fin.castAdd (q + 1 + 1) a) (· * ·)
                      (@Fin.append (m + 2) (q + 1 + 1) G (fun i => τ i.rev) g))) :=
    fun τ => negDegSeamNaiveLift_gContractFace_collapse B m q y hy g τ
  rw [inhomogeneousCochains.d_hom_apply]
  funext t
  rw [Pi.add_apply]
  -- Leading `ind`-action face at `t`.
  have hlead : ((ind C).ρ (g 0) (negDegSeamNaiveLift A B C φ m q x y (fun i => g i.succ))) t
      = ∑ τ' : Fin (m + 1) → G,
          φ.hom (A.ρ (g 0) (x (Fin.cons ((g 0)⁻¹ * t) τ'))
            ⊗ₜ[k] B.ρ (g 0)
              (y (Fin.append
                  (fun i => (Fin.cons ((g 0)⁻¹ * t) τ' : Fin (m + 2) → G) i.rev)
                  (fun i => g i.succ)))) := by
    rw [ind_ρ_apply, negDegSeamNaiveLift_apply, map_sum]
    refine Finset.sum_congr rfl (fun τ' _ => ?_)
    rw [← Rep.hom_comm_apply]
    congr 1
  -- Alternating faces at `t`, collapsed via `hALTy`.
  have hfaces : (∑ p : Fin (q + 1 + 1), (-1 : k) ^ ((p : ℕ) + 1) •
        negDegSeamNaiveLift A B C φ m q x y (Fin.contractNth p (· * ·) g)) t
      = ∑ τ' : Fin (m + 1) → G,
          φ.hom (x (Fin.cons t τ')
            ⊗ₜ[k] ((-1 : k) ^ (m + 2) •
              (- B.ρ ((@Fin.append (m + 2) (q + 1 + 1) G
                        (fun i => (Fin.cons t τ' : Fin (m + 2) → G) i.rev) g) 0)
                      (y (fun i => (@Fin.append (m + 2) (q + 1 + 1) G
                          (fun i => (Fin.cons t τ' : Fin (m + 2) → G) i.rev) g) i.succ))
                  - ∑ a : Fin (m + 2), (-1 : k) ^ ((a : ℕ) + 1) •
                      y (Fin.contractNth (Fin.castAdd (q + 1 + 1) a) (· * ·)
                          (@Fin.append (m + 2) (q + 1 + 1) G
                            (fun i => (Fin.cons t τ' : Fin (m + 2) → G) i.rev) g))))) := by
    have hterm : (∑ p : Fin (q + 1 + 1), (-1 : k) ^ ((p : ℕ) + 1) •
          negDegSeamNaiveLift A B C φ m q x y (Fin.contractNth p (· * ·) g)) t
        = ∑ p : Fin (q + 1 + 1), (-1 : k) ^ ((p : ℕ) + 1) •
            ∑ τ' : Fin (m + 1) → G,
              φ.hom (x (Fin.cons t τ')
                ⊗ₜ[k] y (@Fin.append (m + 2) (q + 1) G
                    (fun i => (Fin.cons t τ' : Fin (m + 2) → G) i.rev)
                    (Fin.contractNth p (· * ·) g))) := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Pi.smul_apply]
      rw [negDegSeamNaiveLift_apply]
    rw [hterm]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun τ' _ => ?_)
    have push : ∀ (c : k) (w : B),
        c • φ.hom (x (Fin.cons t τ') ⊗ₜ[k] w)
          = φ.hom (x (Fin.cons t τ') ⊗ₜ[k] (c • w)) := by
      intro c w; rw [← map_smul, TensorProduct.tmul_smul]
    simp only [push]
    rw [← map_sum, ← TensorProduct.tmul_sum, hALTy (Fin.cons t τ')]
  rw [hlead, hfaces]

end NegDegSeamNaiveLift

/-! ## The general-`n` explicit target-seam cochain lift `u` (`p ≤ -2` seam)
(`cup-13-3-2-2-2-1-2-1-1-4` general-degree analogue, blueprint `cup:tate-explicit`,
Prop. 2.14, case p ≤ -2)

Final assembly for the `p ≤ -2` branch: the `Ind_G C`-valued `(q+1)`-cochain `u`
lifting the source explicit cup cochain `tateNegCupCochain A B C φ (m+2) q x y`
over the seam representative
`x' = negDegSeamPullback (shiftDownShortComplex_shortExact A) m x hx`.

Unlike the `n = 0` (`p = -1`) branch, where the first slot is a single element
`x : A` split as `x = W + (x − W)` with `W = negSeamW A x hx` the twisted-norm
representative and the acyclicity correction applied only to `δ = x − W ∈
I_G·A ∩ ker N_A`, at general degree the first slot is the seam **cochain**
`x = negDegSeamPullback …`, itself a complete-resolution cocycle.  There is no
`negSeamW` / coinvariants split: the naive lift `L = negDegSeamNaiveLift … x y`
already lifts the full source cup cochain (`normHom_negDegSeamNaiveLift`), and it
is this naive lift `L` that serves directly as the connecting-map target lift
`u` below.  (The naive lift `L` is deliberately NOT a cocycle: its differential
`∂u = ∂L` is the nonzero descent required by `tateδ_tateCocycleClass`.) -/

section NegDegSeamTargetLift

open CFT.Foundations

-- `hx`, `hy`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **The explicit target-seam cochain lift `u`, general degree** (general-`n`
analogue of `negSeamTargetLift`; `cup-13-3-2-2-2-1-2-1-1-4`, blueprint
`cup:tate-explicit`, Prop. 2.14, case p ≤ -2).  For the `p ≤ -2` seam the first
slot is the seam cochain `x = negDegSeamPullback …` (a complete-resolution
cocycle), so — unlike the `n = 0` case — there is no `negSeamW` split and the
naive lift `L = negDegSeamNaiveLift …` already lifts the *full* source cup
cochain (`normHom_negDegSeamNaiveLift`).  Hence no δ-correction is needed and the
connecting-map target lift `u` is simply the naive lift `L` itself.  Crucially
`u` must NOT be a cocycle: its differential `∂u = ∂L` is the (nonzero) descent
(`d_negDegSeamNaiveLift`), exactly as required by the Tate connecting-map template
`tateδ_tateCocycleClass`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): connecting-map lift u = L (naive
-- lift), NOT a cocycle
noncomputable def negDegSeamTargetLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m q : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (y : (Fin ((m + 2) + (q + 1)) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + (q + 1)) y = 0) :
    (Fin (q + 1) → G) → ind C :=
  negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A) y

/-- **LIFT (1), general degree.**  `normHom C ∘ u = tateNegCupCochain A B C φ (m+2) q x y`.
General-`n` analogue of `normHom_negSeamTargetLift`.  Since at general degree the
target lift `u` is the naive lift `L` directly (no `negSeamW` split), the LIFT
identity is exactly `normHom_negDegSeamNaiveLift`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): (1) LIFT
theorem normHom_negDegSeamTargetLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m q : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (y : (Fin ((m + 2) + (q + 1)) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + (q + 1)) y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f (q + 1)
        (negDegSeamTargetLift A B C φ m q x hx y hy)
      = tateNegCupCochain A B C φ (m + 2) q (x : (Fin (m + 2) → G) → A) y := by
  rw [negDegSeamTargetLift, normHom_negDegSeamNaiveLift]

-- `hx`, `hy`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **The explicit target-seam cochain lift `u₀`, degree-0 base case, `p ≤ -2`
seam** (deliverable of `profinite-cup-1-1-1-1-3-1-3-4-1-2-1-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1).  Degree-`0`
(`Fin 0`) analogue of `negDegSeamTargetLift` for the `n = 1`, `q = 0` seam: the
`Ind_G C`-valued `0`-cochain lifting the source `0`-cochain
`Phi C 0 (tateNegCupCochain A B C φ (1+1) 0 x (Psi B ((1+1)+0) y))` along
`normHom C`.  As in the general negative-degree case there is no `negSeamW`
split, so the lift is just the degree-`1` naive lift
`negDegSeamNaiveLift A B C φ 0 0 x (Psi B ((1+1)+0) y)` reduced to degree `0`
through the `Phi C 0` reindexing `Fin.partialProd`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): degree-0 lift u₀
noncomputable def negDegSeamNaiveTargetLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    (Fin 0 → G) → ind C :=
  fun σ => negDegSeamNaiveLift A B C φ 0 0 (x : (Fin (1 + 1) → G) → A)
    (Psi B ((1 + 1) + 0) y) (Fin.partialProd σ)

/-- **LIFT (1), degree-0 base case, `p ≤ -2` seam.**  `normHom C ∘ u₀` equals the
source `0`-cochain `Phi C 0 (tateNegCupCochain A B C φ (1+1) 0 x (Psi …))`.
Immediate from `normHom_negDegSeamNaiveLift` (the degree-`1` LIFT) reindexed by
`Fin.partialProd` (the `Phi C 0` reduction). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): (1) LIFT (deg 0)
theorem normHom_negDegSeamNaiveTargetLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
        (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
      = Phi C 0
          (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
            (Psi B ((1 + 1) + 0) y)) := by
  funext σ
  rw [groupCohomology.cochainsMap_id_f_apply]
  have h := congrFun
    (normHom_negDegSeamNaiveLift A B C φ 0 0 (x : (Fin (1 + 1) → G) → A)
      (Psi B ((1 + 1) + 0) y)) (Fin.partialProd σ)
  rw [groupCohomology.cochainsMap_id_f_apply] at h
  simpa [negDegSeamNaiveTargetLift0, Phi] using h

-- Long proof (69 lines), the three questions: (1) necessary? Yes: the obstruction's norm is
-- computed by commuting `normHom` past the differential (`cochainsMap.comm`) and using the cocycle
-- property of the explicit negative cup (`tateNegCupCochain_isCocycle`). (2) lemma to extract? It
-- is the degree-`0` twin of `normHom_negDegSeamTargetLiftQGen_section_descentObstruction`; the two
-- differ in the degree shape (`0 + 1` vs `q + 1`) and the lift, so the shared part is the
-- commutation square, already a Mathlib lemma. (3) suboptimal or circular? No.
/-- **Norm-vanishing of the base-case descent-face obstruction** (child of
`profinite-cup-base-bridge-refute-1-2-1-1`).  The descent-face obstruction
`D g := ι(tateNegOneCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft) 1 r y g)
  − ∂(negDegSeamTargetLift0) g` (with `r = negDegSeamPullback … (fun _ => 1)`)
is killed by `normHom C`: the first term lies in `ker(normHom C)` (image of
`kernel.ι (normHom C)`, so `normHom C ∘ ι = 0`), and the second is
`∂(normHom C ∘ negDegSeamTargetLift0) = ∂(Phi C 0 (tateNegCupCochain …))`, whose
differential vanishes because the source `0`-cochain is a cocycle
(`shiftDownPairingLeft_tateNegCupCochain_isCocycle` / `tateNegCupCochain_isCocycle`
plus `normHom_negDegSeamTargetLift0`).  Machine-checked in
`tasks/sources/basecase-targetlift-descent-probe.py`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): descent
-- obstruction norm-vanishing
theorem normHom_negDegSeamTargetLift0_descentObstruction (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    ∀ g : Fin (0 + 1) → G,
      (normHom C).hom
        ((kernel.ι (normHom C)).hom
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
              (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
              y g)
          - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
              (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
              (fun j => g (Fin.natAdd 0 j)))
        = 0 := by
  classical
  -- The source `0`-cochain `Phi C 0 (tateNegCupCochain …)` is a cocycle: this is the
  -- exact `hcocycle` computation of `tateCup_explicit_pNeg` specialised to `n = 1`, `q = 0`.
  have hhom := tateNegCupCochain_isCocycle A B C φ 1 x hx 0
    (CFT.Cup.Psi B ((1 + 1) + 0) y)
    (CFT.Cup.isHomogeneous_Psi B ((1 + 1) + 0) y)
    (CFT.Cup.homogD_Psi_eq_zero B ((1 + 1) + 0) y hy)
  have hcocycle : (groupCohomology.inhomogeneousCochains C).d 0 (0 + 1)
      (CFT.Cup.Phi C 0
        (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
          (CFT.Cup.Psi B ((1 + 1) + 0) y))) = 0 := by
    have h := CFT.Cup.Phi_homogD C 0 _ hhom.1
    rw [hhom.2, map_zero] at h
    rw [groupCohomology.inhomogeneousCochains.d_def]
    exact h.symm
  -- The `normHom C`/`∂` comm square (`cochainsMap (id) (normHom C)`).
  have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C) :
      groupCohomology.inhomogeneousCochains (ind C) ⟶
        groupCohomology.inhomogeneousCochains C).comm 0 (0 + 1)
  have hcong := ConcreteCategory.congr_hom hcomm
    (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
  simp only [CategoryTheory.comp_apply] at hcong
  intro g
  rw [map_sub]
  -- First term: `normHom C ∘ ι = 0` (`kernel.condition`).
  have h1 : (normHom C).hom
      ((kernel.ι (normHom C)).hom
        (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
          (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
          ((CFT.Foundations.negDegSeamPullback
              (shiftDownShortComplex_shortExact A) 0 x hx :
              (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
          y g)) = 0 := by
    have hcomp : (normHom C).hom
        ((kernel.ι (normHom C)).hom
          (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
            (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
            ((CFT.Foundations.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) 0 x hx :
                (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
            y g))
        = (kernel.ι (normHom C) ≫ normHom C).hom
          (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
            (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
            ((CFT.Foundations.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) 0 x hx :
                (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
            y g) := rfl
    rw [hcomp, kernel.condition]
    rfl
  -- Second term: `normHom C (∂ u₀ g') = ∂ (normHom C ∘ u₀) g' = ∂ (Phi C 0 (tateNegCupCochain …))
  -- g'`
  -- which vanishes by `hcocycle`.
  have h2 : (normHom C).hom
      ((groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
        (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
        (fun j => g (Fin.natAdd 0 j))) = 0 := by
    have hstep : (normHom C).hom
        ((groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
          (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
          (fun j => g (Fin.natAdd 0 j)))
        = ((groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f (0 + 1)
            ((groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
              (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)))
            (fun j => g (Fin.natAdd 0 j)) := by
      rw [groupCohomology.cochainsMap_id_f_apply]; rfl
    rw [hstep, ← hcong, normHom_negDegSeamNaiveTargetLift0, hcocycle]
    rfl
  rw [h1, h2, sub_zero]

omit [Finite G] in
/-- **Acyclicity bridge: a `1`-cocycle of an `H¹`-acyclic representation is a
coboundary.**  If `H¹(G, M) = 0` (`IsZero (groupCohomology M 1)`), then every
inhomogeneous `1`-cocycle `z` (`∂z = 0`) is the differential of a degree-`0`
cochain.  This is the general reusable handle behind the R1 acyclicity-descent
route for the base-case seam primitive: applied to the (induced, hence
`H¹`-acyclic, `CFT.Foundations.isZero_groupCohomology_of_isInduced`) module
`ind C`, it turns the descent-obstruction cocycle into an `ind C` primitive.

The proof reads off exactness of the inhomogeneous-cochain complex at position `1`
from the vanishing of its degree-`1` homology
(`HomologicalComplex.exactAt_iff_isZero_homology`), transports it to the concrete
short complex `sc' 0 1 2`, and applies the `ModuleCat` element-wise exactness
criterion `ShortComplex.moduleCat_exact_iff`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): H¹-acyclicity ⇒ 1-cocycles are
-- coboundaries
theorem cocycle_isCoboundary_of_isZero_H1 (M : Rep k G)
    (hZ : CategoryTheory.Limits.IsZero (groupCohomology M 1))
    (z : (Fin 1 → G) → M)
    (hz : (groupCohomology.inhomogeneousCochains M).d 1 2 z = 0) :
    ∃ p : (Fin 0 → G) → M,
      (groupCohomology.inhomogeneousCochains M).d 0 1 p = z := by
  classical
  have hexact : (groupCohomology.inhomogeneousCochains M).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hZ
  have hsc : ((groupCohomology.inhomogeneousCochains M).sc' 0 1 2).Exact := by
    rw [← HomologicalComplex.exactAt_iff' (i := 0) (j := 1) (k := 2)]
    · exact hexact
    · simp
    · simp
  have hg : ((groupCohomology.inhomogeneousCochains M).sc' 0 1 2).g z = 0 := hz
  obtain ⟨p, hp⟩ := (ShortComplex.moduleCat_exact_iff _).1 hsc z hg
  exact ⟨p, hp⟩

-- Long proof (62 lines), the three questions: (1) necessary? Yes: `w'` is a cocycle because
-- `kernel.ι` is injective and `ι ∘ ∂w' = ∂(ι ∘ w') = ∂∂(lift) - ∂(cup)`, each term vanishing
-- (`d_comp_cochain`, the cocycle property of the cup). (2) lemma to extract? The pattern "descent
-- along a mono is a cocycle" recurs, but each instance is phrased on its own cochains; no closed
-- statement here has a second consumer. (3) suboptimal or circular? No.
open CFT.Foundations CategoryTheory.Limits in
/-- **The base-case seam descent cochain `w'` is an inhomogeneous 1-cocycle of
`shiftDown C`** (supporting lemma for the crux child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3`).

From the seam cup-cochain identity `hw'` — `ι ∘ w' = ι ∘ cup − ∂(lift)` with
`ι = kernel.ι (normHom C)`, `cup = tateNegOneCupCochain (shiftDown A) B (shiftDown C) … 1 r y`
and `lift = negDegSeamNaiveTargetLift0 …` an `ind C`-valued 0-cochain — the ambient
`ind C` differential of `ι ∘ w'` vanishes: `∂(ι ∘ cup) = ι ∘ ∂cup = 0` because the
cup cochain is a cocycle (`tateNegOneCupCochain_isCocycle`, with the norm-kernel
base `r` supplied by `negDegSeamPullback_zero_mem_kerN`), and `∂(∂ lift) = 0` by
`∂∂ = 0`.  Since `ι` is a monomorphism (`Rep.mono_iff_injective`), `∂w' = 0`.
This discharges the cocycle side condition needed to form the degree-1 Tate class
of `w'`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): seam descent
-- cocycle
theorem seamDescentCocycle_isCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y g)
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j))) :
    inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1 w' = 0 := by
  classical
  have hιinj : Function.Injective (kernel.ι (normHom C)).hom :=
    (Rep.mono_iff_injective (kernel.ι (normHom C))).1 inferInstance
  set ι := kernel.ι (normHom C) with hιdef
  -- cup cochain abbreviation and cocycle property
  set cup := tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
    (shiftDownPairingLeft A B C φ) 1
    ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
        (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y with hcupdef
  have hcup : (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1).hom cup = 0 := by
    rw [hcupdef]
    exact tateNegOneCupCochain_isCocycle (CFT.Foundations.shiftDown A) B
      (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) _
      (CFT.Foundations.negDegSeamPullback_zero_mem_kerN (shiftDownShortComplex_shortExact A) x hx)
      0 y hy
  set lift := negDegSeamNaiveTargetLift0 A B C φ x hx y hy with hliftdef
  -- naturality of d along ι
  have hnat := CFT.Foundations.d_comp_cochain ι w'
  rw [groupCohomology.inhomogeneousCochains.d_def,
    groupCohomology.inhomogeneousCochains.d_def] at hnat
  have hcw : ι.hom ∘ w' = fun g => ι.hom (w' g) := rfl
  rw [hcw, hw'] at hnat
  -- ∂ of the RHS is zero
  have hR : (inhomogeneousCochains.d (ind C) 1).hom
      (fun g => ι.hom (cup g)
          - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) lift
              (fun j => g (Fin.natAdd 0 j))) = 0 := by
    have hsub : (fun g => ι.hom (cup g)
          - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) lift
              (fun j => g (Fin.natAdd 0 j)))
        = (fun g => ι.hom (cup g))
          - (fun g => (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) lift
              (fun j => g (Fin.natAdd 0 j))) := rfl
    rw [hsub, map_sub]
    have ht1 : (inhomogeneousCochains.d (ind C) 1).hom (fun g => ι.hom (cup g)) = 0 := by
      exact d_cochain_comp_eq_zero (A := CFT.Foundations.shiftDown C) (B := ind C) ι (n := 1)
        cup hcup
    have hreidx : (fun (g : Fin (0 + 1) → G) =>
          (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) lift
            (fun j => g (Fin.natAdd 0 j)))
        = (fun (g : Fin (0 + 1) → G) =>
            (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) lift g) := by
      funext g
      congr 1
    have ht2 : (inhomogeneousCochains.d (ind C) 1).hom
        (fun g => (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) lift
          (fun j => g (Fin.natAdd 0 j))) = 0 := by
      rw [hreidx]
      rw [groupCohomology.inhomogeneousCochains.d_def]
      have hchange : (fun (g : Fin (0 + 1) → G) => (inhomogeneousCochains.d (ind C) 0).hom lift g)
          = (inhomogeneousCochains.d (ind C) 0).hom lift := rfl
      rw [hchange]
      have hdd := groupCohomology.inhomogeneousCochains.d_comp_d (A := ind C) (n := 0)
      have := congr($hdd lift)
      simpa using this
    rw [ht1, ht2, sub_zero]
  rw [hR] at hnat
  have hι0 : ι.hom (0 : (CFT.Foundations.shiftDown C)) = 0 := map_zero _
  funext g
  have h := congrFun hnat.symm g
  simp only [Function.comp_apply] at h
  exact hιinj (h.trans hι0.symm)

/-- **Additivity of the Tate cocycle class under cochain subtraction.**  For two
inhomogeneous `q`-cocycles `a, b` (`q ≥ 1`) whose difference `g ↦ a g - b g` is
again a cocycle, `[a - b] = [a] - [b]` in `Ĥᵍ`.  Proof: `cocyclesMk` is additive
(checked after the monomorphism `iCocycles`), and `π`, the Tate iso inverse are
`k`-linear, so `map_sub` distributes. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): additivity of the cocycle-class map
theorem tateCocycleClass_sub (B : Rep k G) (q : ℕ) [NeZero q]
    (a b : (Fin q → G) → B)
    (ha : inhomogeneousCochains.d B q a = 0)
    (hb : inhomogeneousCochains.d B q b = 0)
    (hab : inhomogeneousCochains.d B q (fun g => a g - b g) = 0) :
    tateCocycleClass B q (fun g => a g - b g) hab
      = tateCocycleClass B q a ha - tateCocycleClass B q b hb := by
  have hmk : groupCohomology.cocyclesMk (fun g => a g - b g) hab
      = groupCohomology.cocyclesMk a ha - groupCohomology.cocyclesMk b hb := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B q)).1 inferInstance
    rw [map_sub, groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk,
      groupCohomology.iCocycles_mk]
    rfl
  unfold tateCocycleClass
  rw [hmk]
  simp only [map_sub]

/-- **Cochain congruence for the Tate cocycle class** (literal-degree form).  If
two `q`-cocycles agree as cochains (`a = a'`) then their `Ĥᵍ` classes agree,
regardless of the (proof-irrelevant) cocycle witnesses. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): congruence of the cocycle-class map
theorem tateCocycleClass_congr_of_eq (B : Rep k G) (q : ℕ) [NeZero q]
    (a a' : (Fin q → G) → B)
    (ha : inhomogeneousCochains.d B q a = 0)
    (ha' : inhomogeneousCochains.d B q a' = 0)
    (h : a = a') :
    tateCocycleClass B q a ha = tateCocycleClass B q a' ha' := by
  subst h; rfl

/-- **Vanishing of a cocycle class from the class of its complementary difference.**
If `cup` and `w'` are `q`-cocycles (`q ≥ 1`) whose difference `d' = cup - w'` is again
a cocycle, and `[cup] = [d']`, then `[w'] = 0`.  Indeed `w' = cup - (cup - w')`, so by
cochain-class additivity (`tateCocycleClass_sub`) `[w'] = [cup] - [d'] = 0`.  Kept fully
abstract in the cochains so that callers avoid unfolding large explicit cup cochains
during defeq checks. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): class vanishing from a complementary difference
theorem tateCocycleClass_eq_zero_of_diff (B : Rep k G) (q : ℕ) [NeZero q]
    (cup w' : (Fin q → G) → B)
    (hcup : inhomogeneousCochains.d B q cup = 0)
    (hw' : inhomogeneousCochains.d B q w' = 0)
    (hd' : inhomogeneousCochains.d B q (fun g => cup g - w' g) = 0)
    (hcls : tateCocycleClass B q cup hcup
        = tateCocycleClass B q (fun g => cup g - w' g) hd') :
    tateCocycleClass B q w' hw' = 0 := by
  have hwe : (fun g => cup g - (cup g - w' g)) = w' := by
    funext g; exact sub_sub_cancel (cup g) (w' g)
  have hcancelcoc : inhomogeneousCochains.d B q (fun g => cup g - (cup g - w' g)) = 0 := by
    rw [hwe]; exact hw'
  calc tateCocycleClass B q w' hw'
      = tateCocycleClass B q (fun g => cup g - (cup g - w' g)) hcancelcoc :=
        tateCocycleClass_congr_of_eq B q w' (fun g => cup g - (cup g - w' g)) hw' hcancelcoc
          hwe.symm
    _ = tateCocycleClass B q cup hcup - tateCocycleClass B q (fun g => cup g - w' g) hd' :=
        tateCocycleClass_sub B q cup (fun g => cup g - w' g) hcup hd' hcancelcoc
    _ = 0 := by rw [hcls, sub_self]

open CFT.Foundations CategoryTheory.Limits in
/-- **The base-case seam cup cochain is an inhomogeneous 1-cocycle of `shiftDown C`.**
Named extraction of the `hcup` step of `seamDescentCocycle_isCocycle`: the cup
cochain `tateNegOneCupCochain (shiftDown A) B (shiftDown C) … 1 r y` (with base
`r = negDegSeamPullback … (fun _ => 1)`, whose coinvariant class vanishes by
`negDegSeamPullback_zero_mem_kerN`) is a `1`-cocycle by `tateNegOneCupCochain_isCocycle`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): seam cup cocycle
theorem seamDescentCupCochain_isCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1
      (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) 1
        ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
            (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y) = 0 :=
  tateNegOneCupCochain_isCocycle (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
    (shiftDownPairingLeft A B C φ) _
    (CFT.Foundations.negDegSeamPullback_zero_mem_kerN (shiftDownShortComplex_shortExact A) x hx)
    0 y hy

open CFT.Foundations CategoryTheory.Limits in
/-- **The seam “difference cochain” `d' = cup - w'` is an inhomogeneous 1-cocycle of
`shiftDown C`.**  Difference of the two `1`-cocycles `seamDescentCupCochain_isCocycle`
and `seamDescentCocycle_isCocycle`, via `map_sub` on the (linear) differential. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): seam difference
-- cocycle
theorem seamDescentDiffCochain_isCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y g)
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j))) :
    inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1
      (fun g =>
        tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
          (shiftDownPairingLeft A B C φ) 1
          ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
              (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y g
        - w' g) = 0 := by
  have hcup := seamDescentCupCochain_isCocycle A B C φ x hx y hy
  have hw'c := seamDescentCocycle_isCocycle A B C φ x hx y hy w' hw'
  set cup := tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
    (shiftDownPairingLeft A B C φ) 1
    ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
        (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y with hcupdef
  have hcup' : (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1).hom cup = 0 := hcup
  have hw'c' : (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1).hom w' = 0 := hw'c
  change (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1).hom (cup - w') = 0
  rw [map_sub, hcup', hw'c', sub_zero]

omit [Finite G] in
/-- `Phi` sends a homogeneous cochain with vanishing homogeneous differential to an
inhomogeneous cocycle (`Phi_homogD`). -/
private theorem d_Phi_eq_zero_of_isCocycle (C : Rep k G) (q : ℕ) {c : (Fin (q + 1) → G) → C}
    (hc : CFT.Cup.IsHomogeneous C c ∧ CFT.Cup.homogD C q c = 0) :
    inhomogeneousCochains.d C q (CFT.Cup.Phi C q c) = 0 := by
  have h := CFT.Cup.Phi_homogD C q _ hc.1
  rw [hc.2, map_zero] at h
  exact h.symm

open CFT.Foundations CategoryTheory.Limits in
/-- **The source `0`-cochain `q0 = Phi C 0 (tateNegCupCochain …)` of `C` is a
`0`-cocycle.**  This is the `hcocycle` step already used inside
`normHom_negDegSeamTargetLift0_descentObstruction`, extracted as a standalone lemma
so that the common `Ĥ⁰(C)` class `α` of the δ_C-cancellation can be formed: the
source cup `0`-cochain is a cocycle because `tateNegCupCochain … 1 x 0 (Psi …)` is a
homogeneous cocycle (`tateNegCupCochain_isCocycle`) and `Phi` is a chain map
(`Phi_homogD`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): source 0-cocycle
-- q0
theorem seamDescentH0Cochain_isCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    inhomogeneousCochains.d C 0
        (CFT.Cup.Phi C 0
          (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
            (CFT.Cup.Psi B ((1 + 1) + 0) y))) = 0 := by
  have hhom := tateNegCupCochain_isCocycle A B C φ 1 x hx 0
    (CFT.Cup.Psi B ((1 + 1) + 0) y)
    (CFT.Cup.isHomogeneous_Psi B ((1 + 1) + 0) y)
    (CFT.Cup.homogD_Psi_eq_zero B ((1 + 1) + 0) y hy)
  exact d_Phi_eq_zero_of_isCocycle C 0 hhom

open CFT.Foundations CategoryTheory.Limits in
/-- **The common `Ĥ⁰(C)` class `α` of the seam δ_C-cancellation.**  This is the
degree-`0` Tate class of `C` represented by the source `0`-cocycle
`q0 = Phi C 0 (tateNegCupCochain … 1 x 0 (Psi …))` — equivalently
`α = [normHom C · negDegSeamNaiveTargetLift0]` since `normHom C · naiveLift = q0`
(`normHom_negDegSeamNaiveTargetLift0`).  Both `[cup]` and `[cup - w']` are the image
of this SAME `α` under the norm-SES connecting map
`δ_C = TateCohomology.δ (shiftDownShortComplex_shortExact C) 0 : Ĥ⁰(C) → Ĥ¹(shiftDown C)`;
naming `α` concretely (independently of `cup`/`w'`) is what makes the two halves
genuinely independent, non-circular obligations. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): common
-- δ_C-preimage α
noncomputable def seamDescentH0Class (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    tateCohomology C 0 :=
  (CFT.Foundations.tateH0ToTateZero C).hom
    ((groupCohomology.π C 0).hom
      (groupCohomology.cocyclesMk
        (CFT.Cup.Phi C 0
          (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
            (CFT.Cup.Psi B ((1 + 1) + 0) y)))
        (seamDescentH0Cochain_isCocycle A B C φ x hx y hy)))

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
set_option linter.unusedDecidableInType false in
/-- **Cochain bridge `ι ∘ w' = d₀₁(P)` for the seam primitive** (helper for the
concrete norm-SES connecting-map computation, child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-2`).  Reindexes the degree-`0→1`
inhomogeneous differential of the `ind C`-primitive `P` (`∂P = ι ∘ w'`, `hP`)
through the low-degree comparison `groupCohomology.comp_d₀₁_eq`
(`(Fin 1 → G) → · ` vs `G → ·` via `Equiv.funUnique`), landing the seam identity in
the form `δ₀_apply` consumes: `ι ∘ (g ↦ w' (fun _ => g)) = d₀₁(ind C)(P •)`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, boundary seam deg 0→1); foundations:tate-les (Thm.
-- 1.12)
lemma seamPrimComp_eq_dZeroOne (C : Rep.{u} k G) [DecidableEq G]
    (P : (Fin 0 → G) → ind C)
    (w' : (Fin (0 + 1) → G) → shiftDown C)
    (hP : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    (kernel.ι (normHom C)).hom ∘ (fun g : G => w' (fun _ => g))
      = (groupCohomology.d₀₁ (ind C)).hom (P (fun _ => (1 : G))) := by
  have hsq := ConcreteCategory.congr_hom (groupCohomology.comp_d₀₁_eq (ind C)) P
  simp only [CategoryTheory.comp_apply] at hsq
  rw [hP] at hsq
  have hP0 : (groupCohomology.cochainsIso₀ (ind C)).hom.hom P = P (fun _ => (1 : G)) := by
    simp only [groupCohomology.cochainsIso₀, LinearEquiv.toModuleIso_hom,
      ModuleCat.hom_ofHom, LinearEquiv.coe_coe, LinearEquiv.funUnique_apply, Function.eval]
    congr 1
    exact Subsingleton.elim _ _
  rw [hP0] at hsq
  rw [hsq]
  funext g
  simp only [Function.comp_apply, groupCohomology.cochainsIso₁, Iso.symm_hom,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_coe,
    LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Equiv.funUnique_symm_apply]
  congr 1

/-- **A `G`-invariant element of `ind C` has its `normHom` image in the norm
subgroup `N·C = im (N_G : C → C)`** (reusable helper toward the P-threaded
`normHom_seam_mem_norm`, cup-…-3-1-2-4-2).

Invariance `(ind C).ρ g m = m` evaluated at the argument `g` forces
`m g = C.ρ g (m 1)` (via `g⁻¹ * g = 1`), so
`normHom C m = ∑_τ m τ = ∑_τ C.ρ τ (m 1) = N_G (m 1)`, exhibiting `m 1` as a
norm-preimage of `normHom C m`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): invariant ind-element ⇒ normHom ∈ N·C
lemma normHom_mem_norm_of_invariant (C : Rep.{u} k G)
    (m : ind C) (hm : m ∈ (ind C).ρ.invariants) :
    ∃ c : C, ∑ σ : G, C.ρ σ c = (normHom C).hom m := by
  refine ⟨m (1 : G), ?_⟩
  rw [normHom_hom_apply]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  -- `(ind C).ρ τ m = m`; evaluate at `τ` and use `τ⁻¹ * τ = 1`.
  have hτ := congr_fun (hm τ) τ
  simpa only [ind_ρ_apply, inv_mul_cancel] using hτ

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
set_option linter.unusedDecidableInType false in
/-- **`q := normHom C (P •)` is `G`-invariant** (child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-2`, connecting-map step 1).
Applying the equivariant norm `normHom C` to the seam identity `∂P = ι ∘ w'`
(`seamPrimComp_eq_dZeroOne` in `d₀₁` form) and using `normHom ∘ ι = 0`
(`kernel.condition`) gives `C.ρ g q - q = 0` for every `g`, i.e. `q ∈ Cᴳ`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, boundary seam deg 0→1): invariance of the norm-value
lemma normHom_seam_mem_invariants (C : Rep.{u} k G) [DecidableEq G]
    (P : (Fin 0 → G) → ind C)
    (w' : (Fin (0 + 1) → G) → shiftDown C)
    (hP : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    (normHom C).hom (P (fun _ => (1 : G))) ∈ C.ρ.invariants := by
  rw [Representation.mem_invariants]
  intro g
  have hx := seamPrimComp_eq_dZeroOne C P w' hP
  have hg := congr_fun hx.symm g
  simp only [groupCohomology.d₀₁_hom_apply, Function.comp_apply] at hg
  have hnorm := congrArg (normHom C).hom hg
  rw [map_sub, Rep.hom_comm_apply] at hnorm
  have hzero : (normHom C).hom ((kernel.ι (normHom C)).hom (w' (fun _ => g))) = 0 := by
    have : (normHom C).hom ((kernel.ι (normHom C)).hom (w' (fun _ => g)))
        = (kernel.ι (normHom C) ≫ normHom C).hom (w' (fun _ => g)) := rfl
    rw [this, kernel.condition]; rfl
  rw [hzero, sub_eq_zero] at hnorm
  exact hnorm

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
set_option linter.unusedDecidableInType false in
/-- **The reindexed seam cochain `g ↦ w' (fun _ => g)` is a `1`-cocycle of
`shiftDown C`** (child `profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-2`).
Immediate from the cochain bridge `seamPrimComp_eq_dZeroOne` and
`groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁` for the norm SES
`shiftDownShortComplex_shortExact C`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, boundary seam deg 0→1): 1-cocycle of shiftDown C
lemma seamPrim_mem_cocycles₁ (C : Rep.{u} k G) [DecidableEq G]
    (P : (Fin 0 → G) → ind C)
    (w' : (Fin (0 + 1) → G) → shiftDown C)
    (hP : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    (fun g : G => w' (fun _ => g)) ∈ groupCohomology.cocycles₁ (shiftDown C) :=
  groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ (shiftDownShortComplex_shortExact C)
    (seamPrimComp_eq_dZeroOne C P w' hP)

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
set_option linter.unusedDecidableInType false in
/-- **Generic form-bridge: `H1π` of the seam 1-cocycle `g ↦ w'(fun _ => g)` equals
`π ∘ cocyclesMk` of the inhomogeneous 1-cocycle `w'`** (deliverable of
`cup-13-5-2-3-2-2-3-1-2-1-1-1-3-1-2-2`).  Frame-independent: it depends only on the
norm-SES primitive datum `(C, P, w', hP)` (through the cocycle₁ witness
`seamPrim_mem_cocycles₁`) and the inhomogeneous 1-cocycle witness `hcw'` for `w'`.

Route (mathlib `LowDegree.lean`): `H1π A = (isoCocycles₁ A).inv ≫ π A 1`; the
representative identity `cocyclesMk₁_eq` rewrites `(isoCocycles₁ A).inv x` as
`cocyclesMk ((cochainsIso₁ A).inv x) _`; and `(cochainsIso₁ (shiftDown C)).inv`
applied to `g ↦ w'(fun _ => g)` is `w'` up to the `Fin 1` reindex
`(fun _ => v 0) = v` (`Subsingleton.elim`).  A `cocyclesMk` congruence then closes
it.  This is exactly the bridge needed to turn the `tateCocycleClass … w'` vanishing
(child `-1`) into the `H1π`-through-comparison-iso `hcls` hypothesis of
`exists_normImage_of_shiftDown_seamClass_zero`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1): H1π ↔ π∘cocyclesMk
-- form-bridge
lemma seamPrim_H1π_eq_π_cocyclesMk (C : Rep.{u} k G) [DecidableEq G]
    (P : (Fin 0 → G) → ind C)
    (w' : (Fin (0 + 1) → G) → shiftDown C)
    (hP : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 P
        = fun g => (kernel.ι (normHom C)).hom (w' g))
    (hcw' : inhomogeneousCochains.d (shiftDown C) 1 w' = 0) :
    (groupCohomology.H1π (shiftDown C)).hom
        ⟨fun g => w' (fun _ => g), seamPrim_mem_cocycles₁ C P w' hP⟩
      = (groupCohomology.π (shiftDown C) 1).hom (groupCohomology.cocyclesMk w' hcw') := by
  -- Underlying-function equality `(cochainsIso₁).inv (g ↦ w'(fun _=>g)) = w'`.
  have hval : (groupCohomology.cochainsIso₁ (shiftDown C)).inv.hom
        (fun g : G => w' (fun _ => g)) = w' := by
    funext v
    simp only [groupCohomology.cochainsIso₁, Iso.symm_inv, LinearEquiv.toModuleIso_hom,
      ModuleCat.hom_ofHom, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, Equiv.funUnique_apply]
    congr 1
    funext _
    exact congrArg v (Subsingleton.elim _ _)
  -- `H1π = isoCocycles₁.inv ≫ π`; rewrite the `isoCocycles₁.inv` representative via
  -- `cocyclesMk₁_eq`, then reduce to a `cocyclesMk` congruence on `hval`.
  rw [groupCohomology.H1π]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [← groupCohomology.cocyclesMk₁_eq (shiftDown C)
    (⟨fun g => w' (fun _ => g), seamPrim_mem_cocycles₁ C P w' hP⟩ :
      groupCohomology.cocycles₁ (shiftDown C))]
  congr 1
  apply (ModuleCat.mono_iff_injective
    (groupCohomology.iCocycles (shiftDown C) 1)).1 inferInstance
  rw [groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
  exact hval

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
set_option linter.unusedDecidableInType false in
/-- **Concrete norm-SES connecting-map computation `δ_C[q] = [w']`** (child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-2`; prerequisite for the
Tate-H⁰ crux `exists_normImage_eq_negDegSeamTargetLift0`).

For the norm short exact sequence of `C`
`0 → shiftDown C →[ι = kernel.ι (normHom C)] ind C →[normHom C] C → 0`
(`shiftDownShortComplex_shortExact C`), a degree-`0` `ind C`-primitive `P` of the
descent-obstruction `1`-cocycle `g ↦ ι (w' g)` (`∂P = ι ∘ w'`, `hP`) makes
`q := normHom C (P •)` a `G`-invariant `0`-cocycle of `C`
(`normHom_seam_mem_invariants`) and `g ↦ w' (fun _ => g)` a `1`-cocycle of
`shiftDown C` (`seamPrim_mem_cocycles₁`).  The Tate connecting map then sends the
degree-`0` Tate class of `q` — packaged through the norm-quotient identification
`tateCohomologyIsoNormQuotient C` (`Ĥ⁰(C) ≅ Cᴳ/N·C`), presented as
`cokernel.π (tateH0Norm C)` on `(H0Iso C).inv q` — to the degree-`1` Tate class of
`w'` — packaged through the positive comparison
`tateCohomologyIsoGroupCohomology (shiftDown C) 1` (`Ĥ¹ ≅ H¹`) on `H1π …`.

This is the LES connecting map made concrete: `P` is a chosen `ind C`-lift of the
class of `q` (`normHom C P• = q`) with `∂P = ι ∘ w'`, so `δ[q] = [w']`.  The
proof transports through the injective comparison `tateCohomologyIsoGroupCohomology`
using the degree-`0` seam interface `cokernelπ_comp_tateδ_zero` (which identifies
`TateCohomology.δ hS 0` with Mathlib's `groupCohomology.δ hS 0 1 rfl` across the two
representative isos) and the honest snake computation `groupCohomology.δ₀_apply`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, boundary seam deg 0→1); foundations:tate-les (Thm.
-- 1.12): connecting map on classes
theorem tateδ_shiftDownShortComplex_zero_seamPrim (C : Rep.{u} k G) [DecidableEq G]
    (P : (Fin 0 → G) → ind C)
    (w' : (Fin (0 + 1) → G) → shiftDown C)
    (hP : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) 0).hom
        ((tateCohomologyIsoNormQuotient C).inv.hom
          ((cokernel.π (tateH0Norm C)).hom
            ((groupCohomology.H0Iso C).inv.hom
              ⟨_, normHom_seam_mem_invariants C P w' hP⟩)))
      = (tateCohomologyIsoGroupCohomology (shiftDown C) 1).inv.hom
          ((groupCohomology.H1π (shiftDown C)).hom
            ⟨_, seamPrim_mem_cocycles₁ C P w' hP⟩) := by
  set hS := shiftDownShortComplex_shortExact C with hSdef
  set qBar : C.ρ.invariants := ⟨_, normHom_seam_mem_invariants C P w' hP⟩ with hqBar
  set hxeq := seamPrimComp_eq_dZeroOne C P w' hP with hxeqdef
  set iso := tateCohomologyIsoGroupCohomology (shiftDown C) 1 with hiso
  have hinj : Function.Injective iso.hom.hom :=
    (ModuleCat.mono_iff_injective _).1 (by rw [hiso]; infer_instance)
  apply hinj
  rw [ModuleCat.hom_inv_apply]
  have hy : (normHom C).hom (P (fun _ => (1 : G))) = (qBar : C) := rfl
  have hkey := ConcreteCategory.congr_hom (cokernelπ_comp_tateδ_zero hS)
    ((groupCohomology.H0Iso C).inv.hom qBar)
  simp only [CategoryTheory.comp_apply] at hkey
  have hδ := groupCohomology.δ₀_apply hS qBar (P (fun _ => (1 : G))) hy
    (fun g : G => w' (fun _ => g)) hxeq
  exact hkey.trans hδ

omit [Finite G] in
/-- **General-degree acyclicity bridge** (reusable helper; general-`(n+1)` analogue of
`cocycle_isCoboundary_of_isZero_H1`).  If `Hⁿ⁺¹(G, M) = 0` then every `(n+1)`-cocycle
`z` is a `∂ⁿ`-coboundary.  Reads off `ExactAt (n+1)` from
`HomologicalComplex.exactAt_iff_isZero_homology` and pulls back `z` through the
exact short complex `sc' n (n+1) (n+2)`.  Used by the general-`q` section-side
target-lift descent (`exists_negDegSeamTargetLiftQGen_section_shiftDownPrimitive`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): general-degree acyclicity bridge
theorem cocycle_isCoboundary_of_isZero_H (M : Rep k G) (n : ℕ)
    (hZ : CategoryTheory.Limits.IsZero (groupCohomology M (n + 1)))
    (z : (Fin (n + 1) → G) → M)
    (hz : (groupCohomology.inhomogeneousCochains M).d (n + 1) (n + 2) z = 0) :
    ∃ p : (Fin n → G) → M,
      (groupCohomology.inhomogeneousCochains M).d n (n + 1) p = z := by
  classical
  have hexact : (groupCohomology.inhomogeneousCochains M).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hZ
  have hsc : ((groupCohomology.inhomogeneousCochains M).sc' n (n + 1) (n + 2)).Exact := by
    rw [← HomologicalComplex.exactAt_iff' (i := n) (j := n + 1) (k := n + 2)]
    · exact hexact
    · simp
    · simp
  have hg : ((groupCohomology.inhomogeneousCochains M).sc' n (n + 1) (n + 2)).g z = 0 := hz
  obtain ⟨p, hp⟩ := (ShortComplex.moduleCat_exact_iff _).1 hsc z hg
  exact ⟨p, hp⟩

open CategoryTheory.Limits in
/-- **Norm-SES Tate connecting map is mono at degree 0** (prerequisite for the
crux `profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1`).  For the norm short
exact sequence `0 → shiftDown C →ᵢ ind C →N C → 0`
(`CFT.Foundations.shiftDownShortComplex_shortExact C`) the Tate connecting map at
degree `0`,
  `TateCohomology.δ (shiftDownShortComplex_shortExact C) 0 : Ĥ⁰(C) ⟶ Ĥ¹(shiftDown C)`,
is a monomorphism.  The middle term `(shiftDownShortComplex C).X₂ = ind C` is
induced (`CFT.Foundations.isInduced_ind C`), hence Tate-acyclic
(`CFT.Foundations.isZero_tateCohomology_of_isInduced`); so the preceding LES map
`Ĥ⁰(ind C) → Ĥ⁰(C)` has zero source and is therefore zero, and exactness of the
Tate LES at `Ĥ⁰(C)` (`TateCohomology.exact₃`) forces `δ` to be mono.  This
is exactly the injectivity of `δ` used by the crux assembly to conclude `[q] = 0`
from `δ[q] = 0`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): norm-SES Tate connecting map δ mono at degree 0
theorem tateδ_normSES_mono (C : Rep k G) :
    Mono (TateCohomology.δ
      (CFT.Foundations.shiftDownShortComplex_shortExact C) 0) := by
  -- `(shiftDownShortComplex C).X₂ = ind C` is induced, hence Tate-acyclic in degree 0.
  have hz : IsZero (tateCohomology
      (CFT.Foundations.shiftDownShortComplex C).X₂ 0) :=
    CFT.Foundations.isZero_tateCohomology_of_isInduced (CFT.Foundations.isInduced_ind C) 0
  -- Exactness `Ĥ⁰(ind C) --g--> Ĥ⁰(C) --δ--> Ĥ¹(shiftDown C)` with zero left object
  -- makes `g = 0`, whence `δ` is mono.
  exact (TateCohomology.exact₃
    (CFT.Foundations.shiftDownShortComplex_shortExact C) 0).mono_g (hz.eq_of_src _ _)

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
-- Long proof (60 lines), the three questions: (1) necessary? Yes: the vanishing class is
-- transported through injectivity of `TateCohomology.δ`, the norm-quotient iso and the cokernel
-- exactness to a norm preimage. (2) lemma to extract? Each step is a Foundations iso or Mathlib
-- exactness lemma; the rest is element bookkeeping. (3) suboptimal or circular? No.
set_option linter.unusedDecidableInType false in
/-- **Frame-independent seam Tate-H⁰ norm-class core** (shared prerequisite,
child `cup-13-5-2-3-2-2-3-1-2-1-1-1-3-1-1`).  Packages ONCE the frame-independent
homological assembly that both seam-target-lift Tate-H⁰ cruxes need —
`exists_normImage_eq_negDegSeamTargetLift0` (base) and
`exists_normImage_eq_negSeamTargetLiftM0'` ((-2,1)/index 0) — so the delicate
Tate-LES + class-transport plumbing is proved a single time.

Given a degree-`0` `ind C` primitive `P` of the descent-obstruction `1`-cocycle
`g ↦ ι (w' g)` (`∂P = ι ∘ w'`, `hP`) whose seam `1`-cocycle `g ↦ w' (fun _ => g)`
has ZERO class in `Ĥ¹(shiftDown C)` (`hcls`, encoded through the positive
comparison `tateCohomologyIsoGroupCohomology (shiftDown C) 1` on `H1π …` — exactly
the form produced by `tateδ_shiftDownShortComplex_zero_seamPrim`), the value
`q := normHom C (P •)` lies in the norm subgroup `N·C`, i.e. there is `c : C` with
`∑_σ ρ(σ) c = q`.

Assembly (frame-independent):
* (step 1) `q ∈ Cᴳ` (`normHom_seam_mem_invariants`), so `[q] ∈ Ĥ⁰(C)`, presented
  through `tateCohomologyIsoNormQuotient C` (`Ĥ⁰(C) ≅ Cᴳ/N·C`) on
  `cokernel.π (tateH0Norm C) ((H0Iso C).inv q)`;
* (step 2) `δ_C[q] = [w']` (`tateδ_shiftDownShortComplex_zero_seamPrim`), so `hcls`
  gives `δ_C[q] = 0`; `δ_C` mono (`tateδ_normSES_mono`) ⇒ `[q] = 0`;
* (step 3) `[q] = 0` unfolds through the injective `tateCohomologyIsoNormQuotient`
  to `cokernel.π (tateH0Norm C) ((H0Iso C).inv q) = 0`, i.e.
  `(H0Iso C).inv q ∈ range (tateH0Norm C)`; transporting back through the
  `H0Iso`/`normCoinvariantsToInvariants` bookkeeping and a coinvariant
  representative (`Coinvariants.mk_surjective`) produces `c` with `∑_σ ρ(σ) c = q`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): frame-independent seam Tate-H⁰ norm-class core
theorem exists_normImage_of_shiftDown_seamClass_zero (C : Rep.{u} k G) [DecidableEq G]
    (P : (Fin 0 → G) → ind C)
    (w' : (Fin (0 + 1) → G) → shiftDown C)
    (hP : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 P
        = fun g => (kernel.ι (normHom C)).hom (w' g))
    (hcls : (tateCohomologyIsoGroupCohomology (shiftDown C) 1).inv.hom
          ((groupCohomology.H1π (shiftDown C)).hom
            ⟨_, seamPrim_mem_cocycles₁ C P w' hP⟩) = 0) :
    ∃ c : C, ∑ σ : G, C.ρ σ c = (normHom C).hom (P (fun _ => (1 : G))) := by
  classical
  -- Step 2: `δ_C[q] = [w'] = 0`; `δ_C` mono ⇒ `[q] = 0`.
  have hδ : (TateCohomology.δ (shiftDownShortComplex_shortExact C) 0).hom
        ((tateCohomologyIsoNormQuotient C).inv.hom
          ((cokernel.π (tateH0Norm C)).hom
            ((groupCohomology.H0Iso C).inv.hom
              ⟨_, normHom_seam_mem_invariants C P w' hP⟩))) = 0 := by
    rw [tateδ_shiftDownShortComplex_zero_seamPrim C P w' hP]; exact hcls
  have hinjδ : Function.Injective (TateCohomology.δ (shiftDownShortComplex_shortExact C) 0).hom :=
    (ModuleCat.mono_iff_injective _).1 (tateδ_normSES_mono C)
  have hqzero : (tateCohomologyIsoNormQuotient C).inv.hom
        ((cokernel.π (tateH0Norm C)).hom
          ((groupCohomology.H0Iso C).inv.hom
            ⟨_, normHom_seam_mem_invariants C P w' hP⟩)) = 0 :=
    hinjδ (hδ.trans (map_zero _).symm)
  -- Step 3a: cancel the injective norm-quotient iso.
  have hcoker : (cokernel.π (tateH0Norm C)).hom
        ((groupCohomology.H0Iso C).inv.hom
          ⟨_, normHom_seam_mem_invariants C P w' hP⟩) = 0 :=
    ((ModuleCat.mono_iff_injective (tateCohomologyIsoNormQuotient C).inv).1 inferInstance)
      (hqzero.trans (map_zero _).symm)
  -- Step 3b: `(H0Iso C).inv q` lies in the range of the norm map `tateH0Norm C`.
  have hex := ShortComplex.exact_cokernel (tateH0Norm C)
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  have hmem : (groupCohomology.H0Iso C).inv.hom
        ⟨_, normHom_seam_mem_invariants C P w' hP⟩ ∈
      LinearMap.range (tateH0Norm C).hom := by
    rw [hex]; exact LinearMap.mem_ker.2 hcoker
  obtain ⟨h, hh⟩ := hmem
  -- Step 3c: transport back through `H0Iso`/`normCoinvariantsToInvariants`.
  have h7 : (normCoinvariantsToInvariants C).hom ((groupHomology.H0Iso C).hom.hom h)
      = ⟨_, normHom_seam_mem_invariants C P w' hP⟩ := by
    have htate : (tateH0Norm C).hom h
        = (groupCohomology.H0Iso C).inv.hom
            ((normCoinvariantsToInvariants C).hom
              ((groupHomology.H0Iso C).hom.hom h)) := by
      simp only [tateH0Norm, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [htate] at hh
    exact ((ModuleCat.mono_iff_injective (groupCohomology.H0Iso C).inv).1 inferInstance) hh
  obtain ⟨c, hc⟩ := Representation.Coinvariants.mk_surjective C.ρ
    ((groupHomology.H0Iso C).hom.hom h)
  refine ⟨c, ?_⟩
  -- Underlying-vector value of the norm on the coinvariant class of `c`.
  have hval : ((normCoinvariantsToInvariants C).hom
        (Representation.Coinvariants.mk C.ρ c) : C) = ∑ σ : G, C.ρ σ c := by
    have hcomp : ModuleCat.ofHom (Representation.Coinvariants.mk C.ρ) ≫
          normCoinvariantsToInvariants C ≫ ModuleCat.ofHom C.ρ.invariants.subtype
        = ModuleCat.ofHom (Representation.norm C.ρ) := by
      ext y; rfl
    have key := congrArg (fun m => (ModuleCat.Hom.hom m) c) hcomp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at key
    rw [show ((normCoinvariantsToInvariants C).hom
          (Representation.Coinvariants.mk C.ρ c) : C)
          = Representation.norm C.ρ c from key, Representation.norm,
      LinearMap.coe_sum, Finset.sum_apply]
  have step : (normCoinvariantsToInvariants C).hom (Representation.Coinvariants.mk C.ρ c)
      = ⟨_, normHom_seam_mem_invariants C P w' hP⟩ := by rw [hc]; exact h7
  have hcoe := congrArg (fun z : C.ρ.invariants => (z : C)) step
  rw [hval] at hcoe
  exact hcoe


/-- **Generic invariant lift of a degree-0 `ind C` primitive from a `C`-level norm
witness** (shared Tate-H⁰ core; child `cup-13-5-2-3-2-2-3-1-2-1-1-1-3`).  This is
the frame-independent invariant-lift construction underlying every seam
target-lift Tate-H⁰ core: given a degree-0 primitive `P : (Fin 0 → G) → ind C`
and a `C`-level norm witness `c` with `∑_σ ρ(σ) c = q := normHom C (P •)`
(the `q ∈ N·C` fact — the genuinely deep, frame-specific obstruction), the
induced element `c₀ := σ ↦ ρ(σ) c : ind C = Map(G, C)` is `G`-invariant and has
`normHom C c₀ = ∑_σ ρ(σ) c = q`.  Both the base-case `n = 1`/index-`1` frame
(`exists_ind_invariant_normHom_eq_negDegSeamTargetLift0`) and the `(-2,1)`/index-`0`
frame consume this lemma, so the invariant-lift plumbing is proved once here and
never re-derived; only the frame-specific `q ∈ N·C` crux differs between frames. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): invariant lift of a norm-witnessed seam primitive
theorem exists_ind_invariant_normHom_of_normImage (C : Rep k G)
    (P : (Fin 0 → G) → ind C)
    (h : ∃ c : C, ∑ σ : G, C.ρ σ c = (normHom C).hom (P (fun _ => (1 : G)))) :
    ∃ c₀ : ind C, (∀ g0 : G, (ind C).ρ g0 c₀ = c₀)
      ∧ (normHom C).hom c₀ = (normHom C).hom (P (fun _ => (1 : G))) := by
  obtain ⟨c, hc⟩ := h
  -- Induced invariant lift `c₀ := (σ ↦ ρ(σ) c) : ind C = Map(G, C)`.
  refine ⟨fun σ => C.ρ σ c, ?_, ?_⟩
  · -- `G`-invariance: `ρ_ind(g₀) c₀ (τ) = ρ(g₀) ρ(g₀⁻¹τ) c = ρ(τ) c = c₀ τ`.
    intro g0
    funext τ
    show (ind C).ρ g0 (fun σ => C.ρ σ c) τ = C.ρ τ c
    simp only [ind_ρ_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  · -- `normHom C c₀ = ∑_σ ρ(σ) c = q`.
    rw [normHom_hom_apply]
    exact hc


-- `hx`, `hy`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **The explicit target-seam cochain lift `u₀`, degree-0 base case, general `n = m+2`
(`p ≤ -2`) seam** (deliverable of `profinite-cup-1-1-1-1-3-1-3-4-1-2-1-1-2-1-p1`;
blueprint `cup:tate-explicit`, Prop. 2.14, case p ≤ -2, boundary i+N=0, q=0).
General-`n` analogue of the `n = 1` boundary lift `negDegSeamTargetLift0`: the
degree-`0` (`Fin 0`) `Ind_G C`-valued cochain lifting the source `0`-cochain
`Phi C 0 (tateNegCupCochain A B C φ ((m+2)+1) 0 x (Psi B (((m+2)+1)+0) y))` along
`normHom C`.  As in the general negative-degree case there is no `negSeamW`
split, so the lift is just the degree-`1` naive lift
`negDegSeamNaiveLift A B C φ (m+1) 0 x (Psi B (((m+2)+1)+0) y)` reduced to degree
`0` through the `Phi C 0` reindexing `Fin.partialProd`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=m+2): degree-0 lift
-- u₀
noncomputable def negDegSeamTargetLift0Gen (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0) :
    (Fin 0 → G) → ind C :=
  fun σ => negDegSeamNaiveLift A B C φ (m + 1) 0 (x : (Fin ((m + 2) + 1) → G) → A)
    (Psi B (((m + 2) + 1) + 0) y) (Fin.partialProd σ)

/-- **LIFT (1), degree-0 base case, general `n = m+2` (`p ≤ -2`) seam.**  `normHom C ∘ u₀`
equals the source `0`-cochain
`Phi C 0 (tateNegCupCochain A B C φ ((m+2)+1) 0 x (Psi …))`.  Immediate from
`normHom_negDegSeamNaiveLift` (the degree-`1` LIFT for naive param `m+1`)
reindexed by `Fin.partialProd` (the `Phi C 0` reduction). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=m+2): (1) LIFT (deg
-- 0)
theorem normHom_negDegSeamTargetLift0Gen (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
        (negDegSeamTargetLift0Gen A B C φ m x hx y hy)
      = Phi C 0
          (tateNegCupCochain A B C φ ((m + 2) + 1) 0 (x : (Fin ((m + 2) + 1) → G) → A)
            (Psi B (((m + 2) + 1) + 0) y)) := by
  funext σ
  rw [groupCohomology.cochainsMap_id_f_apply]
  have h := congrFun
    (normHom_negDegSeamNaiveLift A B C φ (m + 1) 0 (x : (Fin ((m + 2) + 1) → G) → A)
      (Psi B (((m + 2) + 1) + 0) y)) (Fin.partialProd σ)
  rw [groupCohomology.cochainsMap_id_f_apply] at h
  simpa [negDegSeamTargetLift0Gen, Phi] using h

-- `hx`, `hy`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **The explicit target-seam cochain lift `u`, general degree `q ≥ 1`, general
`n = m+2` (`p ≤ -2`) seam** (deliverable (u) of `profinite-cup-1-1-1-1-3-2-3-4-1`;
blueprint `cup:tate-explicit`, Prop. 2.14, case p ≤ -2, boundary i+N=0, general q).
General-`q` analogue of the degree-`0` boundary lift `negDegSeamTargetLift0Gen`:
the degree-`q` (`Fin q`) `Ind_G C`-valued cochain obtained by reducing the naive
degree-`(q+1)` lift `negDegSeamNaiveLift A B C φ m q x (Psi B ((m+2)+q) y)` to
degree `q` through the `Phi (ind C) q` reindexing (`Fin.partialProd`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=m+2): degree-q lift u
noncomputable def negDegSeamTargetLiftQGen (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (q : ℕ) [NeZero q]
    (y : (Fin ((m + 2) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + q) y = 0) :
    (Fin q → G) → ind C :=
  Phi (ind C) q
    (negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A) (Psi B ((m + 2) + q) y))

/-- **LIFT (1), general degree `q ≥ 1`, general `n = m+2` (`p ≤ -2`) seam.**
`normHom C ∘ u` equals the source `q`-cochain
`Phi C q (tateNegCupCochain A B C φ (m+2) q x (Psi B ((m+2)+q) y))`.  Immediate
from `normHom_negDegSeamNaiveLift` (the degree-`(q+1)` LIFT for naive param `m`)
evaluated pointwise on `Fin.partialProd σ` (the `Phi C q` reduction). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=m+2): (1) LIFT (deg
-- q)
theorem normHom_negDegSeamTargetLiftQGen (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (q : ℕ) [NeZero q]
    (y : (Fin ((m + 2) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + q) y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f q
        (negDegSeamTargetLiftQGen A B C φ m x hx q y hy)
      = Phi C q
          (tateNegCupCochain A B C φ (m + 2) q (x : (Fin (m + 2) → G) → A)
            (Psi B ((m + 2) + q) y)) := by
  funext σ
  rw [groupCohomology.cochainsMap_id_f_apply]
  have h := congrFun
    (normHom_negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A)
      (Psi B ((m + 2) + q) y)) (Fin.partialProd σ)
  rw [groupCohomology.cochainsMap_id_f_apply] at h
  simpa [negDegSeamTargetLiftQGen, Phi] using h

end NegDegSeamTargetLift

/-! ## The acyclicity-correction `Ind_G C` cocycle `h` for `δ ∈ I_G·A ∩ ker N_A`
(`cup-13-3-2-2-2-1-2-1-1-3`, blueprint `cup:tate-explicit`, Prop. 2.14, p = -1)

For `δ : A` with `N_A δ = 0` (`hδN`) and coinvariant class `0` (`hδI`, i.e.
`δ ∈ I_G·A`), the naive lift `L δ` (`negSeamNaiveLift`) satisfies
`normHom C ∘ (L δ) = tateNegOneCupCochain … δ y` (LIFT) but is **not** a cocycle:
`∂(L δ)` is the elementary shiftDown cochain `t ↦ φ(t·δ ⊗ y g)`
(`d_negSeamNaiveLift`).  Because `δ ∈ I_G·A`, this obstruction is a coboundary of
a *norm-vanishing* `Ind_G C` cochain `p` (`exists_negSeamAcyclicityPrimitive`,
the genuine acyclicity content — `Ind_G C` is Tate-acyclic, so the class
`δ̄ ∪ ȳ = 0` of `∂(L δ)` lifts to `0`).  Correcting by `p` gives the desired
cocycle `h := L δ − p`: `∂h = ∂(L δ) − ∂p = 0` and
`normHom C ∘ h = normHom C ∘ (L δ) − 0 = tateNegOneCupCochain … δ y`. -/

section NegSeamAcyclicityCocycle

open CFT.Foundations

/-- **Right translation on `Ind_G C`.**  For `s : G`, the map `x ↦ (t ↦ x (t·s))`
is a `G`-module endomorphism of `Ind_G C` (it commutes with the left action
`(σ·x)(τ) = σ·x(σ⁻¹τ)` because right multiplication commutes with left
multiplication).  It is the concrete device behind the explicit generator
primitive: it has the same norm as the identity (`normHom_indRightTranslate`) and,
as a cochain-level chain map, shifts the naive lift's differential in the `G`
argument. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): right translation on Ind_G C
noncomputable def indRightTranslate (C : Rep k G) (s : G) : ind C ⟶ ind C :=
  Rep.ofHom <| (LinearMap.funLeft k C (· * s)).intertwiningMap_of_isIntertwiningMap
    (indRep C) (indRep C) (by
      intro g x
      funext t
      simp only [indRep_apply, LinearMap.funLeft_apply, mul_assoc])

omit [Finite G] in
@[simp] lemma indRightTranslate_hom_apply (C : Rep k G) (s : G) (x : G → C) (t : G) :
    (indRightTranslate C s).hom x t = x (t * s) := rfl

/-- **`normHom` is right-translation invariant.**  `∑_t x(t·s) = ∑_t x(t)` by
reindexing `t ↦ t·s`.  Hence `q = R_s(L x) − L x` is norm-vanishing. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): normHom ∘ R_s = normHom
lemma normHom_indRightTranslate (C : Rep k G) (s : G) (x : ind C) :
    (normHom C).hom ((indRightTranslate C s).hom x) = (normHom C).hom x := by
  simp only [normHom_hom_apply, indRightTranslate_hom_apply]
  exact Fintype.sum_equiv (Equiv.mulRight s) _ _ (fun t => by simp)

-- Long proof (70 lines), the three questions: (1) necessary? Yes: for a generator `s·x − x` the
-- primitive is explicit: build the norm-vanishing `ind C` cochain `q`, pull it back pointwise along
-- `kernel.ι` (`hpex`), and check the differential through the mono (`hcomm`, `hcombo`). (2) lemma
-- to extract? Its base-case twin `exists_negSeamShiftDownPrimitive_generator0` runs the same steps
-- on `negSeamNaiveLift0`; unlike the span-induction skeleton (extracted as
-- `negSeam_elementaryLift_span_induction`), the explicit `q` differs in shape between the two, so
-- no common statement. (3) suboptimal or circular? No.
/-- **Generator case of the shiftDown coboundary core** (deliverable of
`cup-13-3-2-2-2-1-2-1-1-3-1-1-1`).  The elementary shiftDown obstruction for a
single augmentation-ideal generator `δ = A.ρ s x − x` is a coboundary.  The
generator automatically satisfies `∑ σ, A.ρ σ δ = 0` and `coinvariantsMk δ = 0`,
so no `hδN`/`hδI` hypotheses are needed here; this isolates the genuine
contracting-homotopy / Tate-acyclicity content of the primitive.  The general
statement `exists_negSeamShiftDownPrimitive` is reduced to this by linearity
(`Submodule.span_induction` on `δ ∈ Coinvariants.ker A.ρ`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): shiftDown coboundary, generator case
theorem exists_negSeamShiftDownPrimitive_generator (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (s : G) (x : A)
    (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0)
    (w' : (Fin (m + 2) → G) → shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
            (negSeamNaiveLift A B C φ m (A.ρ s x - x) y)) :
    ∃ p' : (Fin (m + 1) → G) → shiftDown C,
      (groupCohomology.inhomogeneousCochains (shiftDown C)).d (m + 1) (m + 2) p'
        = w' := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  have hι_inj : Function.Injective (kernel.ι (normHom C)).hom :=
    (Rep.mono_iff_injective (kernel.ι (normHom C))).1 inferInstance
  -- The explicit norm-vanishing `Ind_G C` primitive `q = R_s(L x) − L x`.
  set q : (Fin (m + 1) → G) → ind C :=
    fun σ => (indRightTranslate C s).hom (negSeamNaiveLift A B C φ m x y σ)
      - negSeamNaiveLift A B C φ m x y σ with hq
  -- `q σ` is norm-vanishing, since `R_s` preserves the norm.
  have hqker : ∀ σ : Fin (m + 1) → G, (normHom C).hom (q σ) = 0 := by
    intro σ
    rw [hq]
    simp only [map_sub, normHom_indRightTranslate, sub_self]
  -- Lift each `q σ` into `shiftDown C` along the mono `kernel.ι (normHom C)`.
  have hpex : ∀ σ : Fin (m + 1) → G, ∃ w : shiftDown C,
      (kernel.ι (normHom C)).hom w = q σ := fun σ => negSeam_exact hS (hqker σ)
  choose p' hp'pt using hpex
  refine ⟨p', ?_⟩
  -- Key differential identity in `Ind_G C`: `∂q = ∂(L δ)`, `δ = A.ρ s x − x`.
  have hdq : (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2) q
      = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (negSeamNaiveLift A B C φ m (A.ρ s x - x) y) := by
    -- Naturality of the differential in the chain map `cochainsMap R_s`.
    have hRs := ConcreteCategory.congr_hom
      ((groupCohomology.cochainsMap (MonoidHom.id G) (indRightTranslate C s) :
          groupCohomology.inhomogeneousCochains (ind C) ⟶
            groupCohomology.inhomogeneousCochains (ind C)).comm (m + 1) (m + 2))
      (negSeamNaiveLift A B C φ m x y)
    simp only [CategoryTheory.comp_apply] at hRs
    rw [groupCohomology.cochainsMap_id_f_apply, groupCohomology.cochainsMap_id_f_apply] at hRs
    rw [hq]
    change (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
        ((indRightTranslate C s).hom ∘ negSeamNaiveLift A B C φ m x y
          - negSeamNaiveLift A B C φ m x y)
      = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (negSeamNaiveLift A B C φ m (A.ρ s x - x) y)
    rw [map_sub, hRs]
    funext g
    simp only [Pi.sub_apply, Function.comp_apply]
    rw [d_negSeamNaiveLift A B C φ m x y hy g,
        d_negSeamNaiveLift A B C φ m (A.ρ s x - x) y hy g]
    funext t
    change φ.hom (A.ρ (t * s) x ⊗ₜ[k] (y g)) - φ.hom (A.ρ t x ⊗ₜ[k] (y g))
      = φ.hom (A.ρ t (A.ρ s x - x) ⊗ₜ[k] (y g))
    rw [map_sub, TensorProduct.sub_tmul, map_sub, map_mul, Module.End.mul_apply]
  -- Conclude `∂p' = w'` by injectivity of the mono `kernel.ι (normHom C)`.
  have hcomm := ConcreteCategory.congr_hom
    ((groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (ind C)).comm (m + 1) (m + 2)) p'
  simp only [CategoryTheory.comp_apply] at hcomm
  rw [groupCohomology.cochainsMap_id_f_apply, groupCohomology.cochainsMap_id_f_apply] at hcomm
  -- `∂(kernel.ι ∘ p') = ∂(L δ)` in `ind C`, from `hdq` and `kernel.ι ∘ p' = q`.
  have hqp : (fun σ => (kernel.ι (normHom C)).hom (p' σ)) = q := funext hp'pt
  have hcombo : (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
        (fun σ => (kernel.ι (normHom C)).hom (p' σ))
      = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (negSeamNaiveLift A B C φ m (A.ρ s x - x) y) := by
    rw [hqp]; exact hdq
  funext g
  apply hι_inj
  have h := congrFun hcomm g
  simp only [Function.comp_apply] at h
  calc (kernel.ι (normHom C)).hom
        ((groupCohomology.inhomogeneousCochains (shiftDown C)).d (m + 1) (m + 2) p' g)
      = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (fun σ => (kernel.ι (normHom C)).hom (p' σ)) g := h.symm
    _ = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (negSeamNaiveLift A B C φ m (A.ρ s x - x) y) g := congrFun hcombo g
    _ = (kernel.ι (normHom C)).hom (w' g) := (congrFun hw' g).symm

-- Long proof (72 lines), the three questions: (1) necessary? Yes: extracted in this pass from the
-- twins `exists_negSeamShiftDownPrimitive` / `…0` (142 + 130 lines → this lemma + two short calls);
-- it is a span induction with four cases, each a mono-uniqueness argument. (2) lemma to extract?
-- `hnorm` (the norm vanishes on `I_G·A`) is general, but stated here once; it has no other
-- consumer. (3) suboptimal or circular? No.
/-- **Span-induction skeleton of the shiftDown acyclicity cores** (shared by
`exists_negSeamShiftDownPrimitive` and `exists_negSeamShiftDownPrimitive0`).  Let `Q` be a
`k`-submodule-like property of `shiftDown C`-valued cochains on an index type `I`.  If every lift
`v` along `kernel.ι (normHom C)` of an *elementary generator* obstruction
`g ↦ (t ↦ φ(t·(s·x − x) ⊗ y g))` satisfies `Q`, then so does every lift of the obstruction of any
`δ ∈ I_G·A = Coinvariants.ker A.ρ`.  The lift is unique (`kernel.ι` is mono) and `k`-linear in
`δ`, and every such obstruction lifts because `N_A` vanishes on `I_G·A`. -/
private theorem negSeam_elementaryLift_span_induction (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    {I : Type*} (y : I → B) (Q : (I → shiftDown C) → Prop) (hQ0 : Q 0)
    (hQadd : ∀ v w, Q v → Q w → Q (v + w)) (hQsmul : ∀ (c : k) v, Q v → Q (c • v))
    (hgen : ∀ (s : G) (x : A) (v : I → shiftDown C),
      (fun g => (kernel.ι (normHom C)).hom (v g)) =
        (fun g t => φ.hom (A.ρ t (A.ρ s x - x) ⊗ₜ[k] y g)) → Q v)
    {δ : A} (hδ : δ ∈ Representation.Coinvariants.ker A.ρ) (v : I → shiftDown C)
    (hv : (fun g => (kernel.ι (normHom C)).hom (v g)) =
      fun g t => φ.hom (A.ρ t δ ⊗ₜ[k] y g)) :
    Q v := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  -- The kernel inclusion is injective (it is a mono in `Rep k G`).
  have hι_inj : Function.Injective (kernel.ι (normHom C)).hom :=
    (Rep.mono_iff_injective (kernel.ι (normHom C))).1 inferInstance
  -- Norm-vanishing on `I_G·A = Coinvariants.ker A.ρ` (each generator reindexes to `0`).
  have hnorm : ∀ z : A, z ∈ Representation.Coinvariants.ker A.ρ →
      ∑ σ : G, A.ρ σ z = 0 := by
    intro z hz
    have hz0 : A.ρ.norm z = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨⟨g, v⟩, rfl⟩
        simp only [map_sub, Representation.norm_self_apply, sub_self]
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro c a _ ha; rw [map_smul, ha, smul_zero]
    have hnormeq : A.ρ.norm z = ∑ σ : G, A.ρ σ z := LinearMap.sum_apply _ _ _
    rw [← hnormeq, hz0]
  -- The obstruction of every `d ∈ I_G·A` lifts along `kernel.ι (normHom C)`.
  have hlift : ∀ d ∈ Representation.Coinvariants.ker A.ρ, ∃ w : I → shiftDown C,
      (fun g => (kernel.ι (normHom C)).hom (w g)) =
        fun g t => φ.hom (A.ρ t d ⊗ₜ[k] y g) := by
    intro d hd
    have hex : ∀ g : I, ∃ w : shiftDown C,
        (kernel.ι (normHom C)).hom w = fun t => φ.hom (A.ρ t d ⊗ₜ[k] y g) := by
      intro g
      have h0 : (normHom C).hom (fun t => φ.hom (A.ρ t d ⊗ₜ[k] y g)) = 0 := by
        rw [normHom_hom_apply]
        change ∑ t : G, φ.hom (A.ρ t d ⊗ₜ[k] (y g)) = 0
        rw [← map_sum, ← TensorProduct.sum_tmul, hnorm d hd, TensorProduct.zero_tmul, map_zero]
      exact negSeam_exact hS h0
    choose w hw using hex
    exact ⟨w, funext hw⟩
  -- Induct on `δ ∈ span {s·x − x}`, the lift being unique by injectivity of `kernel.ι`.
  refine Submodule.span_induction (p := fun d _ => ∀ v : I → shiftDown C,
      (fun g => (kernel.ι (normHom C)).hom (v g)) =
        (fun g t => φ.hom (A.ρ t d ⊗ₜ[k] y g)) → Q v) ?_ ?_ ?_ ?_ hδ v hv
  · rintro _ ⟨⟨s, x⟩, rfl⟩
    exact hgen s x
  · intro v hv
    have hv0 : v = 0 := by
      funext g
      apply hι_inj
      rw [congrFun hv g, Pi.zero_apply, map_zero]
      funext t
      change φ.hom (A.ρ t 0 ⊗ₜ[k] (y g)) = 0
      rw [map_zero, TensorProduct.zero_tmul, map_zero]
    rw [hv0]
    exact hQ0
  · intro a b ha hb hPa hPb v hv
    obtain ⟨wa, hwa⟩ := hlift a ha
    obtain ⟨wb, hwb⟩ := hlift b hb
    have hvsum : v = wa + wb := by
      funext g
      apply hι_inj
      rw [congrFun hv g, Pi.add_apply, map_add, congrFun hwa g, congrFun hwb g]
      funext t
      rw [Pi.add_apply]
      simp only [map_add, TensorProduct.add_tmul]
    rw [hvsum]
    exact hQadd _ _ (hPa wa hwa) (hPb wb hwb)
  · intro c a ha hPa v hv
    obtain ⟨wa, hwa⟩ := hlift a ha
    have hvsmul : v = c • wa := by
      funext g
      apply hι_inj
      rw [congrFun hv g, Pi.smul_apply, map_smul, congrFun hwa g]
      funext t
      rw [Pi.smul_apply]
      rw [map_smul, ← TensorProduct.smul_tmul', map_smul]
    rw [hvsmul]
    exact hQsmul c _ (hPa wa hwa)

-- `hδN`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **Acyclicity content, isolated in `shiftDown C`.**  The elementary shiftDown
cochain `w'` lifting the obstruction `∂(L δ)` along `kernel.ι (normHom C)` is a
coboundary in the `shiftDown C` inhomogeneous-cochain complex.

This is the *mathematical core* of the acyclicity primitive: `w'` is a
`(m+2)`-cocycle whose class equals `δ̄ ∪ ȳ = 0` in `H^{m+2}(shiftDown C)`
(because `δ̄ = 0` in `Ĥ⁻¹(A) = ker N_A / I_G·A`, from `hδI`), hence a coboundary.
The surrounding norm-vanishing / `Ind_G C` bookkeeping of
`exists_negSeamAcyclicityPrimitive` is discharged by the glue below; only this
coboundary statement remains. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): shiftDown coboundary core
theorem exists_negSeamShiftDownPrimitive (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0)
    (w' : (Fin (m + 2) → G) → shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
            (negSeamNaiveLift A B C φ m δ y)) :
    ∃ p' : (Fin (m + 1) → G) → shiftDown C,
      (groupCohomology.inhomogeneousCochains (shiftDown C)).d (m + 1) (m + 2) p'
        = w' := by
  classical
  have hmem : δ ∈ Representation.Coinvariants.ker A.ρ := by
    rw [← Representation.Coinvariants.mk_eq_zero (ρ := A.ρ)]
    exact hδI
  -- `negSeam_elementaryLift_span_induction` with `Q v := v` is a `shiftDown C` coboundary.
  refine negSeam_elementaryLift_span_induction A B C φ y
    (fun v => ∃ p' : (Fin (m + 1) → G) → shiftDown C,
      (groupCohomology.inhomogeneousCochains (shiftDown C)).d (m + 1) (m + 2) p' = v)
    ?_ ?_ ?_ ?_ hmem w' ?_
  · exact ⟨0, map_zero _⟩
  · rintro _ _ ⟨pa, rfl⟩ ⟨pb, rfl⟩
    exact ⟨pa + pb, map_add _ _ _⟩
  · rintro c _ ⟨pa, rfl⟩
    exact ⟨c • pa, map_smul _ _ _⟩
  · exact fun s x u hu => exists_negSeamShiftDownPrimitive_generator A B C φ m s x y hy u
      (hu.trans (funext fun g => (d_negSeamNaiveLift A B C φ m _ y hy g).symm))
  · exact hw'.trans (funext fun g => d_negSeamNaiveLift A B C φ m δ y hy g)

-- Long proof (53 lines), the three questions: (1) necessary? Yes: glue: the obstruction lies in
-- `ker normHom`, lifts pointwise to `shiftDown C` (`w'`), has a shiftDown primitive
-- (`exists_negSeamShiftDownPrimitive`), whose image under `kernel.ι` is the norm-vanishing
-- primitive. (2) lemma to extract? Base-case twin of `exists_negSeamAcyclicityPrimitive0`, on a
-- different lift; the shared core is already extracted. (3) suboptimal or circular? No.
/-- **Acyclicity primitive (existence).**  For `δ ∈ I_G·A ∩ ker N_A`, the
coboundary obstruction `∂(L δ)` of the naive lift is the differential of a
*norm-vanishing* `Ind_G C` cochain `p` (`(normHom C) (p σ) = 0` for all `σ`).

This is the genuine acyclicity content of the crux: `∂(L δ)` is, via
`d_negSeamNaiveLift`, the elementary shiftDown cochain `t ↦ φ(t·δ ⊗ y g)`, a
shiftDown cocycle whose class equals `δ̄ ∪ ȳ = 0` in `H^{m+2}(shiftDown C)`
because `δ̄ = 0` in `Ĥ⁻¹(A) = ker N_A / I_G·A` (from `hδI`); since `Ind_G C` is
Tate-acyclic (`isZero_tateCohomology_ind_full`), this coboundary lifts to a
norm-vanishing `Ind_G C` cochain.  The `shiftDown C` coboundary core is
`exists_negSeamShiftDownPrimitive`; the glue below discharges the norm-vanishing
and differential bookkeeping. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): acyclicity primitive
theorem exists_negSeamAcyclicityPrimitive (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    ∃ p : (Fin (m + 1) → G) → ind C,
      (∀ σ : Fin (m + 1) → G, (normHom C).hom (p σ) = 0) ∧
      (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2) p
        = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
            (negSeamNaiveLift A B C φ m δ y) := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  -- (R1) The obstruction `∂(L δ) g = (t ↦ φ(t·δ ⊗ y g))` lies in `ker (normHom C)`:
  -- its norm is `∑ₜ φ(t·δ ⊗ y g) = φ((∑ₜ t·δ) ⊗ y g) = φ(0 ⊗ y g) = 0` (uses `hδN`).
  have hker : ∀ g : Fin (m + 2) → G,
      (normHom C).hom
          ((groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
            (negSeamNaiveLift A B C φ m δ y) g) = 0 := by
    intro g
    rw [d_negSeamNaiveLift A B C φ m δ y hy g, normHom_hom_apply]
    change ∑ t : G, φ.hom (A.ρ t δ ⊗ₜ[k] (y g)) = 0
    rw [← map_sum, ← TensorProduct.sum_tmul, hδN, TensorProduct.zero_tmul, map_zero]
  -- Lift each `∂(L δ) g` to `shiftDown C` along `kernel.ι (normHom C)` (module exactness).
  have hw'exists : ∀ g : Fin (m + 2) → G, ∃ w : shiftDown C,
      (kernel.ι (normHom C)).hom w
        = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
            (negSeamNaiveLift A B C φ m δ y) g := by
    intro g
    exact negSeam_exact hS (hker g)
  choose w' hw'pt using hw'exists
  -- (R2) `w'` is a coboundary in the `shiftDown C` complex (the acyclicity core).
  obtain ⟨p', hp'⟩ :=
    exists_negSeamShiftDownPrimitive A B C φ m δ hδN hδI y hy w' (funext hw'pt)
  -- Push the primitive back into `ind C` through `kernel.ι (normHom C)`.
  have hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
      = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (negSeamNaiveLift A B C φ m δ y) := funext hw'pt
  refine ⟨fun σ => (kernel.ι (normHom C)).hom (p' σ), ?_, ?_⟩
  · -- `normHom C ∘ kernel.ι (normHom C) = 0`, so the corrected cochain norm-vanishes.
    intro σ
    have hcomp : (normHom C).hom ((kernel.ι (normHom C)).hom (p' σ))
        = (kernel.ι (normHom C) ≫ normHom C).hom (p' σ) := rfl
    rw [hcomp, kernel.condition]
    rfl
  · -- Naturality of the differential in the coefficient morphism `kernel.ι (normHom C)`.
    have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (ind C)).comm (m + 1) (m + 2)
    have h := ConcreteCategory.congr_hom hcomm p'
    simp only [CategoryTheory.comp_apply] at h
    -- `(cochainsMap id (kernel.ι)).f i c` is defeq to `fun g => kernel.ι (c g)`.
    calc (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
            (fun σ => (kernel.ι (normHom C)).hom (p' σ))
        = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
            ((groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (m + 1)
              p') := rfl
      _ = (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (m + 2)
            ((groupCohomology.inhomogeneousCochains (shiftDown C)).d (m + 1) (m + 2) p') := h
      _ = (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (m + 2) w' := by
            rw [hp']
      _ = (fun g => (kernel.ι (normHom C)).hom (w' g)) := rfl
      _ = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
            (negSeamNaiveLift A B C φ m δ y) := hw'

/-- **Acyclicity primitive** (chosen witness of `exists_negSeamAcyclicityPrimitive`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch)
noncomputable def negSeamAcyclicityPrimitive (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (Fin (m + 1) → G) → ind C :=
  (exists_negSeamAcyclicityPrimitive A B C φ m δ hδN hδI y hy).choose

/-- **Acyclicity-correction cocycle `h := L δ − p`.**  The explicit `Ind_G C`
cochain fixing the LIFT/DESCENT tension: it is an `Ind_G C` cocycle
(`d_negSeamAcyclicityCocycle`) that lifts `tateNegOneCupCochain … δ y` along
`normHom C` (`normHom_negSeamAcyclicityCocycle`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): acyclicity-correction cocycle h
noncomputable def negSeamAcyclicityCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (Fin (m + 1) → G) → ind C :=
  negSeamNaiveLift A B C φ m δ y - negSeamAcyclicityPrimitive A B C φ m δ hδN hδI y hy

/-- **(i) `h` is a cocycle.**  `∂h = ∂(L δ) − ∂p = 0`, since `∂p = ∂(L δ)` by the
defining property of the acyclicity primitive `p`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): (i) ∂h = 0
theorem d_negSeamAcyclicityCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
        (negSeamAcyclicityCocycle A B C φ m δ hδN hδI y hy) = 0 := by
  have hpd : (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
        (negSeamAcyclicityPrimitive A B C φ m δ hδN hδI y hy)
      = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (negSeamNaiveLift A B C φ m δ y) :=
    (exists_negSeamAcyclicityPrimitive A B C φ m δ hδN hδI y hy).choose_spec.2
  rw [negSeamAcyclicityCocycle, map_sub, hpd, sub_self]

/-- **(ii) `h` lifts `tateNegOneCupCochain … δ y`.**
`normHom C ∘ h = normHom C ∘ (L δ) − normHom C ∘ p = tateNegOneCupCochain … δ y − 0`,
since `p` is norm-vanishing and `L δ` lifts `tateNegOneCupCochain … δ y`
(`normHom_negSeamNaiveLift`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): (ii) normHom ∘ h = cochain(δ)
theorem normHom_negSeamAcyclicityCocycle (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f (m + 1)
        (negSeamAcyclicityCocycle A B C φ m δ hδN hδI y hy)
      = tateNegOneCupCochain A B C φ (m + 1) δ y := by
  have hp0 : ∀ σ : Fin (m + 1) → G, (normHom C).hom
      (negSeamAcyclicityPrimitive A B C φ m δ hδN hδI y hy σ) = 0 :=
    (exists_negSeamAcyclicityPrimitive A B C φ m δ hδN hδI y hy).choose_spec.1
  have hp : (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f (m + 1)
      (negSeamAcyclicityPrimitive A B C φ m δ hδN hδI y hy) = 0 := by
    funext σ
    dsimp only
    exact hp0 σ
  rw [negSeamAcyclicityCocycle, map_sub, normHom_negSeamNaiveLift, hp, sub_zero]

/-! ### Degree-0 (`Fin 0`) base case of the acyclicity primitive family
(`cup-13-4-2-2-1-1-1-1-2`, blueprint `cup:tate-explicit`, Prop. 2.14, p = -1)

The `m`-generic `negSeamNaiveLift` / `exists_negSeamShiftDownPrimitive` /
`exists_negSeamAcyclicityPrimitive` family produces an `Ind_G C` cochain of
degree `m + 1 ≥ 1` (consuming an `(m + 2)`-cocycle `y`, degree ≥ 2).  The
`p = -1, q = 1` seam needs the **base case**: the degree-`0` (`Fin 0`) primitive
built from the degree-0 naive lift `negSeamNaiveLift0` and a `1`-cocycle `y`.
The proofs below mirror the `m`-generic ones verbatim under the index
substitution `m + 1 ↦ 0`, `m + 2 ↦ 1`, `negSeamNaiveLift … m ↦ negSeamNaiveLift0`
(the `m`-indexing cannot express `m + 1 = 0`). -/

-- Long proof (63 lines), the three questions: (1) necessary? Yes: base-case twin of
-- `exists_negSeamShiftDownPrimitive_generator` (explicit norm-vanishing cochain, pointwise
-- pull-back, differential through the mono). (2) lemma to extract? See the twin: the explicit
-- cochains differ in shape. (3) suboptimal or circular? No.
/-- **Generator case of the shiftDown coboundary core, base case** (degree-0
analogue of `exists_negSeamShiftDownPrimitive_generator`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): shiftDown coboundary, generator case
-- (deg 0)
theorem exists_negSeamShiftDownPrimitive_generator0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (s : G) (x : A)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0)
    (w' : (Fin 1 → G) → shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
            (negSeamNaiveLift0 A B C φ (A.ρ s x - x) y)) :
    ∃ p' : (Fin 0 → G) → shiftDown C,
      (groupCohomology.inhomogeneousCochains (shiftDown C)).d 0 1 p'
        = w' := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  have hι_inj : Function.Injective (kernel.ι (normHom C)).hom :=
    (Rep.mono_iff_injective (kernel.ι (normHom C))).1 inferInstance
  set q : (Fin 0 → G) → ind C :=
    fun σ => (indRightTranslate C s).hom (negSeamNaiveLift0 A B C φ x y σ)
      - negSeamNaiveLift0 A B C φ x y σ with hq
  have hqker : ∀ σ : Fin 0 → G, (normHom C).hom (q σ) = 0 := by
    intro σ
    rw [hq]
    simp only [map_sub, normHom_indRightTranslate, sub_self]
  have hpex : ∀ σ : Fin 0 → G, ∃ w : shiftDown C,
      (kernel.ι (normHom C)).hom w = q σ := fun σ => negSeam_exact hS (hqker σ)
  choose p' hp'pt using hpex
  refine ⟨p', ?_⟩
  have hdq : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 q
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (negSeamNaiveLift0 A B C φ (A.ρ s x - x) y) := by
    have hRs := ConcreteCategory.congr_hom
      ((groupCohomology.cochainsMap (MonoidHom.id G) (indRightTranslate C s) :
          groupCohomology.inhomogeneousCochains (ind C) ⟶
            groupCohomology.inhomogeneousCochains (ind C)).comm 0 1)
      (negSeamNaiveLift0 A B C φ x y)
    simp only [CategoryTheory.comp_apply] at hRs
    rw [groupCohomology.cochainsMap_id_f_apply, groupCohomology.cochainsMap_id_f_apply] at hRs
    rw [hq]
    change (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
        ((indRightTranslate C s).hom ∘ negSeamNaiveLift0 A B C φ x y
          - negSeamNaiveLift0 A B C φ x y)
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (negSeamNaiveLift0 A B C φ (A.ρ s x - x) y)
    rw [map_sub, hRs]
    funext g
    simp only [Pi.sub_apply, Function.comp_apply]
    rw [d_negSeamNaiveLift0 A B C φ x y hy g,
        d_negSeamNaiveLift0 A B C φ (A.ρ s x - x) y hy g]
    funext t
    change φ.hom (A.ρ (t * s) x ⊗ₜ[k] (y g)) - φ.hom (A.ρ t x ⊗ₜ[k] (y g))
      = φ.hom (A.ρ t (A.ρ s x - x) ⊗ₜ[k] (y g))
    rw [map_sub, TensorProduct.sub_tmul, map_sub, map_mul, Module.End.mul_apply]
  have hcomm := ConcreteCategory.congr_hom
    ((groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (ind C)).comm 0 1) p'
  simp only [CategoryTheory.comp_apply] at hcomm
  rw [groupCohomology.cochainsMap_id_f_apply, groupCohomology.cochainsMap_id_f_apply] at hcomm
  have hqp : (fun σ => (kernel.ι (normHom C)).hom (p' σ)) = q := funext hp'pt
  have hcombo : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
        (fun σ => (kernel.ι (normHom C)).hom (p' σ))
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (negSeamNaiveLift0 A B C φ (A.ρ s x - x) y) := by
    rw [hqp]; exact hdq
  funext g
  apply hι_inj
  have h := congrFun hcomm g
  simp only [Function.comp_apply] at h
  calc (kernel.ι (normHom C)).hom
        ((groupCohomology.inhomogeneousCochains (shiftDown C)).d 0 1 p' g)
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (fun σ => (kernel.ι (normHom C)).hom (p' σ)) g := h.symm
    _ = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (negSeamNaiveLift0 A B C φ (A.ρ s x - x) y) g := congrFun hcombo g
    _ = (kernel.ι (normHom C)).hom (w' g) := (congrFun hw' g).symm

-- `hδN`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **Acyclicity content isolated in `shiftDown C`, base case** (degree-0
analogue of `exists_negSeamShiftDownPrimitive`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): shiftDown coboundary core (deg 0)
theorem exists_negSeamShiftDownPrimitive0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0)
    (w' : (Fin 1 → G) → shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
            (negSeamNaiveLift0 A B C φ δ y)) :
    ∃ p' : (Fin 0 → G) → shiftDown C,
      (groupCohomology.inhomogeneousCochains (shiftDown C)).d 0 1 p'
        = w' := by
  classical
  have hmem : δ ∈ Representation.Coinvariants.ker A.ρ := by
    rw [← Representation.Coinvariants.mk_eq_zero (ρ := A.ρ)]
    exact hδI
  -- `negSeam_elementaryLift_span_induction` with `Q v := v` is a `shiftDown C` coboundary.
  refine negSeam_elementaryLift_span_induction A B C φ y
    (fun v => ∃ p' : (Fin 0 → G) → shiftDown C,
      (groupCohomology.inhomogeneousCochains (shiftDown C)).d 0 1 p' = v)
    ?_ ?_ ?_ ?_ hmem w' ?_
  · exact ⟨0, map_zero _⟩
  · rintro _ _ ⟨pa, rfl⟩ ⟨pb, rfl⟩
    exact ⟨pa + pb, map_add _ _ _⟩
  · rintro c _ ⟨pa, rfl⟩
    exact ⟨c • pa, map_smul _ _ _⟩
  · exact fun s x u hu => exists_negSeamShiftDownPrimitive_generator0 A B C φ s x y hy u
      (hu.trans (funext fun g => (d_negSeamNaiveLift0 A B C φ _ y hy g).symm))
  · exact hw'.trans (funext fun g => d_negSeamNaiveLift0 A B C φ δ y hy g)

-- Long proof (44 lines), the three questions: (1) necessary? Yes: base twin of
-- `exists_negSeamAcyclicityPrimitive` (pointwise lift of the obstruction, the shiftDown primitive,
-- its image under `kernel.ι`). (2) lemma to extract? See the twin; the shared core is
-- `negSeam_elementaryLift_span_induction`. (3) suboptimal or circular? No.
/-- **Acyclicity primitive (existence), base case** (degree-0 analogue of
`exists_negSeamAcyclicityPrimitive`).  For `δ ∈ I_G·A ∩ ker N_A` and a
`1`-cocycle `y`, the coboundary obstruction `∂(L₀ δ)` of the degree-0 naive lift
is the differential of a *norm-vanishing* `Ind_G C` cochain `p`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): acyclicity primitive (deg 0)
theorem exists_negSeamAcyclicityPrimitive0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    ∃ p : (Fin 0 → G) → ind C,
      (∀ σ : Fin 0 → G, (normHom C).hom (p σ) = 0) ∧
      (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 p
        = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
            (negSeamNaiveLift0 A B C φ δ y) := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  have hker : ∀ g : Fin 1 → G,
      (normHom C).hom
          ((groupCohomology.inhomogeneousCochains (ind C)).d 0 1
            (negSeamNaiveLift0 A B C φ δ y) g) = 0 := by
    intro g
    rw [d_negSeamNaiveLift0 A B C φ δ y hy g, normHom_hom_apply]
    change ∑ t : G, φ.hom (A.ρ t δ ⊗ₜ[k] (y g)) = 0
    rw [← map_sum, ← TensorProduct.sum_tmul, hδN, TensorProduct.zero_tmul, map_zero]
  have hw'exists : ∀ g : Fin 1 → G, ∃ w : shiftDown C,
      (kernel.ι (normHom C)).hom w
        = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
            (negSeamNaiveLift0 A B C φ δ y) g := by
    intro g
    exact negSeam_exact hS (hker g)
  choose w' hw'pt using hw'exists
  obtain ⟨p', hp'⟩ :=
    exists_negSeamShiftDownPrimitive0 A B C φ δ hδN hδI y hy w' (funext hw'pt)
  have hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (negSeamNaiveLift0 A B C φ δ y) := funext hw'pt
  refine ⟨fun σ => (kernel.ι (normHom C)).hom (p' σ), ?_, ?_⟩
  · intro σ
    have hcomp : (normHom C).hom ((kernel.ι (normHom C)).hom (p' σ))
        = (kernel.ι (normHom C) ≫ normHom C).hom (p' σ) := rfl
    rw [hcomp, kernel.condition]
    rfl
  · have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (ind C)).comm 0 1
    have h := ConcreteCategory.congr_hom hcomm p'
    simp only [CategoryTheory.comp_apply] at h
    calc (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
            (fun σ => (kernel.ι (normHom C)).hom (p' σ))
        = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
            ((groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f 0 p') := rfl
      _ = (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f 1
            ((groupCohomology.inhomogeneousCochains (shiftDown C)).d 0 1 p') := h
      _ = (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f 1 w' := by
            rw [hp']
      _ = (fun g => (kernel.ι (normHom C)).hom (w' g)) := rfl
      _ = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
            (negSeamNaiveLift0 A B C φ δ y) := hw'

/-- **Acyclicity primitive, base case** (chosen witness of
`exists_negSeamAcyclicityPrimitive0`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): acyclicity primitive witness (deg 0)
noncomputable def negSeamAcyclicityPrimitive0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (Fin 0 → G) → ind C :=
  (exists_negSeamAcyclicityPrimitive0 A B C φ δ hδN hδI y hy).choose

/-- **Acyclicity-correction cocycle `h₀ := L₀ δ − p`, base case** (degree-0
analogue of `negSeamAcyclicityCocycle`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): acyclicity-correction cocycle (deg
-- 0)
noncomputable def negSeamAcyclicityCocycle0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (Fin 0 → G) → ind C :=
  negSeamNaiveLift0 A B C φ δ y - negSeamAcyclicityPrimitive0 A B C φ δ hδN hδI y hy

/-- **(i) `h₀` is a cocycle.** -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): (i) ∂h₀ = 0 (deg 0)
theorem d_negSeamAcyclicityCocycle0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
        (negSeamAcyclicityCocycle0 A B C φ δ hδN hδI y hy) = 0 := by
  have hpd : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
        (negSeamAcyclicityPrimitive0 A B C φ δ hδN hδI y hy)
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (negSeamNaiveLift0 A B C φ δ y) :=
    (exists_negSeamAcyclicityPrimitive0 A B C φ δ hδN hδI y hy).choose_spec.2
  rw [negSeamAcyclicityCocycle0, map_sub, hpd, sub_self]

/-- **(ii) `h₀` lifts `tateNegOneCupCochain … δ y`.** -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): (ii) normHom ∘ h₀ = cochain(δ) (deg
-- 0)
theorem normHom_negSeamAcyclicityCocycle0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (δ : A) (hδN : ∑ σ : G, A.ρ σ δ = 0)
    (hδI : ((Rep.coinvariantsMk k G).app A).hom δ = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
        (negSeamAcyclicityCocycle0 A B C φ δ hδN hδI y hy)
      = tateNegOneCupCochain A B C φ 0 δ y := by
  have hp0 : ∀ σ : Fin 0 → G, (normHom C).hom
      (negSeamAcyclicityPrimitive0 A B C φ δ hδN hδI y hy σ) = 0 :=
    (exists_negSeamAcyclicityPrimitive0 A B C φ δ hδN hδI y hy).choose_spec.1
  have hp : (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
      (negSeamAcyclicityPrimitive0 A B C φ δ hδN hδI y hy) = 0 := by
    funext σ
    exact hp0 σ
  rw [negSeamAcyclicityCocycle0, map_sub, normHom_negSeamNaiveLift0, hp, sub_zero]

end NegSeamAcyclicityCocycle

-- `hx`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **The twisted-sum norm element W = sum_r A.rho r inv (c r)** (deliverable of
`cup-13-3-2-2-2-1-2-1-1-2`; blueprint `cup:tate-explicit`, Prop. 2.14, p = -1). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch)
noncomputable def negSeamW (A : Rep k G) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0) : A :=
  ∑ r : G, A.ρ r⁻¹
    (CFT.Foundations.negSeamLift (shiftDownShortComplex_shortExact A)
      (((Rep.coinvariantsMk k G).app A).hom x) r)

/-- **Pointwise-W identity** (deliverable (a) of `cup-13-3-2-2-2-1-2-1-1-2`).
The Ind_G A-image of the negative-seam pullback of `x`, at `t`, is `A.rho t W`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch)
theorem kernelι_negSeamPullback_shiftDown_eq_W (A : Rep k G) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0) (t : G) :
    ((kernel.ι (normHom A)).hom
        (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
          ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩)) t
      = A.ρ t (negSeamW A x hx) := by
  rw [kernelι_negSeamPullback_shiftDown_apply, negSeamW, map_sum]
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight t)) _ _ (fun σ => ?_)
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
  rw [← Module.End.mul_apply, ← map_mul, show t * (σ⁻¹ * t)⁻¹ = σ from by group]

/-- **Descent-target identification** (deliverable (b) of
`cup-13-3-2-2-2-1-2-1-1-2`).  The ker(normHom C)-image of the descent cochain
P' g, at `t`, equals the naive delta-form value phi(A.rho t W tensor y-face). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch)
theorem kernelι_negSeamCupCochain_eq_W (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (q : ℕ) (y : (Fin q → G) → B) (g : Fin (0 + q) → G) (t : G) :
    ((kernel.ι (normHom C)).hom
        ((shiftDownPairingLeft A B C φ).hom
          (cupCochain (CFT.Foundations.shiftDown A) B 0 q
            (fun _ => CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
              ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩) y g))) t
      = φ.hom (A.ρ t (negSeamW A x hx) ⊗ₜ[k] y (fun j => g (Fin.natAdd 0 j))) := by
  rw [pairing_cupCochain_zero (shiftDownPairingLeft A B C φ)
        ⟨CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
            ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩,
          CFT.Foundations.negSeamPullback_mem_invariants
            (shiftDownShortComplex_shortExact A) _⟩,
      leftCupHom_hom_apply, shiftDownPairingLeft_kernelι_apply,
      kernelι_negSeamPullback_shiftDown_eq_W]

/-- **Descent equation for the naive lift `L W`** (deliverable (c) of
`cup-13-3-2-2-2-1-2-1-1-2`).  Combining the descent-target identification
(`kernelι_negSeamCupCochain_eq_W`, part (b)) with the ∂-formula of the naive
ind-lift (`d_negSeamNaiveLift` of child `cup-13-3-2-2-2-1-2-1-1-1`, instantiated
at `a := negSeamW A x hx`), the `ker(normHom C)`-image of the fixed descent
cochain `P'` equals the `Ind_G C` differential of the naive lift `L W`:
  `(kernel.ι (normHom C)) ∘ P' = ∂ (L W)`  as `(m+2)`-cochains.
The `y`-face is `fun j => g (Fin.natAdd 0 j)` on both sides (the
`0 + (m+2)` / `m+2` degree reconciliation), stated faithfully. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): descent equation
theorem kernelι_negSeamCupCochain_eq_d_naiveLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0)
    (g : Fin (0 + (m + 2)) → G) :
    ((kernel.ι (normHom C)).hom
        ((shiftDownPairingLeft A B C φ).hom
          (cupCochain (CFT.Foundations.shiftDown A) B 0 (m + 2)
            (fun _ => CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
              ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩) y g)))
      = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (negSeamNaiveLift A B C φ m (negSeamW A x hx) y)
          (fun j => g (Fin.natAdd 0 j)) := by
  rw [d_negSeamNaiveLift A B C φ m (negSeamW A x hx) y hy]
  funext t
  exact kernelι_negSeamCupCochain_eq_W A B C φ x hx (m + 2) y g t

/-- **Coinvariant class of `W`** (auxiliary fact for children `-3` and `-4`).
`[W] = [x]` in the coinvariants of `A`: since coinvariants kill the augmentation
(`mk (A.ρ g v) = mk v`), `mk (∑_r A.ρ r⁻¹ (c r)) = mk (∑_r c r) = mk (N_G c) = [x]`
by `negSeamLift_g_mk`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch)
theorem coinvariantsMk_negSeamW (A : Rep k G) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0) :
    ((Rep.coinvariantsMk k G).app A).hom (negSeamW A x hx)
      = ((Rep.coinvariantsMk k G).app A).hom x := by
  change Representation.Coinvariants.mk A.ρ (negSeamW A x hx)
    = Representation.Coinvariants.mk A.ρ x
  have key := CFT.Foundations.negSeamLift_g_mk (shiftDownShortComplex_shortExact A)
    (((Rep.coinvariantsMk k G).app A).hom x)
  rw [negSeamW, map_sum]
  simp only [Representation.Coinvariants.mk_self_apply]
  rw [← map_sum, ← normHom_hom_apply]
  exact key

/-- **The norm of `W` vanishes** (auxiliary fact for children `-3` and `-4`).
`N_A W = ∑_t A.ρ t W = 0`, because the seam pullback `x'` lies in
`ker(normHom A) = shiftDown A`, and `(normHom A) x' = ∑_t (x' t) = ∑_t A.ρ t W`
by the pointwise-`W` identity `kernelι_negSeamPullback_shiftDown_eq_W`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch)
theorem norm_negSeamW (A : Rep k G) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0) :
    ∑ t : G, A.ρ t (negSeamW A x hx) = 0 := by
  have hcond : (normHom A).hom ((kernel.ι (normHom A)).hom
      (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
        ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩)) = 0 := by
    have h2 : (kernel.ι (normHom A) ≫ normHom A).hom
        = (0 : kernel (normHom A) ⟶ A).hom := by rw [kernel.condition]
    rw [Rep.hom_comp] at h2
    have hp := congr($h2 (CFT.Foundations.negSeamPullback
      (shiftDownShortComplex_shortExact A)
        ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩))
    rw [Representation.IntertwiningMap.comp_apply] at hp
    rw [hp]; rfl
  calc ∑ t : G, A.ρ t (negSeamW A x hx)
      = ∑ t : G, ((kernel.ι (normHom A)).hom
          (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
            ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩)) t :=
        Finset.sum_congr rfl (fun t _ =>
          (kernelι_negSeamPullback_shiftDown_eq_W A x hx t).symm)
    _ = (normHom A).hom ((kernel.ι (normHom A)).hom
          (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
            ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩)) :=
        (normHom_hom_apply A _).symm
    _ = 0 := hcond

section NegSeamTargetLift

open CFT.Foundations

/-- **k-linearity of `tateNegOneCupCochain` in the A-slot.**  `cochain(a+b) =
cochain(a) + cochain(b)`, since the `t`-sum defining it is additive in the
`A.ρ t (·)` factor (`map_add` of `A.ρ t`, `TensorProduct.add_tmul`, `map_add`
of `φ`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): additivity of the cup cochain
theorem tateNegOneCupCochain_add (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m : ℕ) (a b : A) (y : (Fin (m + 1) → G) → B) :
    tateNegOneCupCochain A B C φ m (a + b) y
      = tateNegOneCupCochain A B C φ m a y + tateNegOneCupCochain A B C φ m b y := by
  funext σ
  simp only [tateNegOneCupCochain_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [map_add, TensorProduct.add_tmul, map_add]

/-- **k-additivity of `tateNegCupCochain` in the first (A) slot, general degree.**
`cochain(x₁+x₂) = cochain(x₁) + cochain(x₂)`, since the `τ`-sum defining it is
additive in the `x τ` factor (`TensorProduct.add_tmul`, `map_add` of `φ`). This
is the general-degree analogue of `tateNegOneCupCochain_add`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): additivity of the cup cochain
theorem tateNegCupCochain_add (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (j q : ℕ) (x₁ x₂ : (Fin j → G) → A) (y : (Fin (j + (q + 1)) → G) → B) :
    tateNegCupCochain A B C φ j q (x₁ + x₂) y
      = tateNegCupCochain A B C φ j q x₁ y + tateNegCupCochain A B C φ j q x₂ y := by
  funext σ
  simp only [tateNegCupCochain_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [TensorProduct.add_tmul, map_add]

/-- **k-scalar-multiplication of `tateNegCupCochain` in the first (A) slot,
general degree.**  `cochain(c • x) = c • cochain(x)`, since the `τ`-sum is
linear in the `x τ` factor (`TensorProduct.smul_tmul`, `map_smul` of `φ`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): scalar-multiplicativity of the cup
-- cochain
theorem tateNegCupCochain_smul (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (j q : ℕ) (c : k) (x : (Fin j → G) → A) (y : (Fin (j + (q + 1)) → G) → B) :
    tateNegCupCochain A B C φ j q (c • x) y
      = c • tateNegCupCochain A B C φ j q x y := by
  funext σ
  simp only [tateNegCupCochain_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [← TensorProduct.smul_tmul', map_smul]

/-- **Norm of `δ = x − W` vanishes.**  `N_A(x − W) = N_A x − N_A W = 0`: the
first term vanishes because `hx` encodes `N_A x = 0` (the norm value of `x`
in invariants is `0`), the second by `norm_negSeamW`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): N_A(x − W) = 0
theorem norm_negSeamSub (A : Rep k G) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0) :
    ∑ σ : G, A.ρ σ (x - negSeamW A x hx) = 0 := by
  have hnx : ∑ σ : G, A.ρ σ x = 0 := by
    have h : A.ρ.norm x = 0 := congrArg Subtype.val hx
    simpa only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply] using h
  simp only [map_sub, Finset.sum_sub_distrib, hnx, norm_negSeamW, sub_zero]

/-- **Coinvariant class of `δ = x − W` vanishes.**  `[x − W] = [x] − [W] = 0`
by `coinvariantsMk_negSeamW` (`[W] = [x]`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): [x − W] = 0
theorem coinvariantsMk_negSeamSub (A : Rep k G) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0) :
    ((Rep.coinvariantsMk k G).app A).hom (x - negSeamW A x hx) = 0 := by
  rw [map_sub, coinvariantsMk_negSeamW, sub_self]

/-- **The explicit target-seam cochain lift `u := L W + h`** (DEFINITION of the
final assembly, `cup-13-3-2-2-2-1-2-1-1-4`, blueprint `cup:tate-explicit`,
Prop. 2.14, p = -1 branch).  `L W = negSeamNaiveLift … (negSeamW A x hx) y`
is the naive `Ind_G C` lift of `x`'s twisted norm element `W`, and
`h = negSeamAcyclicityCocycle … (x − W) …` is the acyclicity-correction
cocycle for `δ = x − W ∈ I_G·A ∩ ker N_A` (its norm and coinvariant class both
vanish, `norm_negSeamSub`/`coinvariantsMk_negSeamSub`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): u = L W + h
noncomputable def negSeamTargetLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (Fin (m + 1) → G) → ind C :=
  negSeamNaiveLift A B C φ m (negSeamW A x hx) y
    + negSeamAcyclicityCocycle A B C φ m (x - negSeamW A x hx)
        (norm_negSeamSub A x hx) (coinvariantsMk_negSeamSub A x hx) y hy

/-- **LIFT (1).**  `normHom C ∘ u = tateNegOneCupCochain A B C φ (m+1) x y`.
By additivity of `cochainsMap (normHom C)` and the two children LIFT lemmas,
`normHom ∘ u = cochain(W) + cochain(δ) = cochain(W + δ) = cochain(x)`
(`tateNegOneCupCochain_add` and `W + (x − W) = x`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): (1) LIFT
theorem normHom_negSeamTargetLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f (m + 1)
        (negSeamTargetLift A B C φ x hx m y hy)
      = tateNegOneCupCochain A B C φ (m + 1) x y := by
  rw [negSeamTargetLift, map_add, normHom_negSeamNaiveLift,
    normHom_negSeamAcyclicityCocycle, ← tateNegOneCupCochain_add]
  congr 1
  abel

/-- **DESCENT (2).**  `(kernel.ι (normHom C)) ∘ P' = ∂u` (pointwise on the
`0 + (m+2)` face, matching `kernelι_negSeamCupCochain_eq_d_naiveLift`).
Since `∂u = ∂(L W) + ∂h = ∂(L W)` (`d_negSeamAcyclicityCocycle` gives `∂h = 0`),
this is exactly the descent equation for the naive lift `L W`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): (2) DESCENT
theorem kernelι_negSeamCupCochain_eq_d_targetLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0)
    (g : Fin (0 + (m + 2)) → G) :
    ((kernel.ι (normHom C)).hom
        ((shiftDownPairingLeft A B C φ).hom
          (cupCochain (CFT.Foundations.shiftDown A) B 0 (m + 2)
            (fun _ => CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
              ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩) y g)))
      = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (negSeamTargetLift A B C φ x hx m y hy)
          (fun j => g (Fin.natAdd 0 j)) := by
  have hdu : (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
        (negSeamTargetLift A B C φ x hx m y hy)
      = (groupCohomology.inhomogeneousCochains (ind C)).d (m + 1) (m + 2)
          (negSeamNaiveLift A B C φ m (negSeamW A x hx) y) := by
    rw [negSeamTargetLift, map_add, d_negSeamAcyclicityCocycle, add_zero]
  rw [hdu, kernelι_negSeamCupCochain_eq_d_naiveLift A B C φ x hx m y hy]

/-- **The explicit target-seam cochain lift `u := L₀ W + h₀`, degree-0 base case**
(blueprint `cup:tate-explicit`, Prop. 2.14, p = -1 branch, q = 1 seam; deliverable
of `cup-13-4-2-2-1-1-1-1`).  Degree-0 (`Fin 0`) analogue of `negSeamTargetLift`,
built from the base-case naive lift `negSeamNaiveLift0 … W` and the degree-0
acyclicity-correction cocycle `negSeamAcyclicityCocycle0 … (x − W)`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): u₀ = L₀ W + h₀
noncomputable def negSeamTargetLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (Fin 0 → G) → ind C :=
  negSeamNaiveLift0 A B C φ (negSeamW A x hx) y
    + negSeamAcyclicityCocycle0 A B C φ (x - negSeamW A x hx)
        (norm_negSeamSub A x hx) (coinvariantsMk_negSeamSub A x hx) y hy

/-- **LIFT (1), degree-0 base case.**  `normHom C ∘ u₀ = tateNegOneCupCochain … 0 x y`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): (1) LIFT (deg 0)
theorem normHom_negSeamTargetLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
        (negSeamTargetLift0 A B C φ x hx y hy)
      = tateNegOneCupCochain A B C φ 0 x y := by
  rw [negSeamTargetLift0, map_add, normHom_negSeamNaiveLift0,
    normHom_negSeamAcyclicityCocycle0, ← tateNegOneCupCochain_add]
  congr 1
  abel

/-- **Descent equation for the base-case naive lift `L₀ W`.**  Degree-0 analogue
of `kernelι_negSeamCupCochain_eq_d_naiveLift`: the `ker(normHom C)`-image of the
`p = 0`, `q = 1` descent cochain equals the `Ind_G C` differential of `L₀ W`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): descent equation (deg 0)
theorem kernelι_negSeamCupCochain_eq_d_naiveLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0)
    (g : Fin (0 + 1) → G) :
    ((kernel.ι (normHom C)).hom
        ((shiftDownPairingLeft A B C φ).hom
          (cupCochain (CFT.Foundations.shiftDown A) B 0 1
            (fun _ => CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
              ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩) y g)))
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (negSeamNaiveLift0 A B C φ (negSeamW A x hx) y)
          (fun j => g (Fin.natAdd 0 j)) := by
  rw [d_negSeamNaiveLift0 A B C φ (negSeamW A x hx) y hy]
  funext t
  exact kernelι_negSeamCupCochain_eq_W A B C φ x hx 1 y g t

/-- **DESCENT (2), degree-0 base case.**  `(kernel.ι (normHom C)) ∘ P = ∂u₀`
(pointwise on the `0 + 1` face).  Since `∂u₀ = ∂(L₀ W)` (`d_negSeamAcyclicityCocycle0`
gives `∂h₀ = 0`), this is the descent equation for `L₀ W`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): (2) DESCENT (deg 0)
theorem kernelι_negSeamCupCochain_eq_d_targetLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0)
    (g : Fin (0 + 1) → G) :
    ((kernel.ι (normHom C)).hom
        ((shiftDownPairingLeft A B C φ).hom
          (cupCochain (CFT.Foundations.shiftDown A) B 0 1
            (fun _ => CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
              ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩) y g)))
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (negSeamTargetLift0 A B C φ x hx y hy)
          (fun j => g (Fin.natAdd 0 j)) := by
  have hdu : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
        (negSeamTargetLift0 A B C φ x hx y hy)
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
          (negSeamNaiveLift0 A B C φ (negSeamW A x hx) y) := by
    rw [negSeamTargetLift0, map_add, d_negSeamAcyclicityCocycle0, add_zero]
  rw [hdu, kernelι_negSeamCupCochain_eq_d_naiveLift0 A B C φ x hx y hy]

-- `hx`, `hy`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
/-- **The `(-2,1)`-frame naive induced-module `0`-cochain target lift**
(part A-i of `cup-13-5-2-3-2-2-3-1-2-1-1-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p = -2`, target degree `-1`; `thm:finrec-explicit`).

The section-free `Ind_G C`-valued `0`-cochain built directly from the
complete-resolution `1`-cocycle `x : EquivariantValueFun A (Fin 2 → G)` and the
inhomogeneous `1`-cocycle `y`, at TARGET INDEX `0` — i.e. matching the corner
element `tateNegTwoQ1CupElement A B C φ x y` (the `φ_{-2,1} = phiNegPos 1 1`
contraction), NOT the general negative-degree base-case frame
(`negDegSeamNaiveTargetLift0`, whose LIFT lands on `tateNegCupCochain`, a
target-degree-positive cup cochain).

DEVIATION FROM TEMPLATES.  The templates `negDegSeamNaiveTargetLift0`
(`x : Fin (1+1) → G`, `y` degree `2`, LIFT `= Phi C 0 (tateNegCupCochain …)`) and
`negSeamTargetLift0` (`x : A`, LIFT `= tateNegOneCupCochain … 0 x y`) both land on a
`tateNeg*CupCochain`.  Here the `(-2,1)` corner is genuinely different: its cup
value is the *element* `tateNegTwoQ1CupElement`, not a `tateNegCupCochain`.  So the
naive lift is the per-induced-coordinate summand of that element: taking the
induced coordinate `t : G` in place of the summation index `t' : Fin 1 → G` (via
the unique-domain reindexing `(Fin 1 → G) ≃ G`) recovers the whole sum under
`normHom C`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1; φ_{-2,1} = phiNegPos
-- 1 1): (-2,1) naive target lift u₀
noncomputable def negSeamTargetNaiveLiftM0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (Fin 0 → G) → ind C :=
  fun _ t =>
    φ.hom
      ((x : (Fin 2 → G) → A)
            (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) (fun _ : Fin 1 => t)
              (finCongr (Nat.add_comm 1 1) i))
        ⊗ₜ[k]
        Psi B 1 y
          (Fin.snoc (fun j : Fin 1 => (fun _ : Fin 1 => t) j.rev)
            (sigmaLast 1 (fun _ : Fin 1 => (1 : G)))))

@[simp]
theorem negSeamTargetNaiveLiftM0_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) (σ : Fin 0 → G) (t : G) :
    negSeamTargetNaiveLiftM0 A B C φ x hx y hy σ t =
      φ.hom
        ((x : (Fin 2 → G) → A)
              (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) (fun _ : Fin 1 => t)
                (finCongr (Nat.add_comm 1 1) i))
          ⊗ₜ[k]
          Psi B 1 y
            (Fin.snoc (fun j : Fin 1 => (fun _ : Fin 1 => t) j.rev)
              (sigmaLast 1 (fun _ : Fin 1 => (1 : G))))) :=
  rfl

/-- **LIFT (1), `(-2,1)` frame, target index `0`** (part A-i of
`cup-13-5-2-3-2-2-3-1-2-1-1-1`).  `normHom C ∘ u₀` equals the source cup
`0`-cochain — the constant `(Fin 0 → G)`-cochain with value the corner element
`tateNegTwoQ1CupElement A B C φ x y`.  Analogue of
`normHom_negDegSeamNaiveTargetLift0` (L4761) and `normHom_negSeamTargetLift0`
(L6570); see the def's DEVIATION comment.  Immediate: `normHom C` sums the
induced coordinate `t : G` over `G`, and the unique-domain reindexing
`(Fin 1 → G) ≃ G` (`Equiv.funUnique`) turns that into the `t' : Fin 1 → G` sum
defining `tateNegTwoQ1CupElement`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1): (1) LIFT (-2,1
-- frame, deg 0)
theorem normHom_negSeamTargetNaiveLiftM0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
        (negSeamTargetNaiveLiftM0 A B C φ x hx y hy)
      = fun _ : Fin 0 → G => tateNegTwoQ1CupElement A B C φ x y := by
  funext σ
  rw [groupCohomology.cochainsMap_id_f_apply, Function.comp_apply, normHom_hom_apply,
    tateNegTwoQ1CupElement_def]
  exact Equiv.sum_comp (Equiv.funUnique (Fin 1) G).symm
    (fun t' : Fin 1 → G =>
      φ.hom
        ((x : (Fin 2 → G) → A)
              (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) t'
                (finCongr (Nat.add_comm 1 1) i))
          ⊗ₜ[k]
          Psi B 1 y
            (Fin.snoc (fun j : Fin 1 => t' j.rev)
              (sigmaLast 1 (fun _ : Fin 1 => (1 : G))))))

/-- **Clean value form of the `(-2,1)`-frame naive lift `u₀`.**  Evaluating
`normHom`-independently: the `Psi B 1 y (Fin.snoc …)` second slot collapses to the
elementary shiftDown value `B.ρ s (y (fun _ => s⁻¹))` (the `sigmaLast 1` last
entry is `1`, so the single homogeneous difference is `s⁻¹ · 1 = s⁻¹`), and the
first slot is `x ![1, s]`.  This is the `(-2,1)`-frame analogue of
`negSeamNaiveLift0_apply` and the pointwise interface used by the differential
lemma below. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1): clean value of u₀
theorem negSeamTargetNaiveLiftM0_apply' (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) (σ : Fin 0 → G) (s : G) :
    negSeamTargetNaiveLiftM0 A B C φ x hx y hy σ s
      = φ.hom
          ((x : (Fin 2 → G) → A)
              (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) (fun _ : Fin 1 => s)
                (finCongr (Nat.add_comm 1 1) i))
            ⊗ₜ[k] B.ρ s (y (fun _ : Fin 1 => s⁻¹))) := by
  rw [negSeamTargetNaiveLiftM0_apply]
  congr 2
  -- reduce the `Psi`/`Fin.snoc`/`sigmaLast` second slot
  show Psi B 1 y _ = _
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
  have hsnoc : (Fin.snoc (fun j : Fin 1 => (fun _ : Fin 1 => s) j.rev)
      (sigmaLast 1 (fun _ : Fin 1 => (1 : G))) : Fin 2 → G)
      = ![s, 1] := by
    funext i
    fin_cases i <;> simp [Fin.snoc, sigmaLast]
  rw [hsnoc]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  funext i
  fin_cases i
  simp [Fin.castSucc]

-- Long proof (50 lines), the three questions: (1) necessary? Yes: the differential of the `(-2,
-- 1)`-frame lift is unfolded (`hgen`) and the tensor action rewritten (`harg`). (2) lemma to
-- extract? No closed sub-statement with a second consumer. (3) suboptimal or circular? No.
/-- **∂-FORMULA for the `(-2,1)`-frame naive lift `u₀`** (deliverable S3 of
`cup-13-5-2-3-2-2-3-1-2-1-1-1-2`).  The `(-2,1)`/index-`0`, two-index (`x`/`Psi`)
analogue of `d_negSeamNaiveLift0` (`:4357`).  Because `u₀` is a degree-`0`
induced cochain, its `Ind_G C` differential is the raw `g`-DEPENDENT degree-1
cochain `(ind C).ρ (g 0) u₀ − u₀`, which unfolds (via `ind_ρ_apply`, the pairing
equivariance `Rep.hom_comm_apply φ`, and the value-function equivariance of `x`)
to the explicit two-term difference below.  Unlike the `p = -1` base case, the
two terms carry DIFFERENT first slots (`x ![g 0, t]` vs. `x ![1, t]`), so the
`1`-cocycle relation on `y` does NOT collapse them to a single `y g` term — the
g-dependence lives in the leading `x ![g 0, t]` factor.  This is the
`∂(negSeamTargetNaiveLiftM0)` term entering the descent-repair identity `hw'`
consumed by `exists_normImage_eq_negSeamTargetLiftM0'` (argument
`fun j => g (Fin.natAdd 0 j)`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1): ∂-formula of u₀
theorem d_negSeamTargetNaiveLiftM0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) (g : Fin 1 → G) :
    (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
        (negSeamTargetNaiveLiftM0 A B C φ x hx y hy) g
      = fun t =>
          φ.hom
            ((x : (Fin 2 → G) → A)
                (fun i => Fin.append (fun _ : Fin 1 => g 0) (fun _ : Fin 1 => t)
                  (finCongr (Nat.add_comm 1 1) i))
              ⊗ₜ[k] B.ρ t (y (fun _ : Fin 1 => t⁻¹ * g 0)))
          - φ.hom
              ((x : (Fin 2 → G) → A)
                  (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) (fun _ : Fin 1 => t)
                    (finCongr (Nat.add_comm 1 1) i))
                ⊗ₜ[k] B.ρ t (y (fun _ : Fin 1 => t⁻¹))) := by
  have hdd : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
      = inhomogeneousCochains.d (ind C) 0 :=
    groupCohomology.inhomogeneousCochains.d_def (ind C) 0
  rw [hdd]
  set u := negSeamTargetNaiveLiftM0 A B C φ x hx y hy with hu
  -- General degree-0 differential: `∂⁰u g = (ind C).ρ (g 0) u₀ − u₀`.
  have hgen : inhomogeneousCochains.d (ind C) 0 u g
      = (ind C).ρ (g 0) (u (fun _ : Fin 0 => (1 : G))) - u (fun _ : Fin 0 => (1 : G)) := by
    simp only [inhomogeneousCochains.d_hom_apply]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul]
    rw [Subsingleton.elim (fun i : Fin 0 => g i.succ) (fun _ : Fin 0 => (1 : G)),
      Subsingleton.elim (Fin.contractNth 0 (· * ·) g) (fun _ : Fin 0 => (1 : G))]
    abel
  rw [hgen]
  funext t
  rw [Pi.sub_apply]
  rw [ind_ρ_apply]
  -- Rewrite the two naive-lift values via the clean value form.
  rw [hu, negSeamTargetNaiveLiftM0_apply' A B C φ x hx y hy _ ((g 0)⁻¹ * t),
    negSeamTargetNaiveLiftM0_apply' A B C φ x hx y hy _ t]
  -- Leading term: push `C.ρ (g 0)` inside `φ`, split the tensor, use `x`-equivariance.
  rw [← Rep.hom_comm_apply φ]
  have harg : (A ⊗ B).ρ (g 0)
        ((x : (Fin 2 → G) → A)
              (fun i => Fin.append (fun _ : Fin 1 => (1 : G)) (fun _ : Fin 1 => (g 0)⁻¹ * t)
                (finCongr (Nat.add_comm 1 1) i))
            ⊗ₜ[k] B.ρ ((g 0)⁻¹ * t) (y (fun _ : Fin 1 => ((g 0)⁻¹ * t)⁻¹)))
      = (x : (Fin 2 → G) → A)
              (fun i => Fin.append (fun _ : Fin 1 => g 0) (fun _ : Fin 1 => t)
                (finCongr (Nat.add_comm 1 1) i))
            ⊗ₜ[k] B.ρ t (y (fun _ : Fin 1 => t⁻¹ * g 0)) := by
    rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
    congr 1
    · -- A-slot: value-function equivariance of `x`
      rw [← x.2 (g 0)]
      have hshift : (g 0 • fun i => Fin.append (fun _ : Fin 1 => (1 : G))
            (fun _ : Fin 1 => (g 0)⁻¹ * t) (finCongr (Nat.add_comm 1 1) i))
          = (fun i => Fin.append (fun _ : Fin 1 => g 0) (fun _ : Fin 1 => t)
              (finCongr (Nat.add_comm 1 1) i)) := by
        funext i
        fin_cases i <;>
          simp [Fin.append, Fin.addCases, finCongr, Pi.smul_apply, smul_eq_mul,
            mul_inv_cancel_left]
      rw [hshift]
    · -- B-slot: compose `ρ` and reindex `y`
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      congr 2
      rw [mul_inv_rev, inv_inv]
  rw [harg]


/-- **(S1) The `(-2,1)`-frame section element `W₀` (`negSeamW`-analogue)**
(deliverable S1 of `cup-13-5-2-3-2-2-3-1-2-1-1-1-2-1`; blueprint
`cup:tate-explicit` Prop. 2.14, case p = -2, target degree -1).

CORRECTED ROUTE — double dimension shift.  The arbitrary-section fibre form
originally proposed for `W₀` (fibre value at `1` of `negDegSeamPullback`) does
NOT admit the pullback-fibre identity (S2): `negDegSeamPullback` (n = 0) is a
`.choose`-preimage of the alternating two-term `negDegSeamDiff`, NOT a genuine
`G`-norm, so it has no `ρ t · (value at 1)` fibre structure (see the task
`notes:` refutation).  The sound `(-2,1)` corner is the PROVEN `p = -1` section
machinery run ONE MORE DIMENSION DOWN, on the base module `shiftDown A`, at the
NORM-structured seam representative
`r := negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx (fun _ => 1)`
(a `shiftDown A` element lying in `ker N` by `negDegSeamPullback_zero_mem_kerN`).
So `W₀ := negSeamW (shiftDown A) r hr`, which DOES carry the `negSeamW` fibre
structure because `negSeamPullback` at the `shiftDown A` level is a genuine
norm. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1): (S1) section element
noncomputable def negSeamWM0 (A : Rep k G) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x) :
    CFT.Foundations.shiftDown A :=
  negSeamW (CFT.Foundations.shiftDown A)
    ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
        (Fin 1 → G) → (CFT.Foundations.shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
    (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
      (shiftDownShortComplex_shortExact A) x hx)

/-- **(S2) Pullback-fibre identity for `W₀`** (deliverable S2 of
`cup-13-5-2-3-2-2-3-1-2-1-1-1-2-1`; blueprint `cup:tate-explicit` Prop. 2.14,
case p = -2, target degree -1).

The `(-2,1)`/index-0 analogue of `kernelι_negSeamPullback_shiftDown_eq_W`.  With
the CORRECTED double-shift route (see `negSeamWM0`), this is a direct
instantiation of the proven `p = -1` fibre identity at the base module
`shiftDown A` and seam representative `r` — precisely the fibre structure the
arbitrary-section form lacked. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1): (S2) pullback-fibre
-- identity
theorem kernelι_negSeamPullback_shiftDown_eq_negSeamWM0 (A : Rep k G) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x) (t : G) :
    ((kernel.ι (normHom (CFT.Foundations.shiftDown A))).hom
        (CFT.Foundations.negSeamPullback
          (shiftDownShortComplex_shortExact (CFT.Foundations.shiftDown A))
          ⟨((Rep.coinvariantsMk k G).app (CFT.Foundations.shiftDown A)).hom
              ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (CFT.Foundations.shiftDownShortComplex A).X₁) (fun _ => (1 : G))),
            LinearMap.mem_ker.2 (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
              (shiftDownShortComplex_shortExact A) x hx)⟩)) t
      = (CFT.Foundations.shiftDown A).ρ t (negSeamWM0 A x hx) :=
  kernelι_negSeamPullback_shiftDown_eq_W (CFT.Foundations.shiftDown A)
    ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
        (Fin 1 → G) → (CFT.Foundations.shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
    (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
      (shiftDownShortComplex_shortExact A) x hx) t

/-! ### (-2,1)-frame reconciliation bridge `ind (shiftDown C) ⟶ ind C`
(`cup-13-5-2-3-2-2-3-1-2-1-1-1-2-1-1`)

The `p = -1` section chain (`negSeamNaiveLift0`, `negSeamAcyclicityCocycle0`,
`negSeamTargetLift0`), instantiated at the shifted pairing
`shiftDownPairingLeft A B C φ : shiftDown A ⊗ B ⟶ shiftDown C` and base element
`negSeamWM0 A x hx : shiftDown A`, produces objects valued in `ind (shiftDown C)`
— functions `G → shiftDown C ⊆ G → (G → C)`, i.e. `G → G → C` — NOT the `ind C`
target the parent `(-2,1)` lift needs (`ind C = G → C`).  A reconciliation is
therefore a `G`-module map `ind (shiftDown C) ⟶ ind C` collapsing the two
`G`-coordinates.  There are two natural candidates, with sharply different
norm-behaviour, and the difference determines how S3/S4 must be assembled.

**Candidate 1 (norm-collapse).**  `normHom (shiftDown C) ≫ kernel.ι (normHom C)`
sums the *outer* `G` and re-includes.  It is NORM-NEUTRAL: composing with
`normHom C` gives `0` (`indShiftDownNormReconcile_comp_normHom`), because it
factors through `kernel.ι (normHom C)` and `kernel.ι (normHom C) ≫ normHom C = 0`.
So it CANNOT carry a nonzero LIFT `fun _ => E` (`E = tateNegTwoQ1CupElement`,
`E ∈ ker N` but `E ≠ 0` in general): any reconciliation factoring through the
kernel is unsuitable as the LIFT carrier.  (It is, however, exactly the norm-
neutral shape wanted for a `∂`-only correction term.)

**Candidate 2 (diagonal evaluation).**  `Δ v τ = (kernel.ι (normHom C)) (v τ) τ`
evaluates the inner `shiftDown C ⊆ G → C` function ON THE DIAGONAL.  It does NOT
factor through the kernel, so it preserves a nonzero norm-image.  Crucially,
applied to the double-shifted `p = -1` naive lift it COLLAPSES BACK to a single
`p = -1` naive lift: using `shiftDownPairingLeft_kernelι_apply` and
`ind`-equivariance,
`Δ (negSeamNaiveLift0 (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
     W₀ y σ) = negSeamNaiveLift0 A B C φ a y σ`
with base element `a = (kernel.ι (normHom A)) W₀ 1 ∈ A` (the value of `W₀` at
`1`).  So the diagonal reconciliation is the mathematically correct one, and it
shows the whole double-shift is EQUIVALENT to running the already-proven `p = -1`
base-case machinery DIRECTLY in `ind C` at the single base element `W₀ 1`.
Hence S3/S4 need not route through `ind (shiftDown C)` at all. -/

/-- **Norm-collapse reconciliation `ind (shiftDown C) ⟶ ind C`** (candidate 1 of
deliverable (1), `cup-13-5-2-3-2-2-3-1-2-1-1-1-2-1-1`).  Sums the outer `G`
coordinate (`normHom (shiftDown C)`) and re-includes into `ind C`
(`kernel.ι (normHom C)`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1): reconciliation
-- bridge (norm-collapse)
noncomputable def indShiftDownNormReconcile (C : Rep k G) :
    ind (CFT.Foundations.shiftDown C) ⟶ ind C :=
  normHom (CFT.Foundations.shiftDown C) ≫ kernel.ι (normHom C)

/-- **The norm-collapse reconciliation is norm-neutral** (deliverable (2),
refutation part).  `indShiftDownNormReconcile C ≫ normHom C = 0`, since it factors
through `kernel.ι (normHom C)` and `kernel.ι (normHom C) ≫ normHom C = 0`.  This
proves candidate 1 cannot carry the nonzero corner LIFT `fun _ => E`, so any
valid LIFT-carrying reconciliation must NOT factor through the kernel. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1): norm-collapse
-- reconciliation is norm-neutral
theorem indShiftDownNormReconcile_comp_normHom (C : Rep k G) :
    indShiftDownNormReconcile C ≫ normHom C = 0 := by
  rw [indShiftDownNormReconcile, Category.assoc]
  unfold CFT.Foundations.shiftDown
  rw [kernel.condition, comp_zero]

/-! ### (S3/S4) The (-2,1)-frame target lift — E-preserving section-free route
(`cup-13-5-2-3-2-2-3-1-2-1-1-1-2-1-2`, `-3`; ROUTE RE-DETERMINED by
`cup-13-5-2-3-2-2-3-1-2-1-1-1-2-1-4`).

REFUTED ROUTE (removed).  An earlier draft built the (-2,1) naive lift as a
single `p = -1` naive lift `negSeamNaiveLift0 A B C φ a y` at the SINGLE base
element `a = (kernel.ι (normHom A)) (negSeamWM0 A x hx) 1 ∈ A` (the value of the
section element `W₀` at `1`).  That single-base collapse is REFUTED for the
binding LIFT clause: its total `normHom` is forced to be
`tateNegOneCupCochain A B C φ 0 z y` for a SINGLE `z : A`
(`normHom_negSeamNaiveLift0` + `normHom_negSeamAcyclicityCocycle0` +
`tateNegOneCupCochain_add`), whereas the corner element
`E = tateNegTwoQ1CupElement A B C φ x y` has, by `tateNegTwoQ1CupElement_eq_sum`
and `EquivariantValueFun` equivariance, a τ-DEPENDENT base `x ![τ⁻¹, 1]`
(`x ![1, τ] = A.ρ τ (x ![τ⁻¹, 1])`) that no fixed `A.ρ τ z` can reproduce.  A
τ-varying naive base is therefore essential.  (Full refutation R1–R3 in the
`notes:` of `cup-13-5-2-3-2-2-3-1-2-1-1-1-2-1-4`.)

CORRECT ROUTE (option A).  The E-preserving naive lift is the section-FREE
`negSeamTargetNaiveLiftM0` (defined above), whose base is the genuinely
τ-dependent `x ![1, t]` — `normHom_negSeamTargetNaiveLiftM0` already PROVES
`normHom C ∘ (naive) = fun _ => tateNegTwoQ1CupElement A B C φ x y`.  The DESCENT
is then repaired by a NORM-NEUTRAL, section-dependent `∂`-correction: the seam cup
cochain `ι (tateNegOneCupCochain (shiftDown A) B (shiftDown C)
(shiftDownPairingLeft A B C φ) 0 r y (fun _ => 1))` (with
`r = negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx (fun _ => 1)`,
in `ker N` by `negDegSeamPullback_zero_mem_kerN`) minus
`∂(negSeamTargetNaiveLiftM0)`, absorbed by the ALREADY-LANDED invariant-lift
machinery `exists_ind_invariant_normHom_eq_negSeamTargetLiftM0'` /
`exists_normImage_eq_negSeamTargetLiftM0'` (which take the correction cochain `w'`
and its primitive `P` and produce the invariant `c₀` fixing the norm class).
SHAPE CORRECTION (`cup-13-5-2-3-2-2-3-1-2-1-1-1-3-2`): those consumers now also
take a norm-neutral residual `w_neutral` with `normHom C ∘ w_neutral = ∂E`
(`E = tateNegTwoQ1CupElement A B C φ x y`) so the descent-repair RHS
`ι(seam) − ∂(naive) + w_neutral` is norm-neutral (the old residual-free `hw'` was
UNSATISFIABLE — it forced `∂E ≡ 0`, i.e. `E` G-invariant, which is false).  The
norm-neutral correction SHAPE is exactly `indShiftDownNormReconcile` (proven
norm-neutral, `indShiftDownNormReconcile_comp_normHom`).

REMAINING S3/S4 WORK (see the updated child descriptions):
  * S3 (`-2`): the differential lemma `d_negSeamTargetNaiveLiftM0` for the
    section-free naive — the `∂(negSeamTargetNaiveLiftM0)` entering the descent
    repair `hw'`.
  * S4 (`-3`): construct the correction cochain `w'` and primitive `P` (feeding
    `exists_ind_invariant_normHom_eq_negSeamTargetLiftM0'`) and assemble the
    corrected target lift with LIFT `= fun _ => E` and the g-dependent descent.
    KEY CRUX: `w'` exists pointwise iff `∂(naive) g − ι(seam) g ∈ ker (normHom C)`;
    since `normHom` is a chain map this discrepancy is `g ↦ C.ρ (g 0) E − E`, the
    exact norm-class obstruction the invariant-lift machinery `q ∈ N·C` (crux
    child `cup-13-5-2-3-2-2-3-1-2-1-1-1-3-1`) discharges. -/

/-- **(-2,1)/index-0 norm-neutral reconcile-acyclicity summand**
(deliverable (1) helper of `cup-13-5-2-3-2-2-3-1-2-1-1-2`; blueprint
`cup:tate-explicit` Prop. 2.14, case p = -2, target degree -1).

The degree-0 acyclicity-correction cocycle `negSeamAcyclicityCocycle0` for the
residual `δ := r − W₀` at the `shiftDown A` level (`r = negDegSeamPullback …
(fun _ => 1)`, `W₀ = negSeamWM0 A x hx = negSeamW (shiftDown A) r hr`; its norm
and coinvariant class both vanish by `norm_negSeamSub`/`coinvariantsMk_negSeamSub`
at the `shiftDown A` level), landed in `ind (shiftDown C)`, then reconciled to
`ind C` by the norm-collapse bridge `indShiftDownNormReconcile C`.  Because that
bridge factors through `kernel.ι (normHom C)`
(`indShiftDownNormReconcile_comp_normHom`), this whole summand is NORM-VANISHING —
it does not touch the LIFT clause. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, deg -1): reconcile-acyclicity summand
noncomputable def negSeamAcyclicityReconcileM0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (Fin 0 → G) → ind C :=
  let r : CFT.Foundations.shiftDown A :=
    (CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
        (Fin 1 → G) → (CFT.Foundations.shiftDownShortComplex A).X₁) (fun _ => (1 : G))
  let hr : (CFT.Foundations.normCoinvariantsToInvariants (CFT.Foundations.shiftDown A)).hom
      (((Rep.coinvariantsMk k G).app (CFT.Foundations.shiftDown A)).hom r) = 0 :=
    CFT.Foundations.negDegSeamPullback_zero_mem_kerN
      (shiftDownShortComplex_shortExact A) x hx
  fun σ => (indShiftDownNormReconcile C).hom
    (negSeamAcyclicityCocycle0 (CFT.Foundations.shiftDown A) B
      (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ)
      (r - negSeamW (CFT.Foundations.shiftDown A) r hr)
      (norm_negSeamSub (CFT.Foundations.shiftDown A) r hr)
      (coinvariantsMk_negSeamSub (CFT.Foundations.shiftDown A) r hr)
      y hy σ)

/-- **The reconcile-acyclicity summand is norm-vanishing** (deliverable (2)
helper).  `normHom C ∘ (reconcile-acyclicity) = 0`, because it factors pointwise
through `indShiftDownNormReconcile C` and
`indShiftDownNormReconcile C ≫ normHom C = 0`
(`indShiftDownNormReconcile_comp_normHom`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, deg -1): reconcile summand norm-vanishing
theorem normHom_negSeamAcyclicityReconcileM0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
        (negSeamAcyclicityReconcileM0 A B C φ x hx y hy) = 0 := by
  have hcomp : ∀ v : ind (CFT.Foundations.shiftDown C),
      (normHom C).hom ((indShiftDownNormReconcile C).hom v) = 0 := by
    intro v
    have h2 : (indShiftDownNormReconcile C ≫ normHom C).hom
        = (0 : ind (CFT.Foundations.shiftDown C) ⟶ C).hom := by
      rw [indShiftDownNormReconcile_comp_normHom]
    rw [Rep.hom_comp] at h2
    have hp := congr($h2 v)
    rw [Representation.IntertwiningMap.comp_apply] at hp
    rw [hp]; rfl
  funext σ
  rw [groupCohomology.cochainsMap_id_f_apply, Function.comp_apply]
  simp only [negSeamAcyclicityReconcileM0]
  exact hcomp _

/-- **The corrected `(-2,1)`/index-0 SECTION target lift `u₀ := u_naive + (recon∘h₀)`**
(deliverable (1) of `cup-13-5-2-3-2-2-3-1-2-1-1-2`; blueprint `cup:tate-explicit`
Prop. 2.14, case p = -2, target degree -1; `thm:finrec-explicit`).

Mirror of the fully-proven p = -1 `negSeamTargetLift0`
(= `negSeamNaiveLift0 (negSeamW …) y + negSeamAcyclicityCocycle0 (x − negSeamW) …`),
run one dimension down.  The LIFT carrier is the section-free naive lift
`negSeamTargetNaiveLiftM0` (whose `normHom` is the corner element `E =
tateNegTwoQ1CupElement A B C φ x y`, `normHom_negSeamTargetNaiveLiftM0`), and the
second summand is the norm-neutral reconcile-acyclicity cocycle
`negSeamAcyclicityReconcileM0` (built from `negSeamWM0`,
`indShiftDownNormReconcile`), which vanishes under `normHom C`
(`normHom_negSeamAcyclicityReconcileM0`), so it does not touch the LIFT clause. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, deg -1): (1) corrected target lift u₀
noncomputable def negSeamTargetLiftM0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (Fin 0 → G) → ind C :=
  negSeamTargetNaiveLiftM0 A B C φ x hx y hy
    + negSeamAcyclicityReconcileM0 A B C φ x hx y hy

/-- **LIFT (2), `(-2,1)` frame, target index 0** (deliverable (2) of
`cup-13-5-2-3-2-2-3-1-2-1-1-2`).  `normHom C ∘ u₀ = fun _ => E` with
`E = tateNegTwoQ1CupElement A B C φ x y` — the same value as the naive lift
(`normHom_negSeamTargetNaiveLiftM0`), since the reconcile-acyclicity summand is
norm-vanishing (`normHom_negSeamAcyclicityReconcileM0`).  Exact analogue of
`normHom_negSeamTargetLift0` (p = -1). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, deg -1): (2) LIFT (-2,1 frame)
theorem normHom_negSeamTargetLiftM0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
        (negSeamTargetLiftM0 A B C φ x hx y hy)
      = fun _ : Fin 0 → G => tateNegTwoQ1CupElement A B C φ x y := by
  rw [negSeamTargetLiftM0, map_add, normHom_negSeamTargetNaiveLiftM0,
    normHom_negSeamAcyclicityReconcileM0, add_zero]

/-! ### DESCENT clause (3): refuted as literally stated; deferred to child
`cup-13-5-2-3-2-2-3-1-2-1-1-2-1`.

The deliverable's DESCENT clause (3) asks for
`kernel.ι (normHom C) ∘ (section seam cup 1-cochain) = ∂(negSeamTargetLiftM0) …`.
This is **impossible together with the LIFT clause (2)**, by a construction-
INDEPENDENT chain-map argument:

  * (2) forces `(cochainsMap id (normHom C)).f 0 u₀ = fun _ => E`, hence
    (`cochainsMap` is a chain map, commuting with `∂`)
    `(cochainsMap id (normHom C)).f 1 (∂u₀) = ∂(fun _ => E) = g ↦ C.ρ (g 0) E − E`.
  * The LHS of (3) is `kernel.ι (normHom C) ∘ (seam)`, and
    `kernel.ι (normHom C) ≫ normHom C = 0`, so `normHom C` of the LHS is `0`.
  * If (3) held, `normHom C` of `∂u₀` would be BOTH `g ↦ C.ρ (g 0) E − E` and `0`.

Since the corner element `E = tateNegTwoQ1CupElement A B C φ x y` is in `ker N`
but NOT `G`-invariant (`C.ρ (g 0) E ≠ E` in general — this is exactly the corner
that refutes the invariant-lift route, see the parent task text), these two are
unequal, so (3) is FALSE for EVERY `u₀` satisfying (2).  The residual coboundary
`g ↦ C.ρ (g 0) E − E` is norm-vanishing (`N E = 0`), and the CORRECT descent
carries it as an extra norm-neutral term supplied by the augmentation-preimage
(the `exists_negSeamSection_cancellation_m0_augmentation_preimage` content at
`TateExplicit.lean` L3826).  The corrected descent is now LANDED just below as
`kernelι_negSeamCupCochain_eq_d_targetLiftM0` (task
`cup-13-5-2-3-2-2-3-1-2-1-1-2-1`), in the corrected existence form carrying the
norm-neutral residual `w_neutral`. -/

-- Long proof (53 lines), the three questions: (1) necessary? Yes: the obstruction lies pointwise in
-- `ker normHom` (`hker`), and the descent `w'` is read off from exactness. (2) lemma to extract?
-- No: one exactness application and one pointwise computation. (3) suboptimal or circular? No.
open CFT.Foundations CategoryTheory.Limits in
/-- **DESCENT clause (3), corrected `(-2,1)`/index-0 target lift**
(deliverable (3) of `cup-13-5-2-3-2-2-3-1-2-1-1-2-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p = -2`, target degree `-1`; `thm:finrec-explicit`).

The literal clause (3) — `kernel.ι (normHom C) ∘ (constant seam cup 1-cochain) =
∂(negSeamTargetLiftM0) …` on the nose — is REFUTED (see the section comment just
above): together with the LIFT clause (2) it forces `∂E ≡ 0`, i.e. the corner
element `E = tateNegTwoQ1CupElement A B C φ x y` `G`-invariant, which fails since
`E ∈ ker N` is not invariant.  The CORRECT descent carries the norm-vanishing
residual `g ↦ C.ρ (g 0) E − E = ∂E` as an extra term.

Here the residual is packaged as an abstract norm-neutral cochain `w_neutral` with
`normHom C ∘ w_neutral = normHom C ∘ ∂(negSeamTargetNaiveLiftM0)` (hypothesis
`hwn`; the RHS is exactly `∂E` by the chain-map computation
`normHom_negSeamTargetNaiveLiftM0` + `cochainsMap`-commutation).  This matches the
CORRECTED consumer shape of `exists_normImage_eq_negSeamTargetLiftM0'` /
`exists_ind_invariant_normHom_eq_negSeamTargetLiftM0'` /
`negSeamTargetSeamClassM0_zero` exactly, so this descent directly supplies their
descent-repair data `(w', hw')`.

CONTENT (non-tautological).  The repair cochain `w'` valued in `shiftDown C` EXISTS
because the descent-repair RHS `ι(seam const) − ∂(naive)(reindex g) + w_neutral g`
lands in `ker (normHom C) = im (kernel.ι (normHom C))` pointwise:
`normHom C` kills `ι(seam const)` (`kernel.condition`) and, by `hwn`,
`normHom C (w_neutral g) = normHom C (∂naive)`, so the whole residual has
`normHom C`-image `0 − ∂E + ∂E = 0`.  Underlying-module exactness of the norm SES
(`negSeam_exact`) then produces the pointwise preimage `w'`.  Without `hwn` this is
FALSE (`ι(seam) − ∂u₀` alone is NOT norm-neutral — the M0 refutation), so this is
genuine content, not a restatement.  The concrete `w_neutral` (from the
augmentation-preimage `c₀`) is a downstream deliverable that feeds this theorem;
this descent is deliberately agnostic to that construction, keeping it independent
of `cup-13-5-2-3-2-2-3-1-2-1-1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, target degree -1): (3) corrected DESCENT
theorem kernelι_negSeamCupCochain_eq_d_targetLiftM0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0)
    (w_neutral : (Fin (0 + 1) → G) → ind C)
    (hwn : (fun g => (normHom C).hom (w_neutral g))
        = fun g => (normHom C).hom
            ((groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
              (negSeamTargetNaiveLiftM0 A B C φ x hx y hy)
              (fun j => g (Fin.natAdd 0 j)))) :
    ∃ w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C,
      (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y (fun _ => (1 : G)))
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negSeamTargetNaiveLiftM0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j))
              + w_neutral g := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  -- Each RHS coordinate lies in `ker (normHom C)`: the constant seam pullback is an
  -- `ι`-image (norm 0 by `kernel.condition`), and `w_neutral` cancels the
  -- `normHom C`-image of `∂naive` by `hwn`.
  have hker : ∀ g : Fin (0 + 1) → G,
      (normHom C).hom
          ((kernel.ι (normHom C)).hom
              (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx :
                    (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                y (fun _ => (1 : G)))
            - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                (negSeamTargetNaiveLiftM0 A B C φ x hx y hy)
                (fun j => g (Fin.natAdd 0 j))
            + w_neutral g) = 0 := by
    intro g
    rw [map_add, map_sub]
    have hseam : (normHom C).hom
        ((kernel.ι (normHom C)).hom
          (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
            (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
            ((CFT.Foundations.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) 0 x hx :
                (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
            y (fun _ => (1 : G)))) = 0 := by
      have hcomp : (normHom C).hom
          ((kernel.ι (normHom C)).hom
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
              (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
              y (fun _ => (1 : G))))
          = (kernel.ι (normHom C) ≫ normHom C).hom
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
              (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
              y (fun _ => (1 : G))) := rfl
      rw [hcomp, kernel.condition]; rfl
    rw [hseam]
    have hw := congrFun hwn g
    simp only at hw
    rw [hw]
    abel
  choose w' hw'pt using (fun g => negSeam_exact hS (hker g))
  refine ⟨w', ?_⟩
  funext g
  exact hw'pt g

end NegSeamTargetLift

-- Long proof (51 lines), the three questions: (1) necessary? Yes: the template
-- `tateδ_tateCocycleClass` is applied to the shifted cochain `P` after transporting it along the
-- degree identity `0 + (m + 2) = m + 1 + 1` (`hd0 ▸ P`, `tcc_bridge`). (2) lemma to extract?
-- `tcc_bridge` (cocycle classes along a degree identity) is the only general step and is used once.
-- (3) suboptimal or circular? No.
/-- **Target-seam `TateCohomology.δ` identity** (deliverable (i) of `cup-13-3-2-2-2-1`;
blueprint `cup:tate-explicit`, Prop. 2.14, p = -1 branch, q = m + 2).  Through the
second short exact sequence `SC = shiftDownShortComplex C`
(`0 → shiftDown C → Ind_G C → C → 0`), the Tate connecting map
`TateCohomology.δ hSC (m+1) : Ĥ^{m+1}(C) → Ĥ^{m+2}(shiftDown C)` sends the class of the
explicit `(m+1)`-cochain `tateNegOneCupCochain A B C φ (m+1) x y` to the class of
the `shiftDownPairingLeft`-pushed `p = 0` explicit cupCochain
`P = shiftDownPairingLeft ∘ cupCochain (shiftDown A) B 0 (m+2) (fun _ => x') y`,
where `x'` is the first-slot seam element produced by
`tateδ_tateNegOneClass` (deliverable (a)).  The `0 + (m+2)` degree form is kept
throughout (it is *not* defeq to `m+2`); the degree bridge
`((0+(m+2):ℕ):ℤ) = ((m+1:ℕ):ℤ)+1` goes through `eqToHom`.

Proof route: the positive-seam template `tateδ_tateCocycleClass` with
`S := shiftDownShortComplex C`, `q := m+1`, `y := tateNegOneCupCochain …`;
exhibit the cochain lift `u` through `SC.g = normHom C` and the descent cochain
`x_desc` with `SC.f ∘ x_desc = ∂u`, then identify `x_desc` with `P` via the
element-level formulas `kernelι_negSeamPullback_shiftDown_apply`,
`shiftDownPairingLeft_kernelι_apply` and the `Fin.cons τ⁻¹ σ` reindexing. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch)
theorem tateNegOneCupCochain_tateδ_target (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) ((m + 1 : ℕ) : ℤ)).hom
        (tateCocycleClass C (m + 1) (tateNegOneCupCochain A B C φ (m + 1) x y)
          (tateNegOneCupCochain_isCocycle A B C φ x hx m y hy))
      = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
          (show ((0 + (m + 2) : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring))).hom
          (tateCocycleClass (CFT.Foundations.shiftDown C) (0 + (m + 2))
            (fun g => (shiftDownPairingLeft A B C φ).hom
              (cupCochain (CFT.Foundations.shiftDown A) B 0 (m + 2)
                (fun _ => CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
                  ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩) y g))
            (shiftDownPairingLeft_negSeamCupCochain_isCocycle A B C φ x hx m y hy)) := by
  have hSC := shiftDownShortComplex_shortExact C
  have hd0 : (0 + (m + 2)) = (m + 1 + 1) := by omega
  -- Abbreviate the negative-seam descent cochain `P'` (lives in `shiftDown C`).
  set P : (Fin (0 + (m + 2)) → G) → CFT.Foundations.shiftDown C :=
    fun g => (shiftDownPairingLeft A B C φ).hom
      (cupCochain (CFT.Foundations.shiftDown A) B 0 (m + 2)
        (fun _ => CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact A)
          ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩) y g) with hPdef
  have hP0 : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (0 + (m + 2)) P = 0 :=
    shiftDownPairingLeft_negSeamCupCochain_isCocycle A B C φ x hx m y hy
  -- Transport cocycle-ness along the degree equality `0+(m+2) = m+1+1`.
  have hXc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (m + 1 + 1) (hd0 ▸ P) = 0 := by
    have hgen : ∀ (b : ℕ) (h : (0 + (m + 2)) = b),
        inhomogeneousCochains.d (CFT.Foundations.shiftDown C) b (h ▸ P) = 0 := by
      intro b h; subst h; exact hP0
    exact hgen _ hd0
  -- DESCENT (2), reindexed to the template degree `m+1+1`.
  have hX : (shiftDownShortComplex C).f.hom ∘ (hd0 ▸ P)
      = (groupCohomology.inhomogeneousCochains (shiftDownShortComplex C).X₂).d (m + 1) (m + 1 + 1)
          (negSeamTargetLift A B C φ x hx m y hy) := by
    funext g
    have hre : (hd0 ▸ P) g = P (fun i => g (Fin.cast hd0 i)) := by
      rw [eqRec_cochain]
    have harg : (fun j => (fun i => g (Fin.cast hd0 i)) (Fin.natAdd 0 j)) = g := by
      funext j
      change g (Fin.cast hd0 (Fin.natAdd 0 j)) = g j
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, Nat.zero_add]
    change (kernel.ι (normHom C)).hom ((hd0 ▸ P) g) = _
    rw [hre, kernelι_negSeamCupCochain_eq_d_targetLift A B C φ x hx m y hy
        (fun i => g (Fin.cast hd0 i)), harg]
    rfl
  -- Positive-seam template `tateδ_tateCocycleClass` (q := m+1).
  have htmpl := tateδ_tateCocycleClass hSC (m + 1)
    (tateNegOneCupCochain A B C φ (m + 1) x y)
    (tateNegOneCupCochain_isCocycle A B C φ x hx m y hy)
    (negSeamTargetLift A B C φ x hx m y hy)
    (normHom_negSeamTargetLift A B C φ x hx m y hy)
    (hd0 ▸ P) hX hXc
  refine htmpl.trans ?_
  -- Bridge the target class from degree `m+1+1` back to `0+(m+2)`.
  have tcc_bridge : ∀ (b : ℕ) [NeZero b] (h : (0 + (m + 2)) = b)
      (hb' : inhomogeneousCochains.d (shiftDownShortComplex C).X₁ b (h ▸ P) = 0),
      tateCocycleClass (shiftDownShortComplex C).X₁ b (h ▸ P) hb'
        = (eqToHom (congrArg (tateCohomology (shiftDownShortComplex C).X₁)
            (show ((0 + (m + 2) : ℕ) : ℤ) = ((b : ℕ) : ℤ) from by exact_mod_cast h))).hom
            (tateCocycleClass (shiftDownShortComplex C).X₁ (0 + (m + 2)) P hP0) := by
    intro b _ h; subst h; intro hb'; rfl
  rw [tcc_bridge (m + 1 + 1) hd0 hXc, ← ModuleCat.comp_apply, eqToHom_trans]
  rfl

/-- **Element-level `TateCohomology.δ (-1)` on the shiftDown norm-kernel representative**
(deliverable of `cup-13-4-1`; shared machinery for `cup-13-3` and `cup-13-4-2`).

For `A : Rep k G` (finite `G`) and a norm-kernel element `x ∈ ₙA = ker N_G`
(`hx : N_G [x] = 0`, encoding `x̄ ∈ Ĥ⁻¹(A)` via `tateNegOneClass`), the Tate
connecting map of the first-slot dimension-shift sequence
`SA = shiftDownShortComplex A` (`0 → shiftDown A → Ind_G A →[ν] A → 0`,
short exact via `shiftDownShortComplex_shortExact A`) sends `tateNegOneClass A x hx`
to the degree-`0` class `tateH0Class (shiftDown A) …` of the negative-seam pullback
representative — the natural lift of `x` into `shiftDown A = ker(normHom A)`
produced by the snake recipe (lift `[x]` along a section of `ν`, apply the seam
differential `∂⁰ = N_G`, pull back along the mono `kernel.ι (normHom A)`).

This is the shiftDown specialisation of the general `tateδ_tateNegOneClass`, using
`SA.X₃ = A` and `SA.X₁ = shiftDown A` definitionally.  Since `Ind_G A` is
Tate-acyclic in every degree (`isZero_tateCohomology_ind_full A`), this `TateCohomology.δ` is
an isomorphism (`isIso_tateδ_of_acyclic_middle` / `tateδIsoOfAcyclicMiddle`); the
lemma pins the isomorphism down on the explicit representative.  The concrete
`Ind_G A`-function underlying the pullback representative is given pointwise by
`kernelι_negSeamPullback_shiftDown_apply`. -/
-- blueprint.tex foundations:dim-shift; cup:tate-explicit (Prop. 2.14, p = -1 branch)
theorem tateδ_shiftDown_tateNegOneClass (A : Rep k G) (x : A)
    (hx : (normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)).hom (tateNegOneClass A x hx)
      = tateH0Class (shiftDown A)
          ⟨negSeamPullback (shiftDownShortComplex_shortExact A)
              ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩,
            negSeamPullback_mem_invariants (shiftDownShortComplex_shortExact A) _⟩ :=
  tateδ_tateNegOneClass (shiftDownShortComplex_shortExact A) x hx

/-- **Source-slot dimension-shift seam at the `n = 0` boundary
(`Ĥ⁻²(A) → Ĥ⁻¹(shiftDown A)`)** (`cup-13-5-2-1`; blueprint
`cup:tate-explicit`, Prop. 2.14 boundary case `p = -2`; `foundations:dim-shift`).

One degree below `tateδ_shiftDown_tateNegOneClass`: the Tate connecting map of the
first-slot dimension-shift short exact sequence `SA = shiftDownShortComplex A`
(`0 → shiftDown A → Ind_G A →[ν] A → 0`) at degree `-2` sends the
complete-resolution class `tateNegClass A 1 x hx ∈ Ĥ⁻²(A)` to the
degree-`(-1)` (`ker N_G`) class `tateNegOneClass (shiftDown A) r hr` of the
norm-kernel representative `r`.

This is the `n = 0` boundary case: unlike the general `p ≤ -2` lemma
`tateδ_shiftDown_tateNegClass` (which requires `[NeZero n]` and lands in a
`tateNegClass`), the target degree `-1` is genuinely the `ker N_G` /
coinvariants model `tateNegOneClass`, so the class identity is a distinct lemma.
It is the shiftDown specialisation of the general-SES boundary lemma
`tateδ_tateNegClass_boundary`, using `SA.X₃ = A` and `SA.X₁ = shiftDown A`
definitionally (mirroring `tateδ_shiftDown_tateNegOneClass = tateδ_tateNegOneClass …`).
The representative `r` is the seam pullback `negDegSeamPullback SA 0 x hx`
evaluated at the identity tuple `fun _ => 1`, and `hr` its `ker N_G` membership
(`negDegSeamPullback_zero_mem_kerN`). -/
-- blueprint.tex foundations:dim-shift; cup:tate-explicit (Prop. 2.14, boundary p = -2)
theorem tateδ_shiftDown_tateNegClass_boundary (A : Rep k G) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact A) (-2)).hom
        (tateNegClass A 1 x hx)
      = tateNegOneClass (shiftDown A)
          ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
              : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
          (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
            (shiftDownShortComplex_shortExact A) x hx) :=
  tateδ_tateNegClass_boundary (shiftDownShortComplex_shortExact A) x hx

/-- **Element-level `TateCohomology.δ (negSucc (n+1))` on the shiftDown complete-resolution
representative, general negative degree `p ≤ -2`** (deliverable (b) of
`profinite-cup-1-1-1-1-3-2-2`; blueprint `cup:tate-explicit`, Prop. 2.14 case
`p ≤ -2`; `foundations:dim-shift`).  The general-`n` analogue of
`tateδ_shiftDown_tateNegOneClass` (which handles `n = 0`, degree `-1 → 0`).

For `A : Rep k G` (finite `G`), `n ≥ 1` (`[NeZero n]`), and a complete-resolution
cocycle `x : (Fin (n+2) → G) → A` (given by its `G`-equivariant value function,
with `hx : IsCompleteResolutionCocycle A (n+1) x`, encoding
`x̄ ∈ Ĥ⁻⁽ⁿ⁺²⁾(A)` via `tateNegClass`), the Tate connecting map of the
first-slot dimension-shift short exact sequence
`SA = shiftDownShortComplex A` (`0 → shiftDown A → Ind_G A →[ν] A → 0`,
short exact via `shiftDownShortComplex_shortExact A`) at degree
`Int.negSucc (n+1)` sends `tateNegClass A (n+1) x hx` to
`tateNegClass (shiftDown A) n x' hx'`, where
`x' = negDegSeamPullback (shiftDownShortComplex_shortExact A) n x hx` is the
seam-shifted complete-resolution cochain on `shiftDown A` produced by the
dimension-shift recipe (the general-degree analogue of the `negSeamPullback`
construction used at `n = 0`), and
`hx' = negDegSeamPullback_isCocycle (shiftDownShortComplex_shortExact A) n x hx`
is its complete-resolution cocycle proof.

This is the shiftDown specialisation of the general
`CFT.Foundations.tateδ_tateNegClass`, using `SA.X₃ = A` and
`SA.X₁ = shiftDown A` definitionally (mirroring
`tateδ_shiftDown_tateNegOneClass = tateδ_tateNegOneClass …`).  Since `Ind_G A` is
Tate-acyclic in every degree (`isZero_tateCohomology_ind_full A`), this `TateCohomology.δ`
is an isomorphism (`isIso_tateδ_of_acyclic_middle` / `tateδIsoOfAcyclicMiddle`);
the lemma pins the isomorphism down on the explicit representative. -/
-- blueprint.tex foundations:dim-shift; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
theorem tateδ_shiftDown_tateNegClass (A : Rep k G) [DecidableEq G] (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (n + 1) x) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact A)
          (Int.negSucc (n + 1))).hom (tateNegClass A (n + 1) x hx)
      = tateNegClass (shiftDown A) n
          (CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) n x hx)
          (CFT.Foundations.negDegSeamPullback_isCocycle
            (shiftDownShortComplex_shortExact A) n x hx) :=
  CFT.Foundations.tateδ_tateNegClass (shiftDownShortComplex_shortExact A) n x hx

/-- **Section-FREE (canonical) `shiftDown` analogue of `tateδ_shiftDown_tateNegClass`**
(blueprint.tex `foundations:dim-shift`; `cup:tate-explicit` Prop. 2.14 case `p ≤ -2`;
route-(i) decision `tasks/sources/PP-ROUTE-CANONICAL-DECISION.md`,
`tasks/sources/FACESUM-REFUTATION.md`).  Identical to `tateδ_shiftDown_tateNegClass`
but with the *section-FREE* canonical seam pullback
`negDegSeamPullbackCanon` (the route-(i) replacement fed to the PP cocycle) in place
of the arbitrary-section `negDegSeamPullback`.  The `shiftDown` specialisation of
`CFT.Foundations.tateδ_tateNegClass_canon`, using `SA.X₃ = A` and
`SA.X₁ = shiftDown A` definitionally.  The abstract Tate connecting map is
section-independent on the left (`tateNegClass A (n+1) x hx`), so both this and
`tateδ_shiftDown_tateNegClass` compute the *same* `TateCohomology.δ …` value; that shared LHS
is the pivot for the bridge `tateNegClass_negDegSeamPullbackCanon_eq`. -/
-- blueprint.tex foundations:dim-shift; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
theorem tateδ_shiftDown_tateNegClass_canon (A : Rep k G) [DecidableEq G] (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (n + 1) x) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact A)
          (Int.negSucc (n + 1))).hom (tateNegClass A (n + 1) x hx)
      = tateNegClass (shiftDown A) n
          (CFT.Foundations.negDegSeamPullbackCanon A n x hx)
          (CFT.Foundations.negDegSeamPullbackCanon_isCocycle A n x hx) :=
  CFT.Foundations.tateδ_tateNegClass_canon A n x hx

/-- **Bridge: the canonical and arbitrary-section seam pullbacks carry the SAME
negative-degree Tate class** (blueprint.tex `foundations:dim-shift`;
`cup:tate-explicit` Prop. 2.14 case `p ≤ -2`; route-(i) decision
`tasks/sources/PP-ROUTE-CANONICAL-DECISION.md`, `tasks/sources/FACESUM-REFUTATION.md`).

The route-(i) descent output lands on the section-FREE canonical representative
`negDegSeamPullbackCanon`, while the blueprint-faithful cup-formula RHS
(`tateCup_shiftDown_tateNegClass_q0_explicit`) is phrased with the arbitrary-section
`negDegSeamPullback`.  Both classes equal the *same* section-independent value
`TateCohomology.δ (shiftDownShortComplex_shortExact A) (Int.negSucc (m+1)) (tateNegClass A (m+1) x
hx)`
(via `tateδ_shiftDown_tateNegClass_canon` and `tateδ_shiftDown_tateNegClass`
respectively — the LHS `tateNegClass A (m+1) x hx` and the connecting map do not
depend on the section), so the two classes coincide.  This is the reconciliation the
PP-route canonical restatement needs to keep the cup-formula cascade compiling.

Faithfulness: no added/weakened hypotheses; both representatives cover the same `x`,
and the class equality is a genuine theorem — the connecting map is well defined on
classes. -/
-- blueprint.tex foundations:dim-shift; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
theorem tateNegClass_negDegSeamPullbackCanon_eq (A : Rep k G) [DecidableEq G] (m : ℕ) [NeZero m]
    (x : Rep.EquivariantValueFun A (Fin (m + 1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x) :
    tateNegClass (shiftDown A) m
        (CFT.Foundations.negDegSeamPullbackCanon A m x hx)
        (CFT.Foundations.negDegSeamPullbackCanon_isCocycle A m x hx)
      = tateNegClass (shiftDown A) m
        (CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) m x hx)
        (CFT.Foundations.negDegSeamPullback_isCocycle
          (shiftDownShortComplex_shortExact A) m x hx) := by
  rw [← tateδ_shiftDown_tateNegClass_canon A m x hx,
    ← tateδ_shiftDown_tateNegClass A m x hx]

/-- **The `shiftDownPairingLeft`-pushed general-`n` explicit negative cup cochain is a
genuine cocycle** (the `hcoc'` obligation feeding the target-seam `TateCohomology.δ` identity for
the `p ≤ -2` branch).  This is the general-`n` analogue of
`shiftDownPairingLeft_negSeamCupCochain_isCocycle` (the `n = 0 / p = -1` case, which
uses `cupCochain` + `d_cochain_comp_eq_zero`).  Here the pushed pairing is baked into
`tateNegCupCochain` itself (its `φ` argument is `shiftDownPairingLeft A B C φ`), the
first-slot representative is the seam-shifted complete-resolution cochain
`x' = negDegSeamPullback (shiftDownShortComplex_shortExact A) m x hx` on `shiftDown A`
(cocycle via `negDegSeamPullback_isCocycle`), and the second slot is the unchanged
`(m+1)+((q+1)+1)`-cocycle `y`.  Cocycle-ness is therefore exactly
`tateNegCupCochain_isCocycle` for the shifted data `(shiftDown A, B, shiftDown C,
shiftDownPairingLeft A B C φ)` at `n := m`, second index `q + 1`; the output degree is
`(q+1)+1`, one more than the source cup cochain's `q+1`, matching the `TateCohomology.δ` degree
bump. -/
-- blueprint.tex foundations:dim-shift; cup:tate-explicit (Prop. 2.14, case p ≤ -2)
theorem shiftDownPairingLeft_tateNegCupCochain_isCocycle (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) [DecidableEq G] (m : ℕ) [NeZero m]
    (x : Rep.EquivariantValueFun A (Fin (m + 1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (q : ℕ) (y : (Fin ((m + 1) + ((q + 1) + 1)) → G) → B)
    (hyh : CFT.Cup.IsHomogeneous B y)
    (hy : CFT.Cup.homogD B ((m + 1) + (q + 1)) y = 0) :
    CFT.Cup.IsHomogeneous (CFT.Foundations.shiftDown C)
        (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
          (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
          (CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) m x hx :
            (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁) y)
      ∧ CFT.Cup.homogD (CFT.Foundations.shiftDown C) (q + 1)
        (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
          (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
          (CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) m x hx :
            (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁) y) = 0 :=
  tateNegCupCochain_isCocycle (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
    (shiftDownPairingLeft A B C φ) m
    (CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) m x hx)
    (CFT.Foundations.negDegSeamPullback_isCocycle (shiftDownShortComplex_shortExact A) m x hx)
    (q + 1) y hyh hy

section NegDegSeamBoundaryDescent

open CFT.Foundations CategoryTheory.Limits

/-- **Homogeneity of the general-`n` naive `Ind_G C` lift** (of a `Psi`-homogenised
second slot).  `negDegSeamNaiveLift … x (Psi …)` is a homogeneous `Ind_G C`
cochain: reindexing the induced coordinate is `G`-equivariant because the first
slot `x` is `G`-equivariant (`x.2`) and the second slot `Psi …` is homogeneous
(`isHomogeneous_Psi`).  This is the hypothesis needed to run `Phi_homogD` on the
boundary target lift `negDegSeamTargetLift0Gen` (= `Phi (ind C) 0` of this lift). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): homogeneity of the naive ind lift
theorem isHomogeneous_negDegSeamNaiveLift (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (m q : ℕ) (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (y : (Fin ((m + 2) + q) → G) → B) :
    IsHomogeneous (ind C)
      (negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A)
        (Psi B ((m + 2) + q) y)) := by
  intro τ σ
  funext t
  rw [ind_ρ_apply, negDegSeamNaiveLift_apply, negDegSeamNaiveLift_apply, map_sum]
  refine Fintype.sum_bijective (fun (s : Fin (m + 1) → G) i => τ⁻¹ * s i) ?_ _ _
    (fun τ' => ?_)
  · refine Function.bijective_iff_has_inverse.2 ⟨fun s i => τ * s i, ?_, ?_⟩
    · intro s; funext i; group
    · intro s; funext i; group
  -- per-term equivariance identity, after the `τ' ↦ τ⁻¹ • τ'` reindex.
  have hcons : ∀ k : Fin (m + 2),
      τ * (Fin.cons (τ⁻¹ * t) (fun i => τ⁻¹ * τ' i) : Fin (m + 2) → G) k
        = (Fin.cons t τ' : Fin (m + 2) → G) k := by
    intro k
    induction k using Fin.cases with
    | zero => rw [Fin.cons_zero, Fin.cons_zero]; group
    | succ i => rw [Fin.cons_succ, Fin.cons_succ]; group
  have hcons_smul :
      (τ • (Fin.cons (τ⁻¹ * t) (fun i => τ⁻¹ * τ' i) : Fin (m + 2) → G)) = Fin.cons t τ' := by
    funext k; rw [Pi.smul_apply, smul_eq_mul]; exact hcons k
  rw [← Rep.hom_comm_apply]
  congr 1
  rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
  congr 1
  · -- first slot: `x (cons t τ') = A.ρ τ (x (cons (τ⁻¹ * t) (τ⁻¹ • τ')))`.
    rw [← x.2 τ (Fin.cons (τ⁻¹ * t) (fun i => τ⁻¹ * τ' i)), hcons_smul]
  · -- second slot: `Psi …` homogeneity pushes `B.ρ τ` inside as a pointwise `τ *`.
    rw [← isHomogeneous_Psi B ((m + 2) + q) y τ]
    refine congrArg _ ?_
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]; exact (hcons _).symm
    · rw [Fin.append_right, Fin.append_right]

omit [Finite G] in
/-- **Structural identity-face vanishing of a degree-`0` inhomogeneous coboundary.**
For any `0`-cochain `u : (Fin 0 → G) → M` and any `1`-tuple `g` with `g 0 = 1`,
the inhomogeneous differential vanishes: `(∂⁰u)(g) = M.ρ (g 0) u₀ - u₀ = u₀ - u₀ = 0`
(the two `Fin 0 → G` arguments coincide by `Subsingleton`, and `M.ρ 1 = id`).
This is the route-independent obstruction of `ROUTE2-C2-PROBE.py`'s DECISIVE
identity-face check, machine-checked: any `0`-cochain primitive has a coboundary
that is forced to vanish at the identity face. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, q=0): 0-cochain ∂⁰ id-face
-- cite: tasks/sources/ROUTE2-C2-PROBE.py (DECISIVE identity-face check)
theorem inhomogeneousCochains_d_zero_eq_zero_at_one (M : Rep k G) (u : (Fin 0 → G) → M)
    (g : Fin (0 + 1) → G) (hg : g 0 = 1) :
    inhomogeneousCochains.d M 0 u g = 0 := by
  simp only [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_one, hg, map_one]
  simp only [Module.End.one_apply, Fin.val_zero, zero_add, pow_one, neg_one_smul]
  rw [Subsingleton.elim (fun i : Fin 0 => g i.succ) (Fin.contractNth 0 (· * ·) g)]
  abel

/-- **Lean confirmation of the route re-decision obstruction**
(`profinite-cup-seamdescent-routecheck`, deliverable (1); blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`, `q = 0`).

The boundary target lift `negDegSeamTargetLift0Gen` is a `0`-cochain, so its
inhomogeneous coboundary `∂⁰u` is STRUCTURALLY zero at the identity face
(`g 0 = 1`), independently of `x`, `y`, and independently of `u`'s first-slot
value function.  Combined with the PROVEN descent half `LEFT = W-form`
(`kernel.ι(normHom C) ∘ tateNegCupCochain(negDegSeamPullback x) y`, via
`tateNegCupCochain_apply`/`shiftDownPairingLeft_kernelι_apply`/`negDegSeamPullback_spec`,
no `sorry`), this MACHINE-CHECKS that the descent identity
`kernelι_negDegSeamCupCochain_eq_d_targetLift0Gen` FORCES the `W`-form
`∑_τ φ(negDegSeamDiff τ ⊗ y)` to vanish at `g 0 = 1` — which
`tasks/sources/ROUTE2-C2-PROBE.py` (DECISIVE identity-face check) refutes with a
genuine complete-resolution cocycle `x` and `3`-cocycle `y`
(`LEFT(1_G) = ±3 ≠ 0`).  Hence `d_negDegSeamTargetLift0Gen_faceCollapse_core`
(the `sorry` at line 6369) is FALSE at the identity face, and route (2) — which
keeps `u` a `0`-cochain and only changes its first slot — CANNOT close it.
The fix must not be a `0`-cochain primitive: see this task's `notes:` (dossier
route (1), class-level boundary descent). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, q=0): id-face obstruction
-- cite: tasks/sources/ROUTE2-C2-PROBE.py, tasks/sources/FACESUM-REFUTATION.md
theorem d_negDegSeamTargetLift0Gen_vanishes_at_identity_face (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0)
    (g : Fin (0 + 1) → G) (hg : g 0 = 1) :
    (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
        (negDegSeamTargetLift0Gen A B C φ m x hx y hy) g = 0 := by
  have hdd : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1
      = inhomogeneousCochains.d (ind C) 0 :=
    groupCohomology.inhomogeneousCochains.d_def (ind C) 0
  rw [hdd]
  exact inhomogeneousCochains_d_zero_eq_zero_at_one (ind C)
    (negDegSeamTargetLift0Gen A B C φ m x hx y hy) g hg

end NegDegSeamBoundaryDescent

/-- **Cohomologous cocycles have equal Tate cocycle class.**  If two inhomogeneous
`(q+1)`-cocycles `a`, `b` differ by the coboundary `∂w` of a `q`-cochain `w`
(`hw : (fun g => a g - b g) = inhomogeneousCochains.d B q w`), then their
`tateCocycleClass`es agree.  Pure homological algebra: `groupCohomology.π`
(the projection `Zᵍ ↠ Hᵍ = cocycles ↠ homology`) kills boundaries, so the
difference `cocyclesMk a - cocyclesMk b = toCocycles w` maps to `0` under `π`
(`toCycles_comp_homologyπ`); the fixed iso `tateCohomologyIsoGroupCohomology`
transports the equality to `tateCohomology`.  Reusable for any coboundary
identification of Tate cocycle representatives. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): class equality up to a coboundary
theorem tateCocycleClass_eq_of_coboundary (B : Rep k G) (q : ℕ) [NeZero (q + 1)]
    (a b : (Fin (q + 1) → G) → B)
    (ha : inhomogeneousCochains.d B (q + 1) a = 0)
    (hb : inhomogeneousCochains.d B (q + 1) b = 0)
    (w : (Fin q → G) → B)
    (hw : (fun g => a g - b g) = inhomogeneousCochains.d B q w) :
    tateCocycleClass B (q + 1) a ha = tateCocycleClass B (q + 1) b hb := by
  -- Reduce to equality of the group-cohomology classes `π (cocyclesMk a) = π (cocyclesMk b)`.
  have key : (groupCohomology.π B (q + 1)).hom (groupCohomology.cocyclesMk a ha)
      = (groupCohomology.π B (q + 1)).hom (groupCohomology.cocyclesMk b hb) := by
    rw [← sub_eq_zero, ← map_sub]
    -- `cocyclesMk a - cocyclesMk b = toCocycles w`, checked after the mono `iCocycles`.
    have hd : groupCohomology.cocyclesMk a ha - groupCohomology.cocyclesMk b hb
        = (groupCohomology.toCocycles B q (q + 1)).hom w := by
      apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B (q + 1))).1 inferInstance
      rw [map_sub, groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
      have ht := ConcreteCategory.congr_hom
        ((groupCohomology.inhomogeneousCochains B).toCycles_i q (q + 1)) w
      simp only [CategoryTheory.comp_apply] at ht
      rw [ht]
      simp only [CochainComplex.of_d]
      funext g
      exact congrFun hw g
    rw [hd]
    have hz := ConcreteCategory.congr_hom
      ((groupCohomology.inhomogeneousCochains B).toCycles_comp_homologyπ q (q + 1)) w
    simp only [CategoryTheory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hz
    exact hz
  exact congrArg
    (fun z => (CFT.Foundations.tateCohomologyIsoGroupCohomology B (q + 1)).inv.hom z) key

-- Long proof (74 lines), the three questions: (1) necessary? Yes: extracted in this pass from
-- `tateδ_shiftDown_tateH0Class_cup_snake`; the primitive is `u - L₀` pulled back along `kernel.ι`
-- (`hnorm`), and the coboundary identity is checked through the mono `cochainsMap (kernel.ι)`
-- (`hw0`, `hRHS`, `hLHS`). (2) lemma to extract? The commutation `hRHS` is a Mathlib square; `hLHS`
-- uses `kernelι_negSeamCupCochain_eq_d_targetLift0`. (3) suboptimal or circular? No.
/-- Cohomologous step of `tateδ_shiftDown_tateH0Class_cup_snake`: for any lift `u` of
`v = tateNegOneCupCochain A B C φ 0 x y (fun _ => 1)` along `normHom C` and any snake descent
`xB` of `∂u`, the difference of `xB` and the shifted cup cocycle is the coboundary of an explicit
`0`-cochain of `shiftDown C`: the pull-back along `kernel.ι (normHom C)` of `u - L₀`, where
`L₀ = negSeamTargetLift0` is the degree-0 target lift
(`kernelι_negSeamCupCochain_eq_d_targetLift0`). -/
private theorem exists_shiftDown_coboundary_snakeDescent_sub_cup (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (x : A)
    (hx : (normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (u : (Fin 0 → G) → ind C)
    (hu : ∀ g, (normHom C).hom (u g) = tateNegOneCupCochain A B C φ 0 x y (fun _ => 1))
    (xB : (Fin (0 + 1) → G) → shiftDown C)
    (hxB : (kernel.ι (normHom C)).hom ∘ xB
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u) :
    ∃ w : (Fin 0 → G) → shiftDown C,
      (fun g => xB g
          - (shiftDownPairingLeft A B C φ).hom
              (cupCochain (shiftDown A) B 0 1
                (fun _ => (negSeamPullback (shiftDownShortComplex_shortExact A)
                  ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩ : shiftDown A))
                y g))
        = inhomogeneousCochains.d (shiftDown C) 0 w  := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  -- Degree-0 target lift `L₀ = L₀ W + h₀`: both `u` and `L₀` lift `v` along
  -- `normHom C`, so pointwise `u g - L₀ g ∈ ker(normHom C) = shiftDown C`.
  set L0 := negSeamTargetLift0 A B C φ x hx y hy with hL0def
  have hnorm : ∀ g : Fin 0 → G,
      (shiftDownShortComplex C).g.hom (u g - L0 g) = 0 := by
    intro g
    change (normHom C).hom (u g - L0 g) = 0
    rw [map_sub]
    have h1 := hu g
    have h2 : (normHom C).hom (L0 g) = tateNegOneCupCochain A B C φ 0 x y (fun _ => 1) := by
      have hc := congrFun (normHom_negSeamTargetLift0 A B C φ x hx y hy) g
      rw [groupCohomology.cochainsMap_id_f_apply] at hc
      simp only [Function.comp_apply] at hc
      rw [hL0def, hc]
      exact (congrArg (tateNegOneCupCochain A B C φ 0 x y)
        (Subsingleton.elim g (fun _ => 1)))
    rw [h1, h2, sub_self]
  -- Pointwise choice of `w` in `shiftDown C`.
  choose w hwpt using (fun g => negSeam_exact hS (hnorm g))
  refine ⟨w, ?_⟩
  -- Fold the difference `1`-cochain and reduce via the mono `kernel.ι (normHom C)`.
  set D : (Fin (0 + 1) → G) → shiftDown C := fun g => xB g
      - (shiftDownPairingLeft A B C φ).hom
          (cupCochain (shiftDown A) B 0 1
            (fun _ => (negSeamPullback (shiftDownShortComplex_shortExact A)
              ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩ : shiftDown A))
            y g) with hDdef
  -- Rephrase the target coboundary in complex form `(inhomogeneousCochains _).d 0 (0+1)`.
  rw [← groupCohomology.inhomogeneousCochains.d_def (shiftDown C) 0]
  have hmono : Function.Injective
      ⇑(ConcreteCategory.hom ((groupCohomology.cochainsMap (MonoidHom.id G)
        (kernel.ι (normHom C))).f (0 + 1))) :=
    (ModuleCat.mono_iff_injective _).1
      (groupCohomology.cochainsMap_id_f_map_mono (kernel.ι (normHom C)) (0 + 1))
  -- `cochainsMap` sends `w` (degree 0) to the ind-cochain `u - L₀`.
  have hw0 : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f 0 w
      = fun g => u g - L0 g := by
    rw [groupCohomology.cochainsMap_id_f_apply]; funext g; exact hwpt g
  -- RHS: `cochainsMap` commutes with `d` (comm square).
  have hRHS : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (0 + 1)
        ((groupCohomology.inhomogeneousCochains (shiftDown C)).d 0 (0 + 1) w)
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
          ((groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f 0 w) := by
    have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (ind C)).comm 0 (0 + 1)
    have h := ConcreteCategory.congr_hom hcomm w
    simp only [CategoryTheory.comp_apply] at h
    exact h.symm
  -- LHS: `cochainsMap` of the folded difference equals `∂(u - L₀)`.
  have hLHS : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (0 + 1) D
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) (fun g => u g - L0 g) := by
    rw [hDdef, groupCohomology.cochainsMap_id_f_apply]
    funext g
    have harg : (fun j => g (Fin.natAdd 0 j)) = g := by
      funext j; congr 1; apply Fin.ext
      simp only [Fin.val_natAdd, Nat.zero_add]
    have hsub : (fun g : Fin 0 → G => u g - L0 g) = u - L0 := rfl
    simp only [Function.comp_apply]
    refine (map_sub (kernel.ι (normHom C)).hom (xB g) _).trans ?_
    rw [hsub, map_sub, Pi.sub_apply]
    congr 1
    · exact congrFun hxB g
    · have hl := kernelι_negSeamCupCochain_eq_d_targetLift0 A B C φ x hx y hy g
      rw [harg] at hl
      exact hl
  have hcochain :
      (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (0 + 1) D
      = (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (0 + 1)
          ((groupCohomology.inhomogeneousCochains (shiftDown C)).d 0 (0 + 1) w) := by
    rw [hLHS, hRHS, hw0]
  exact hmono hcochain

-- Long proof (76 lines), the three questions: (1) necessary? Yes after extraction (154 → 76 lines):
-- build the section lift `u`, its snake descent `xB` and the cocycle check of `xB` through the mono
-- `cochainsMap (kernel.ι)`, then the cohomologous step
-- `exists_shiftDown_coboundary_snakeDescent_sub_cup`. (2) lemma to extract? Done (the cohomologous
-- step); the cocycle check `hxBc` is the same mono argument as in
-- `tateCup_p0_snake_representative`, but on the shiftDown sequence and in degree `0 + 1`. (3)
-- suboptimal or circular? No.
/-- **Snake-descent data + cochain-class equality for the `p = -1`, `q = 1`
target seam** (deliverable of `cup-13-4-2-2-1`; consumed by
`tateδ_shiftDown_tateH0Class_cup`).

This is the genuine cochain-level crux of the target (C-slot) seam, isolated so
that the compatibility lemma `tateδ_shiftDown_tateH0Class_cup` reduces to it by a
machine-checked glue proof (snake identity `tateδ_tateH0Class` + shifted cup
expansion `tateCup_explicit_p0_base_q1` + degree bookkeeping).

It asserts that the standard snake-lemma data exist for the degree-`0 → 1`
connecting map of `SC = shiftDownShortComplex C` applied to the invariant
`0`-cochain `(x ∪ y)() = tateNegOneCupCochain A B C φ 0 x y (fun _ => 1)`:
a cochain lift `u` of `(x∪y)()` along `normHom C` (`hu`), whose seam descent
`xB` (`kernel.ι (normHom C) ∘ xB = ∂u`, `hxB`) is a `1`-cocycle (`hxBc`); and
that the resulting `Ĥ¹(shiftDown C)` class agrees with the shifted `cupCochain`
cocycle of the `negSeamPullback` representative (the class produced by
`tateCup_explicit_p0_base_q1`).  The cohomology-class equality allows `xB` to
differ from the cup cochain by a coboundary.  The pointwise `ker(normHom C)`
computation is deferred to `cup-13-4-2-2-1-1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = -1 branch, q = 1 target seam (cochain level)
theorem tateδ_shiftDown_tateH0Class_cup_snake (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (hv : tateNegOneCupCochain A B C φ 0 x y (fun _ => 1) ∈ C.ρ.invariants)
    (hcc : inhomogeneousCochains.d (shiftDown C) (0 + 1)
        (fun g => (shiftDownPairingLeft A B C φ).hom
          (cupCochain (shiftDown A) B 0 1
            (fun _ => (negSeamPullback (shiftDownShortComplex_shortExact A)
              ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩ : shiftDown A))
            y g)) = 0) :
    ∃ (u : (Fin 0 → G) → ind C)
      (xB : (Fin (0 + 1) → G) → shiftDown C)
      (hxBc : inhomogeneousCochains.d (shiftDown C) (0 + 1) xB = 0),
      (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0 u
          = (groupCohomology.cochainsIso₀ C).inv.hom
              (tateNegOneCupCochain A B C φ 0 x y (fun _ => 1))
        ∧ (kernel.ι (normHom C)).hom ∘ xB
            = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u
        ∧ tateCocycleClass (shiftDown C) (0 + 1) xB hxBc
            = tateCocycleClass (shiftDown C) (0 + 1)
                (fun g => (shiftDownPairingLeft A B C φ).hom
                  (cupCochain (shiftDown A) B 0 1
                    (fun _ => (negSeamPullback (shiftDownShortComplex_shortExact A)
                      ⟨((Rep.coinvariantsMk k G).app A).hom x,
                        LinearMap.mem_ker.2 hx⟩ : shiftDown A))
                    y g))
                hcc := by
  classical
  have : NeZero (0 + 1) := by rw [Nat.zero_add]; infer_instance
  have hS := shiftDownShortComplex_shortExact C
  set v := tateNegOneCupCochain A B C φ 0 x y (fun _ => 1) with hvdef
  -- Witness `u`: the classical section lift of `v` along `normHom C`.
  set u : (Fin 0 → G) → ind C := fun _ => negSeamSection hS v with hudef
  -- `hu`: degree-0 `cochainsMap (normHom C)` sends `u` to `(cochainsIso₀ C).inv v`.
  have hu : (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0 u
      = (groupCohomology.cochainsIso₀ C).inv.hom v := by
    ext g
    change (normHom C).hom (negSeamSection hS v) = v
    exact negSeamSection_spec hS v
  -- The coboundary `∂u` lands in `ker (normHom C)`: `normHom C ∘ ∂u = ∂(y') = 0`.
  have hf1 : (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f (0 + 1)
        ((groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u) = 0 := by
    have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C) :
        groupCohomology.inhomogeneousCochains (ind C) ⟶
          groupCohomology.inhomogeneousCochains C).comm 0 (0 + 1)
    have h := ConcreteCategory.congr_hom hcomm u
    simp only [CategoryTheory.comp_apply] at h
    rw [hu] at h
    rw [← h]
    simp only [CochainComplex.of_d]
    exact d_cochainsIso₀_inv_invariant C ⟨v, hv⟩
  have hg0 : ∀ g : Fin (0 + 1) → G,
      (shiftDownShortComplex C).g.hom
          ((groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u g) = 0 := by
    intro g
    exact congrFun hf1 g
  -- Snake descent `xB` pointwise via underlying-module exactness (typed at `shiftDown C`).
  have hxexists : ∀ g : Fin (0 + 1) → G, ∃ w : shiftDown C,
      (kernel.ι (normHom C)).hom w
        = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u g := by
    intro g
    obtain ⟨w, hw⟩ := negSeam_exact hS (hg0 g)
    exact ⟨w, hw⟩
  choose xB hxBpt using hxexists
  have hxB : (kernel.ι (normHom C)).hom ∘ xB
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u := by
    funext g; exact hxBpt g
  -- `∂∂u = 0` (function-level), used to close cocycle-ness of the descent.
  have hddu : (groupCohomology.inhomogeneousCochains (ind C)).d (0 + 1) (0 + 1 + 1)
        ((groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]; simp
  -- `xB` is a `1`-cocycle: `kernel.ι (normHom C)` is a mono, and pointwise
  -- `kernel.ι ∘ ∂xB = ∂(kernel.ι ∘ xB) = ∂∂u = 0`.
  have hxBc : inhomogeneousCochains.d (shiftDown C) (0 + 1) xB = 0 := by
    have hcomm2 := (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (ind C)).comm (0 + 1) (0 + 1 + 1)
    have hmono : Function.Injective
        ⇑(ConcreteCategory.hom ((groupCohomology.cochainsMap (MonoidHom.id G)
          (kernel.ι (normHom C))).f (0 + 1 + 1))) :=
      (ModuleCat.mono_iff_injective _).1
        (groupCohomology.cochainsMap_id_f_map_mono (kernel.ι (normHom C)) (0 + 1 + 1))
    have hf1xB : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (0 + 1) xB
        = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u := by
      funext g; exact hxBpt g
    have h2 := ConcreteCategory.congr_hom hcomm2 xB
    simp only [CategoryTheory.comp_apply, CochainComplex.of_d] at h2 hddu
    have hkey : (ConcreteCategory.hom ((groupCohomology.cochainsMap (MonoidHom.id G)
          (kernel.ι (normHom C))).f (0 + 1 + 1)))
        ((ConcreteCategory.hom (inhomogeneousCochains.d (shiftDown C) (0 + 1))) xB) = 0 :=
      h2.symm.trans
        ((congrArg
            (fun z => (ConcreteCategory.hom (inhomogeneousCochains.d (ind C) (0 + 1))) z)
            hf1xB).trans (by simp only [CochainComplex.of_d]; exact hddu))
    exact hmono (hkey.trans (map_zero _).symm)
  refine ⟨u, xB, hxBc, hu, hxB, ?_⟩
  -- The two `1`-cocycles are cohomologous: the seam descent `xB` differs from the
  -- shifted `cupCochain` cocycle by the coboundary `∂w` of an explicit `0`-cochain
  -- `w` in `shiftDown C` (the genuine pointwise `ker(normHom C)` witness).  Given
  -- that witness, `tateCocycleClass_eq_of_coboundary` closes the class equality.
  obtain ⟨w, hw⟩ := exists_shiftDown_coboundary_snakeDescent_sub_cup A B C φ x hx y hy u
    (fun _ => negSeamSection_spec hS v) xB hxB
  exact tateCocycleClass_eq_of_coboundary (shiftDown C) 0 xB _ hxBc hcc w hw

-- Long proof (48 lines), the three questions: (1) necessary? Yes: it instantiates
-- `tateδ_shiftDown_tateH0Class_cup_snake` and converts its class identity through
-- `tateδ_tateCocycleClass` and the `H⁰` presentation (`hconv`). (2) lemma to extract? No: the snake
-- data are already a lemma. (3) suboptimal or circular? No.
/-- **Target-side seam identification for the `p = -1`, `q = 1` cup**
(blueprint `cup:tate-explicit`, Prop. 2.14, `p = -1` branch, boundary subcase
`q = 1`; deliverable of `cup-13-4-2-2`).

This is the target (C-slot) crux of the one-step dimension-shift derivation of
`tateCup_explicit_pNegOne_q1`.  It pins down, at the element level, how the
degree-`0 → 1` Tate connecting map of `SC = shiftDownShortComplex C` acts on the
target `Ĥ⁰(C)` class of the explicit boundary cochain `(x ∪ y)()`:
`TateCohomology.δ (shiftDownShortComplex_shortExact C) 0` sends the `tateH0Class` of the
`G`-invariant element `tateNegOneCupCochain A B C φ 0 x y (fun _ => 1)` to the
`Ĥ¹(shiftDown C)` class produced by `tateCup_explicit_p0_base_q1` on the shifted
data `(shiftDown A, B, shiftDown C, shiftDownPairingLeft A B C φ)`, evaluated on
the negative-seam pullback invariant `⟨negSeamPullback …, …⟩` (the same
representative produced by `tateδ_shiftDown_tateNegOneClass`) and the second-slot
cocycle class `tateCocycleClass B 1 y hy`.

This is the genuine snake/cup compatibility relating the group-cohomology
connecting map on the `C`-invariant cochain `(x∪y)()` to the `shiftDown C`-valued
`cupCochain` cocycle of the `negSeamPullback` representative.  Stated here so the
final assembly `cup-13-4-2-3` can consume it; the cochain-level computation is
deferred to `cup-13-4-2-2-1`.  No added hypotheses. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = -1 branch, q = 1 target seam
theorem tateδ_shiftDown_tateH0Class_cup (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (hv : tateNegOneCupCochain A B C φ 0 x y (fun _ => 1) ∈ C.ρ.invariants) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) 0).hom
        (tateH0Class C ⟨tateNegOneCupCochain A B C φ 0 x y (fun _ => 1), hv⟩)
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) 0 ((1 : ℕ) : ℤ)).hom
          (tateH0Class (shiftDown A)
              ⟨negSeamPullback (shiftDownShortComplex_shortExact A)
                  ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩,
                negSeamPullback_mem_invariants (shiftDownShortComplex_shortExact A) _⟩
            ⊗ₜ[k] tateCocycleClass B 1 y hy) := by
  classical
  have : NeZero (0 + 1) := by rw [Nat.zero_add]; infer_instance
  have hS := shiftDownShortComplex_shortExact C
  -- The invariant `shiftDown A`-representative used by the shifted cup.
  set xinv : (shiftDown A).ρ.invariants :=
    ⟨negSeamPullback (shiftDownShortComplex_shortExact A)
        ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩,
      negSeamPullback_mem_invariants (shiftDownShortComplex_shortExact A) _⟩ with hxinv
  -- Cocycle-ness of the shifted `(0,1)` cup cochain (as in `tateCup_explicit_p0_base_q1`).
  have hx0 : (inhomogeneousCochains.d (shiftDown A) 0).hom
      (fun _ => (xinv : shiftDown A)) = 0 := by
    ext g
    simp [inhomogeneousCochains.d, xinv.2 (g 0),
      Pi.zero_apply (M := fun _ => shiftDown A)]
  have hcc : inhomogeneousCochains.d (shiftDown C) (0 + 1)
      (fun g => (shiftDownPairingLeft A B C φ).hom
        (cupCochain (shiftDown A) B 0 1 (fun _ => (xinv : shiftDown A)) y g)) = 0 :=
    d_cochain_comp_eq_zero (shiftDownPairingLeft A B C φ) _
      (cupCochain_cocycle (shiftDown A) B 0 1 (fun _ => (xinv : shiftDown A)) y hx0 hy)
  -- Snake-descent data and cochain-class equality (deferred crux).
  obtain ⟨u, xB, hxBc, hu, hxB, heq⟩ :=
    tateδ_shiftDown_tateH0Class_cup_snake A B C φ x hx y hy hv hcc
  -- Rewrite the target `Ĥ⁰(C)` class into the `π (cocyclesMk …)` form.
  have hconv : tateH0Class C ⟨tateNegOneCupCochain A B C φ 0 x y (fun _ => 1), hv⟩
      = (tateH0ToTateZero C).hom
          ((groupCohomology.π C 0).hom
            (groupCohomology.cocyclesMk
              ((groupCohomology.cochainsIso₀ C).inv.hom
                (tateNegOneCupCochain A B C φ 0 x y (fun _ => 1)))
              (d_cochainsIso₀_inv_invariant C
                ⟨tateNegOneCupCochain A B C φ 0 x y (fun _ => 1), hv⟩))) := by
    rw [tateH0Class,
      H0Iso_inv_eq_π C ⟨tateNegOneCupCochain A B C φ 0 x y (fun _ => 1), hv⟩]
  rw [hconv,
    show (TateCohomology.δ hS 0).hom
          ((tateH0ToTateZero C).hom
            ((groupCohomology.π C 0).hom
              (groupCohomology.cocyclesMk
                ((groupCohomology.cochainsIso₀ C).inv.hom
                  (tateNegOneCupCochain A B C φ 0 x y (fun _ => 1)))
                (d_cochainsIso₀_inv_invariant C
                  ⟨tateNegOneCupCochain A B C φ 0 x y (fun _ => 1), hv⟩))))
        = tateCocycleClass (shiftDown C) (0 + 1) xB hxBc
      from tateδ_tateH0Class hS _ _ u hu xB hxB hxBc,
    heq,
    tateCup_explicit_p0_base_q1 (shiftDown A) B (shiftDown C)
      (shiftDownPairingLeft A B C φ) xinv y hy]
  rfl

/-- **A-slot `delta_left` reduction of `tateCup (-1, 1)` to `(0, 1)` on `shiftDown A`**
(deliverable of `cup-13-4-2-1`; feeds the main-equality assembly of
`tateCup_explicit_pNegOne_q1`, blueprint `cup:tate-explicit`, Prop. 2.14, `p = -1`,
`q = 1` boundary).

For `A B C : Rep k G` (finite `G`), a pairing `φ : A ⊗ B ⟶ C`, a norm-kernel
element `x` (`hx : N_G [x] = 0`, so `x̄ ∈ Ĥ⁻¹(A)` via `tateNegOneClass`), and a
`1`-cocycle `y ∈ Z¹(G, B)` (`hy`, so `ȳ ∈ Ĥ¹(B)` via `tateCocycleClass`), the
source-side cup
`(tateCup A B C φ (-1) 1).hom (tateNegOneClass A x hx ⊗ₜ tateCocycleClass B 1 y hy)`,
transported by the target-slot dimension-shift isomorphism
`TateCohomology.δ (shiftDownShortComplex_shortExact C) (-1 + 1)` (an iso since `Ind_G C` is
Tate-acyclic, `isZero_tateCohomology_ind_full C`, followed by the trivial
degree-`eqToIso`), equals the `(0, 1)` cup on the `shiftDown A` term,
`(tateCup (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ) (-1 + 1) 1).hom`
applied to `tateH0Class (shiftDown A) ⟨negSeamPullback …⟩ ⊗ₜ tateCocycleClass B 1 y hy`.

This is the single first-slot dimension-shift step: instantiate the packaged
`delta_left` corollary `tateCup_negOne_of_acyclic_middle` at
`SA = shiftDownShortComplex A`, `SC = shiftDownShortComplex C`, middle pairing
`indPairingLeft A B C φ`, sub-pairing `shiftDownPairingLeft A B C φ`, quotient
pairing `φ` (`SA.X₃ = A`, `SC.X₃ = C`), ladder squares `shiftDown_ladder_left_f`
/ `shiftDown_ladder_left_g`, then track `x` at the element level with
`tateδ_shiftDown_tateNegOneClass` (`cup-13-4-1`).  No new `sorry`; axiom-clean
modulo upstream `cup-12-2`/`cup-12-3`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left);
-- cup:tate-explicit (Prop. 2.14, p = -1, q = 1)
theorem tateCup_shiftDown_delta_left_negOne_one (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) (-1 + 1)).hom
        ((tateCup A B C φ (-1) (1 : ℤ)).hom
          (tateNegOneClass A x hx ⊗ₜ[k] tateCocycleClass B 1 y hy))
      = (tateCup (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
            (-1 + 1) (1 : ℤ)).hom
          (tateH0Class (shiftDown A)
              ⟨negSeamPullback (shiftDownShortComplex_shortExact A)
                  ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩,
                negSeamPullback_mem_invariants (shiftDownShortComplex_shortExact A) _⟩
            ⊗ₜ[k] tateCocycleClass B 1 y hy) := by
  -- Packaged `delta_left` corollary at `p = -1`, `q = 1` for the shiftDown SESs.
  have hcor := tateCup_negOne_of_acyclic_middle
    (shiftDownShortComplex_shortExact A) (shiftDownShortComplex_shortExact C)
    (fun n => isZero_tateCohomology_ind_full C n) B
    (indPairingLeft A B C φ) (shiftDownPairingLeft A B C φ) φ
    (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.tensorHom_id] using
      (shiftDown_ladder_left_f A B C φ).symm)
    (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.tensorHom_id] using
      shiftDown_ladder_left_g A B C φ) 1
  -- Move the target-slot dimension-shift iso to the left of the source cup.
  rw [Iso.eq_comp_inv] at hcor
  -- Evaluate the morphism identity on the pure class `x̄ ⊗ ȳ`; collapse the
  -- bundled iso back to the plain `TateCohomology.δ` (the degree `eqToHom` is on equal
  -- types, hence `𝟙`), and track `x` via `cup-13-4-1`.
  have happ := congr($(hcor).hom
    (tateNegOneClass A x hx ⊗ₜ[k] tateCocycleClass B 1 y hy))
  simp only [ModuleCat.comp_apply, Iso.trans_hom, tateδIsoOfAcyclicMiddle,
    asIso_hom, eqToIso.hom, eqToHom_refl, ModuleCat.id_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at happ
  rw [tateδ_shiftDown_tateNegOneClass] at happ
  exact happ

/-- **A-slot `delta_left` reduction of `tateCup (-2, 1)` to `(-1, 1)` on `shiftDown A`**
(deliverable of `cup-13-5-2-2`; the one-degree-lower companion of
`tateCup_shiftDown_delta_left_negOne_one`, blueprint `cup:tate-explicit`,
Prop. 2.14, boundary `p = -2`, `q = 1`).

For `A B C : Rep k G` (finite `G`, `DecidableEq G`), a pairing `φ : A ⊗ B ⟶ C`, a
complete-resolution `2`-cocycle `x` (`hx : IsCompleteResolutionCocycle A 1 x`,
so `x̄ ∈ Ĥ⁻²(A)` via `tateNegClass`), and a `1`-cocycle `y ∈ Z¹(G, B)` (`hy`),
the source-side cup `(tateCup A B C φ (-2) 1)` on
`tateNegClass A 1 x hx ⊗ₜ tateCocycleClass B 1 y hy`, transported by the
target-slot dimension-shift map `TateCohomology.δ (shiftDownShortComplex_shortExact C) (-2 + 1)`,
equals the `(-2 + 1, 1)` cup on the `shiftDown A` term applied to the
negative-seam pullback representative `tateNegOneClass (shiftDown A) r hr`
(with `r`, `hr` the norm-kernel representative and membership from
`tateδ_shiftDown_tateNegClass_boundary`, `cup-13-5-2-1`).

Since the source degree is `-2` (not `-1`), the first slot lands in the `ker N_G`
model `tateNegOneClass` (degree `-1`), not `tateH0Class`; this is why the
lemma is a distinct companion of `tateCup_shiftDown_delta_left_negOne_one`.

Proof: the raw `delta_left` identity `tateCup_shiftDown_delta_left A B C φ (-2) 1`
(no acyclicity needed) evaluated on the pure class `x̄ ⊗ ȳ`, then track the first
slot with `tateδ_shiftDown_tateNegClass_boundary` (`cup-13-5-2-1`); the degree
`eqToHom` collapses since `((-2 + 1) + 1) = ((-2 + 1) + 1)`.  No new `sorry`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left);
-- cup:tate-explicit (Prop. 2.14, boundary p = -2, q = 1)
theorem tateCup_shiftDown_delta_left_negTwo_one (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) (-2 + 1)).hom
        ((tateCup A B C φ (-2) (1 : ℤ)).hom
          (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B 1 y hy))
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (-2 + 1) (1 : ℤ)).hom
          (tateNegOneClass (shiftDown A)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
                (shiftDownShortComplex_shortExact A) x hx)
            ⊗ₜ[k] tateCocycleClass B 1 y hy) := by
  -- Raw `delta_left` identity at `p = -2`, `q = 1` for the shiftDown SESs
  -- (no acyclicity needed: the identity holds unconditionally).
  have hd := tateCup_shiftDown_delta_left A B C φ (-2) (1 : ℤ)
  -- Evaluate on the pure class `x̄ ⊗ ȳ`; the degree `eqToHom` collapses to `𝟙`
  -- since `((-2 + 1) + 1) = ((-2 + 1) + 1)`.
  have happ := congr($(hd).hom
    (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B 1 y hy))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at happ
  -- Track the first slot via the degree-(-2) seam identity (`cup-13-5-2-1`).
  rw [tateδ_shiftDown_tateNegClass_boundary] at happ
  exact happ.symm

/-- **A-slot `delta_left` reduction of `tateCup (-1, m+2)` to `(0, m+2)` on
`shiftDown A`** (generic-degree companion of `tateCup_shiftDown_delta_left_negOne_one`;
feeds the transport helper `tateCup_negOne_transport`, blueprint `cup:tate-explicit`,
Prop. 2.14, `p = -1`, `q = m + 2 ≥ 2`).

Same single first-slot dimension-shift step as the `q = 1` lemma, but at generic
degree `q = m + 2`: instantiate the packaged `delta_left` corollary
`tateCup_negOne_of_acyclic_middle` at `SA = shiftDownShortComplex A`,
`SC = shiftDownShortComplex C`, then track `x` with `tateδ_shiftDown_tateNegOneClass`
(`cup-13-4-1`).  The nontrivial degree bridge `((-1 + (m+2)) + 1) = ((-1 + 1) + (m+2))`
is carried on the left as the `eqToHom` produced by the corollary's `eqToIso` (unlike
the `q = 1` case where it collapses to `𝟙`).  No new `sorry`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left);
-- cup:tate-explicit (Prop. 2.14, p = -1, q = m + 2)
theorem tateCup_shiftDown_delta_left_negOne (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B) (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
        (show ((-1 + ((m + 2 : ℕ) : ℤ)) + 1) = ((0 : ℤ) + ((m + 2 : ℕ) : ℤ)) by
          ring))).hom
        ((TateCohomology.δ (shiftDownShortComplex_shortExact C) (-1 + ((m + 2 : ℕ) : ℤ))).hom
          ((tateCup A B C φ (-1) ((m + 2 : ℕ) : ℤ)).hom
            (tateNegOneClass A x hx ⊗ₜ[k] tateCocycleClass B (m + 2) y hy)))
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (0 : ℤ) ((m + 2 : ℕ) : ℤ)).hom
          (tateH0Class (shiftDown A)
              ⟨negSeamPullback (shiftDownShortComplex_shortExact A)
                  ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩,
                negSeamPullback_mem_invariants (shiftDownShortComplex_shortExact A) _⟩
            ⊗ₜ[k] tateCocycleClass B (m + 2) y hy) := by
  -- Packaged `delta_left` corollary at `p = -1`, `q = m + 2` for the shiftDown SESs.
  have hcor := tateCup_negOne_of_acyclic_middle
    (shiftDownShortComplex_shortExact A) (shiftDownShortComplex_shortExact C)
    (fun n => isZero_tateCohomology_ind_full C n) B
    (indPairingLeft A B C φ) (shiftDownPairingLeft A B C φ) φ
    (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.tensorHom_id] using
      (shiftDown_ladder_left_f A B C φ).symm)
    (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.tensorHom_id] using
      shiftDown_ladder_left_g A B C φ) ((m + 2 : ℕ) : ℤ)
  -- Move the target-slot dimension-shift iso to the left of the source cup.
  rw [Iso.eq_comp_inv] at hcor
  -- Evaluate on the pure class `x̄ ⊗ ȳ`; keep the (nontrivial) degree `eqToHom`
  -- and track `x` through the first slot via `cup-13-4-1`.
  have happ := congr($(hcor).hom
    (tateNegOneClass A x hx ⊗ₜ[k] tateCocycleClass B (m + 2) y hy))
  simp only [ModuleCat.comp_apply, Iso.trans_hom, tateδIsoOfAcyclicMiddle,
    asIso_hom, eqToIso.hom, ModuleCat.id_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at happ
  rw [tateδ_shiftDown_tateNegOneClass] at happ
  -- `happ` carries the corollary's degrees `-1 + 1`; the statement is phrased with the
  -- definitionally-equal `0`, closed here by `exact` up to `ℤ` reduction.
  exact happ

/-- **General-degree first-slot `shiftDown` reduction of the Tate cup on
`shiftDown A`** (`p ≤ -2` companion of `tateCup_shiftDown_delta_left_negOne`;
feeds the `p ≤ -2` explicit transport, blueprint `cup:tate-explicit`, Prop. 2.14,
case `p ≤ -2`; blueprint `foundations:dim-shift`).

Same single first-slot dimension-shift step as the `p = -1` lemma, but at generic
source degree `p = Int.negSucc (n+1) = -(n+2)`: instantiate the raw reusable
`delta_left` identity `tateCup_shiftDown_delta_left` at `p = Int.negSucc (n+1)`,
`q = N`, then track the first slot from `tateNegClass A (n+1)` to
`tateNegClass (shiftDown A) n` via the general seam identity
`tateδ_shiftDown_tateNegClass` (`profinite-cup-1-1-1-1-3-2-2`).  The source degree
`Int.negSucc (n+1) + 1 = Int.negSucc n` is definitional; the degree bridge
`((Int.negSucc (n+1) + N) + 1) = (Int.negSucc (n+1) + 1) + N` is the `eqToHom`
already present in `delta_left`.  No new `sorry`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left);
-- cup:tate-explicit (Prop. 2.14, p = Int.negSucc (n+1) ≤ -2, q = N)
theorem tateCup_shiftDown_delta_left_negSucc (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (n + 1) x)
    (N : ℕ) [NeZero N] (y : (Fin N → G) → B)
    (hy : inhomogeneousCochains.d B N y = 0) :
    (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
        (show ((Int.negSucc (n + 1) + (N : ℤ)) + 1)
            = ((Int.negSucc (n + 1) + 1) + (N : ℤ)) by ring))).hom
        ((TateCohomology.δ (shiftDownShortComplex_shortExact C)
            (Int.negSucc (n + 1) + (N : ℤ))).hom
          ((tateCup A B C φ (Int.negSucc (n + 1)) (N : ℤ)).hom
            (tateNegClass A (n + 1) x hx ⊗ₜ[k] tateCocycleClass B N y hy)))
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (Int.negSucc (n + 1) + 1) (N : ℤ)).hom
          (tateNegClass (shiftDown A) n
              (CFT.Foundations.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) n x hx)
              (CFT.Foundations.negDegSeamPullback_isCocycle
                (shiftDownShortComplex_shortExact A) n x hx)
            ⊗ₜ[k] tateCocycleClass B N y hy) := by
  -- Raw `delta_left` identity at `p = Int.negSucc (n+1)`, `q = N` for the
  -- shiftDown SESs (no acyclicity needed: the identity holds unconditionally).
  have hd := tateCup_shiftDown_delta_left A B C φ (Int.negSucc (n + 1)) (N : ℤ)
  -- Evaluate on the pure class `x̄ ⊗ ȳ`; track the first slot via the general seam
  -- identity, and read off the equation in the required orientation.
  have happ := congr($(hd).hom
    (tateNegClass A (n + 1) x hx ⊗ₜ[k] tateCocycleClass B N y hy))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at happ
  rw [tateδ_shiftDown_tateNegClass] at happ
  exact happ.symm

/-! ## The `p = -1` shiftDown transport helper (`cup-13-3-2-2-2-2`)

Final assembly of deliverable (b) of `cup-13-3-2-2-2` (blueprint
`cup:tate-explicit`, Prop. 2.14, `p = -1` branch, `q = m + 2`).  Glues the
first-slot dimension-shift corollary `tateCup_negOne_of_acyclic_middle`
(cup-13-3-1), the first-slot seam identity `tateδ_shiftDown_tateNegOneClass`
(cup-13-4-1 / cup-13-3-2-1), the `p = 0` explicit representative
`tateCup_explicit_p0` (cup-13-2, *statement*), and the target-seam connecting-map
identity `tateNegOneCupCochain_tateδ_target` (cup-13-3-2-2-2-1) into a single
reusable transport identity directly consumed by cup-13-3-3. -/

/-- **`p = -1` shiftDown transport helper** (deliverable (b) of `cup-13-3-2-2-2`;
blueprint `cup:tate-explicit`, Prop. 2.14, `p = -1` branch, generic subcase
`q = m + 2 ≥ 2`).  For `x ∈ ₙA = ker N_G` (`hx`) and an inhomogeneous
`(m+2)`-cocycle `y ∈ Z^{m+2}(G, B)` (`hy`), the source Tate cup
`tateCup A B C φ (-1) (m+2)` on `tateNegOneClass A x hx ⊗ tateCocycleClass B (m+2) y hy`
equals the Tate class (in degree `m+1`, via `tateCocycleClass`) of the explicit
`(m+1)`-cochain `tateNegOneCupCochain A B C φ (m+1) x y`, up to the degree bridge
`((m+1 : ℕ) : ℤ) = (-1) + ((m+2 : ℕ) : ℤ)`.

Proof route (the intended thin glue over the landed pieces): the first-slot
dimension-shift corollary `tateCup_negOne_of_acyclic_middle` at
`SA = shiftDownShortComplex A`, `SC = shiftDownShortComplex C` (middle
Ind-acyclicity `isZero_tateCohomology_ind_full C`) rewrites the source cup, via
`Iso.eq_comp_inv`, as the target-slot `TateCohomology.δ` of the `p = 0` cup on the
`shiftDown A` term; `tateδ_shiftDown_tateNegOneClass` tracks the first slot to
`tateH0Class (shiftDown A) ⟨negSeamPullback …⟩`; `tateCup_explicit_p0` computes the
`p = 0` cup as the `shiftDownPairingLeft`-pushed explicit cupCochain class; and the
target-seam identity `tateNegOneCupCochain_tateδ_target` identifies that pushed
class with the target `TateCohomology.δ` of the `tateNegOneCupCochain` class.  Cancelling the
target-slot connecting map (an isomorphism since `Ind_G C` is Tate-acyclic) lands
the `tateNegOneCupCochain` class. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch, q ≥ 2)
theorem tateCup_negOne_transport (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A) (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
        (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (tateCup (k := k) (G := G) A B C φ (-1) ((m + 2 : ℕ) : ℤ)).hom
        (tateNegOneClass A x hx ⊗ₜ[k] tateCocycleClass B (m + 2) y hy)
      = (eqToHom (congrArg (tateCohomology C)
          (by push_cast; ring : ((m + 1 : ℕ) : ℤ) = (-1) + ((m + 2 : ℕ) : ℤ)))).hom
          (tateCocycleClass C (m + 1) (tateNegOneCupCochain A B C φ (m + 1) x y)
            (tateNegOneCupCochain_isCocycle A B C φ x hx m y hy)) := by
  -- Naturality of `TateCohomology.δ` under the degree-`eqToHom`: it slides past the
  -- source degree `eqToHom` producing the target degree `eqToHom`.
  have tδeq : ∀ (p1 p2 : ℤ) (h : p1 = p2) (t : tateCohomology C p1),
      (TateCohomology.δ (shiftDownShortComplex_shortExact C) p2).hom
          ((eqToHom (congrArg (tateCohomology C) h)).hom t)
        = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
            (by rw [h] : p1 + 1 = p2 + 1))).hom
            ((TateCohomology.δ (shiftDownShortComplex_shortExact C) p1).hom t) := by
    intro p1 p2 h t; subst h; simp only [eqToHom_refl, ModuleCat.id_apply]
  -- First-slot dimension-shift reduction (`tateCup_shiftDown_delta_left_negOne`), then
  -- the `p = 0` explicit representative on the shiftDown terms (`tateCup_explicit_p0`).
  have hd := tateCup_shiftDown_delta_left_negOne A B C φ x hx m y hy
  rw [tateCup_explicit_p0 (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
        ⟨negSeamPullback (shiftDownShortComplex_shortExact A)
            ⟨((Rep.coinvariantsMk k G).app A).hom x, LinearMap.mem_ker.2 hx⟩,
          negSeamPullback_mem_invariants (shiftDownShortComplex_shortExact A) _⟩
        (m + 2) y hy] at hd
  -- Target-seam connecting-map identity (`tateNegOneCupCochain_tateδ_target`).
  have hseam := tateNegOneCupCochain_tateδ_target A B C φ x hx m y hy
  -- The target connecting map at `-1 + (m+2)` is an isomorphism (Ind-acyclic middle),
  -- hence injective; likewise the degree `eqToHom`.  Cancel both.
  have := isIso_tateδ_of_acyclic_middle (shiftDownShortComplex_shortExact C)
    (fun n => isZero_tateCohomology_ind_full C n) (-1 + ((m + 2 : ℕ) : ℤ))
  apply (ModuleCat.mono_iff_injective
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) (-1 + ((m + 2 : ℕ) : ℤ)))).1
    inferInstance
  apply (ModuleCat.mono_iff_injective
    (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
      (show ((-1 + ((m + 2 : ℕ) : ℤ)) + 1) = ((0 : ℤ) + ((m + 2 : ℕ) : ℤ)) by ring)))).1
    inferInstance
  -- LHS: rewrite by the delta+p0 reduction.  RHS: slide the degree `eqToHom` past
  -- `TateCohomology.δ` (`tδeq`) and apply the seam identity; both sides collapse to the same
  -- `eqToHom`-transport of the pushed cupCochain class.
  rw [hd, tδeq ((m + 1 : ℕ) : ℤ) (-1 + ((m + 2 : ℕ) : ℤ)) (by push_cast; ring), hseam]
  simp only [tateCocycleClass, ← ModuleCat.comp_apply, Category.assoc, eqToHom_trans]

/-- **Explicit Tate cup formula, `p = -1` branch, generic subcase `q ≥ 2`**
(blueprint `cup:tate-explicit`).

Writing `q = m + 2` (so `q - 1 = m + 1 ≥ 1`), for a pairing `φ : A ⊗ B ⟶ C`, a
norm-kernel element `x ∈ ₙA = ker N_G` representing `x̄ ∈ Ĥ⁻¹(G, A)` (via
`tateNegOneClass`, blueprint `foundations:tate-def`), and an inhomogeneous
`q`-cocycle `y ∈ Zᵍ(G, B)` representing `ȳ ∈ Ĥᵍ(G, B)` (via
`tateCocycleClass`), the Tate cup `tateCup A B C φ (-1) q` applied to `x̄ ⊗ ȳ`
equals the Tate class in `Ĥ^{q-1}(G, C)` (degree `q - 1 = m + 1 ≥ 1`, via
`tateCohomologyIsoGroupCohomology`) of the explicit inhomogeneous
`(q-1)`-cochain `tateNegOneCupCochain A B C φ (q-1) x y`,
`σ ↦ Σ_{τ∈G} φ.hom (A.ρ τ x ⊗ₜ B.ρ τ (y (Fin.cons τ⁻¹ σ)))`.

As in the `p = 0` branch the cocycle-ness of the explicit cochain is *part of the
assertion* (`hcocycle`) rather than an added premise. The degree bridge
`((m+1 : ℕ) : ℤ) = (-1) + ((m+2 : ℕ) : ℤ)` is absorbed by `eqToHom`.

Proof: both the inner `hcocycle` and the main equality reduce to the single
dimension-shift transport identity `tateCup_negOne_transport` (cup-13-3-2), whose
right-hand side is definitionally the `tateCocycleClass` of the explicit cochain;
the `hcocycle` witness is shared (`tateNegOneCupCochain_isCocycle`).

The `q = 1` boundary (target `Ĥ⁰`, empty tuple) is the separate subcase
`cup-11-2-3-2`; do **not** weaken `q ≥ 2` here. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = -1 branch, q ≥ 2
theorem tateCup_explicit_pNegOne_q_ge_two (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A) (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
        (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (m : ℕ) (y : (Fin (m + 2) → G) → B)
    (hy : inhomogeneousCochains.d B (m + 2) y = 0) :
    (tateCup (k := k) (G := G) A B C φ (-1) ((m + 2 : ℕ) : ℤ)).hom
        (tateNegOneClass A x hx ⊗ₜ[k] tateCocycleClass B (m + 2) y hy) =
      have hcocycle : inhomogeneousCochains.d C (m + 1)
          (tateNegOneCupCochain A B C φ (m + 1) x y) = 0 :=
        tateNegOneCupCochain_isCocycle A B C φ x hx m y hy
      (eqToHom (congrArg (tateCohomology C)
          (by push_cast; ring : ((m + 1 : ℕ) : ℤ) = (-1) + ((m + 2 : ℕ) : ℤ)))).hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology C (m + 1)).inv.hom
          ((groupCohomology.π C (m + 1)).hom
            (groupCohomology.cocyclesMk
              (tateNegOneCupCochain A B C φ (m + 1) x y) hcocycle))) := by
  exact tateCup_negOne_transport A B C φ x hx m y hy

-- Long proof (114 lines), the three questions: (1) necessary? Mostly: the `p = -1, q = 1` boundary
-- combines the `delta_left` reduction `tateCup_shiftDown_delta_left_negOne_one`, the seam identity
-- `tateδ_shiftDown_tateH0Class_cup` and injectivity of the target `TateCohomology.δ`; most of the
-- length is the degree-cast reconciliation of both sides (`tδeq`, `-1 + 1 ≡ 0`). (2) lemma to
-- extract? Attempted: `tδeq` is the generic `tateδ_hom_eqToHom` read on `C` instead of
-- `(shiftDownShortComplex C).X₃`, and `rw` cannot match the generic lemma without unfolding
-- `shiftDownShortComplex`, so it stays local (5 lines, also in `tateCup_explicit_pNegTwo_q1`). The
-- substantive inputs are already lemmas. Intrinsic length, justified here. (3) suboptimal or
-- circular? No.
/-- **Explicit Tate cup formula, `p = -1` branch, boundary subcase `q = 1`**
(blueprint `cup:tate-explicit`).

For a finite group `G`, a pairing `φ : A ⊗ B ⟶ C`, an element `x ∈ ₙA = ker N_G`
representing `x̄ ∈ Ĥ⁻¹(G, A)` (via `CFT.Foundations.tateCohomologyNegOneIso`,
packaged as `tateNegOneClass`), and an inhomogeneous `1`-cocycle `y ∈ Z¹(G, B)`
representing `ȳ ∈ Ĥ¹(G, B)`, the Tate cup `tateCup A B C φ (-1) 1` applied to
`x̄ ⊗ ȳ` equals the class in `Ĥ⁰(G, C)` of the explicit element
```
(x ∪ y)() = Σ_{τ ∈ G} φ.hom (τ·x ⊗ τ·y(τ⁻¹)) : C.
```

Since the source degree is `(-1) + 1 = 0`, the target lives in `Ĥ⁰(G, C)` (not in
`Ĥ^{q-1}` via `tateCohomologyIsoGroupCohomology`, which would need `NeZero`), and
the argument tuple `(σ₁,…,σ_{q-1})` is empty (`Fin 0 → G`).  The explicit cochain
therefore reduces to the single element
`tateNegOneCupCochain A B C φ 0 x y (fun _ => 1)`.  This element is
`G`-invariant; its invariance is *part of the assertion* (the `have hv`,
discharged in `cup-13`), and its `Cᴳ`-class is mapped into `Ĥ⁰(G, C)` through the
norm-quotient identification (`tateH0ToTateZero`, `tateH0Class`).  The degree
bridge `(0 : ℤ) = (-1) + 1` is absorbed by `eqToHom`.

Do **not** drop or weaken this `q = 1` subcase. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = -1 branch, q = 1 boundary
theorem tateCup_explicit_pNegOne_q1 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : A)
    (hx : (CFT.Foundations.normCoinvariantsToInvariants A).hom
        (((Rep.coinvariantsMk k G).app A).hom x) = 0)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (tateCup (k := k) (G := G) A B C φ (-1) (1 : ℤ)).hom
        (tateNegOneClass A x hx ⊗ₜ[k] tateCocycleClass B 1 y hy) =
      (eqToHom (congrArg (tateCohomology C)
          (by ring : (0 : ℤ) = (-1 : ℤ) + (1 : ℤ)))).hom
        (have hv : tateNegOneCupCochain A B C φ 0 x y (fun _ => 1) ∈ C.ρ.invariants := by
          rw [Representation.mem_invariants]
          intro g
          have hcons : ∀ τ : G,
              (Fin.cons τ⁻¹ (fun _ : Fin 0 => (1 : G)) : Fin 1 → G) = fun _ => τ⁻¹ := by
            intro τ; funext i; fin_cases i; rfl
          rw [tateNegOneCupCochain_apply]
          simp only [hcons]
          rw [map_sum]
          -- (1) `φ` is `G`-equivariant, so `C.ρ g` combines the two diagonal actions.
          have step : ∀ τ : G,
              C.ρ g (φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹)))
                = φ.hom (A.ρ (g * τ) x ⊗ₜ[k] B.ρ (g * τ) (y fun _ => τ⁻¹)) := by
            intro τ
            rw [← Rep.hom_comm_apply]
            congr 1
            rw [Rep.tensor_ρ, Representation.tprod_apply]
            simp [TensorProduct.map_tmul, map_mul]
          simp only [step]
          -- (2) Cancellation `B.ρ τ (B.ρ τ⁻¹ v) = v`.
          have hBcancel : ∀ τ : G, B.ρ τ (B.ρ τ⁻¹ (y fun _ => g)) = (y fun _ => g) := by
            intro τ
            rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
          -- (3) Cocycle relation applied to the reindexed argument.
          have htarget : ∀ τ : G,
              φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹ * g))
                = φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹))
                    + φ.hom (A.ρ τ x ⊗ₜ[k] (y fun _ => g)) := by
            intro τ
            have hcoc := cocycle_one_relation B y hy τ⁻¹ g
            rw [← hcoc, map_add, TensorProduct.tmul_add, map_add, hBcancel τ]
            abel
          -- (4) `∑ σ·x = 0` (norm-kernel), killing the extra term.
          have hzero : (∑ τ : G, φ.hom (A.ρ τ x ⊗ₜ[k] (y fun _ => g))) = 0 := by
            rw [← map_sum, ← TensorProduct.sum_tmul,
              sum_rho_eq_zero_of_normCoinvariants_eq_zero A x hx,
              TensorProduct.zero_tmul, map_zero]
          -- Reindex `τ ↦ g * τ`, apply the cocycle relation, and cancel.
          rw [Fintype.sum_equiv (Equiv.mulLeft g)
              (fun τ => φ.hom (A.ρ (g * τ) x ⊗ₜ[k] B.ρ (g * τ) (y fun _ => τ⁻¹)))
              (fun τ => φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹ * g)))
              (by intro τ; simp only [Equiv.coe_mulLeft]
                  rw [show (g * τ)⁻¹ * g = τ⁻¹ by group])]
          simp only [htarget]
          rw [Finset.sum_add_distrib, hzero, add_zero]
        tateH0Class C ⟨tateNegOneCupCochain A B C φ 0 x y (fun _ => 1), hv⟩) := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  have hac : ∀ n, CategoryTheory.Limits.IsZero
      (tateCohomology (shiftDownShortComplex C).X₂ n) :=
    fun n => isZero_tateCohomology_ind_full C n
  have : IsIso (TateCohomology.δ hS ((-1 : ℤ) + 1)) := isIso_tateδ_of_acyclic_middle hS hac (-1 + 1)
  -- Naturality of `TateCohomology.δ` under the degree-`eqToHom` (verbatim as in
  -- `tateCup_negOne_transport`): it slides past the source degree `eqToHom`,
  -- producing the target degree `eqToHom`.
  have tδeq : ∀ (p1 p2 : ℤ) (h : p1 = p2) (t : tateCohomology C p1),
      (TateCohomology.δ hS p2).hom ((eqToHom (congrArg (tateCohomology C) h)).hom t)
        = (eqToHom (congrArg (tateCohomology (shiftDown C))
            (by rw [h] : p1 + 1 = p2 + 1))).hom ((TateCohomology.δ hS p1).hom t) := by
    intro p1 p2 h t; subst h; simp only [eqToHom_refl, ModuleCat.id_apply]
  -- Reprove the invariance witness (proof-irrelevant with the inline `hv` above).
  have hv : tateNegOneCupCochain A B C φ 0 x y (fun _ => 1) ∈ C.ρ.invariants := by
    rw [Representation.mem_invariants]
    intro g
    have hcons : ∀ τ : G,
        (Fin.cons τ⁻¹ (fun _ : Fin 0 => (1 : G)) : Fin 1 → G) = fun _ => τ⁻¹ := by
      intro τ; funext i; fin_cases i; rfl
    rw [tateNegOneCupCochain_apply]
    simp only [hcons]
    rw [map_sum]
    have step : ∀ τ : G,
        C.ρ g (φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹)))
          = φ.hom (A.ρ (g * τ) x ⊗ₜ[k] B.ρ (g * τ) (y fun _ => τ⁻¹)) := by
      intro τ
      rw [← Rep.hom_comm_apply]
      congr 1
      rw [Rep.tensor_ρ, Representation.tprod_apply]
      simp [TensorProduct.map_tmul, map_mul]
    simp only [step]
    have hBcancel : ∀ τ : G, B.ρ τ (B.ρ τ⁻¹ (y fun _ => g)) = (y fun _ => g) := by
      intro τ
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have htarget : ∀ τ : G,
        φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹ * g))
          = φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹))
              + φ.hom (A.ρ τ x ⊗ₜ[k] (y fun _ => g)) := by
      intro τ
      have hcoc := cocycle_one_relation B y hy τ⁻¹ g
      rw [← hcoc, map_add, TensorProduct.tmul_add, map_add, hBcancel τ]
      abel
    have hzero : (∑ τ : G, φ.hom (A.ρ τ x ⊗ₜ[k] (y fun _ => g))) = 0 := by
      rw [← map_sum, ← TensorProduct.sum_tmul,
        sum_rho_eq_zero_of_normCoinvariants_eq_zero A x hx,
        TensorProduct.zero_tmul, map_zero]
    rw [Fintype.sum_equiv (Equiv.mulLeft g)
        (fun τ => φ.hom (A.ρ (g * τ) x ⊗ₜ[k] B.ρ (g * τ) (y fun _ => τ⁻¹)))
        (fun τ => φ.hom (A.ρ τ x ⊗ₜ[k] B.ρ τ (y fun _ => τ⁻¹ * g)))
        (by intro τ; simp only [Equiv.coe_mulLeft]
            rw [show (g * τ)⁻¹ * g = τ⁻¹ by group])]
    simp only [htarget]
    rw [Finset.sum_add_distrib, hzero, add_zero]
  -- A-slot `delta_left` reduction (`cup-13-4-2-1`) and target C-seam identity
  -- (`cup-13-4-2-2`).
  have hd := tateCup_shiftDown_delta_left_negOne_one A B C φ x hx y hy
  have hseam := tateδ_shiftDown_tateH0Class_cup A B C φ x hx y hy hv
  -- The target connecting map `TateCohomology.δ hS (-1 + 1)` is an isomorphism (Ind-acyclic
  -- middle), hence injective; prove the equality after applying it.
  apply (ModuleCat.mono_iff_injective (TateCohomology.δ hS ((-1 : ℤ) + 1))).1 inferInstance
  -- LHS: rewrite by the delta reduction.  RHS: slide the degree `eqToHom` past
  -- `TateCohomology.δ` (`tδeq`) and apply the seam identity.  Both sides then reduce to the
  -- same `(0, 1)` shifted cup (degrees `-1 + 1 ≡ 0`, `((1 : ℕ) : ℤ) ≡ 1`).
  rw [hd, tδeq 0 (-1 + 1) (by ring), hseam]
  -- Degrees `-1 + 1 ≡ 0` and `((1 : ℕ) : ℤ) ≡ 1` reduce; the degree `eqToHom`
  -- collapses to the identity.
  simp

/-- **Underlying-carrier identity for a degree `eqToHom` on `tateCohomology`.**
An `eqToHom` produced from a degree equality `h : (0 : ℤ) = p` acts as the
identity (up to `HEq`) on carriers.  The `HEq` phrasing keeps the statement
well-typed for a general degree `p`; it is the degree-`eqToHom` analogue of
`CFT.Foundations.hom_eqToHom_apply`, used to collapse the `0 = -1 + 1` degree
bridge produced by `tateCup_explicit_pNegOne_q1` without a heavy `whnf`. -/
theorem tateCohomology_eqToHom_hom_heq (C : Rep k G) (p : ℤ) (h : (0 : ℤ) = p)
    (z : tateCohomology C 0) :
    HEq ((eqToHom (congrArg (tateCohomology C) h)).hom z) z := by
  subst h; simp

/-- **(-2,1) cup corner: the comparison-bridge pullback of the cup homology class
is the explicit target class** (deliverable of
`cup-13-5-2-3-2-2-3-1-2-1-1-3-1-3`).  For *any* diagonal approximation `D`, the
`Ĥ⁻¹(G, C)` class obtained by pulling the degree-`(-1)` cup homology class of
`cyclesCup D φ (-2) 1 (za ⊗ zb)` (`za := tateNegTwoHomCycle A x hx`,
`zb := tateCocycleClassHomCochainCycle B y hy`) back through the comparison bridge
`tateCohomologyIsoLinearYonedaHomology C (-1)` is exactly the explicit target class
`tateNegOneClass C E hv` (`E := tateNegTwoQ1CupElement A B C φ x y`).

Proof (light glue, snake-free): rewrite the cup homology class to the target
cochain cycle class via `homologyπ_cyclesCup_negTwo_one_eq_tateNegOneHomCycle`
(child `-3-2`), then re-express that as the bridge image of `tateNegOneClass C E hv`
via `tateCohomologyIsoLinearYonedaHomology_tateNegOneClass` (child `-3-1`), and
cancel `bridge_C(-1).inv` against `bridge_C(-1).hom` with `ModuleCat.inv_hom_apply`.
`(-2)+1 = -1` definitionally in `ℤ`, so no degree `eqToHom` is needed on the cup
side.  Consumed by child `-4` (`tateNegOneClass_tateNegTwoQ1CupElement_eq`) through
`tateCup_homologyπ_tmul`. -/
-- blueprint.tex cup:tate (Prop. 2.13) general cup representative;
-- cup:tate-explicit (Prop. 2.14, corner (-2,1): comparison-bridge pullback)
theorem tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_cyclesCup_negTwo_one
    [DecidableEq G] (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y)) = 0)
    (D : DiagonalApprox k G) :
    (tateCohomologyIsoLinearYonedaHomology C (-1)).inv.hom
        (((homCochainComplex C).homologyπ (-1)).hom
          ((cyclesCup D φ (-2) 1).hom
            (tateNegTwoHomCycle A x hx
              ⊗ₜ[k] tateCocycleClassHomCochainCycle B y hy)))
      = tateNegOneClass C (tateNegTwoQ1CupElement A B C φ x y) hv := by
  rw [homologyπ_cyclesCup_negTwo_one_eq_tateNegOneHomCycle A B C φ x hx y hy hv D,
    ← tateCohomologyIsoLinearYonedaHomology_tateNegOneClass,
    ModuleCat.inv_hom_apply]

/-- **Snake-free chain-level identity: the explicit `(-2,1)` contraction class IS
the abstract `(-2,1)` Tate cup** (deliverable of
`cup-13-5-2-3-2-2-3-1-2-1-1-3-1`; blueprint `cup:tate` Prop. 2.13 general cup
representative + `cup:tate-explicit` Prop. 2.14, `p = -2`, `q = 1`).

The `Ĥ⁻¹(G, C)` class of the explicit degree-`(-2,1)` contraction element
`E := tateNegTwoQ1CupElement A B C φ x y` (read through the norm-kernel model via
`tateNegOneClass C E hv`) equals the abstract Tate cup
`tateCup A B C φ (-2) 1` of the source class `tateNegClass A 1 x hx ∈ Ĥ⁻²(G,A)`
with the cocycle class `tateCocycleClass B 1 y hy ∈ Ĥ¹(G,B)`, transported across
the degree bridge `(-1 : ℤ) = (-2) + 1` by `eqToHom`.

**Snake-free route (required).**  This is proved purely from the *definition* of
`tateCup` as the descent of the chain-level cochain cup, NOT via any
dimension-shift SES / snake computation (`tateδ_shiftDown_tateNegOneClass_cup*`,
`negSeam*`, `negDegSeamPullback` with the augmentation, or `tateδ_C(-1)`
injectivity against `tateCup_shiftDown_delta_left_negTwo_one`).  The route
unwinds the general cup representative `CFT.Cup.tateCup_homologyπ_tmul` at the
corner `(-2,1)` for the complete-resolution chain representatives of the two
factors and identifies the `cyclesCup`/`cochainCup_leibniz` value's `Ĥ⁻¹(C)`
class with the clean sum form of `E` (`tateNegTwoQ1CupElement_eq_sum`).

The proof is assembled from three strictly-smaller obligations along that route:
  * `-1`: a `homCochainComplex A` cycle at degree `-2` representing
    `tateNegClass A 1 x hx` under the comparison bridge
    `tateCohomologyIsoLinearYonedaHomology`;
  * `-2`: a `homCochainComplex B` cycle at degree `1` representing
    `tateCocycleClass B 1 y hy` under the same bridge;
  * `-3`: the corner `cyclesCup D φ (-2) 1` computation whose `Ĥ⁻¹(C)` class is
    `tateNegOneClass C E hv`;
and is discharged (via `tateCup_homologyπ_tmul` + `exists_diagonalApprox`) in
child `-4`.  No added hypotheses beyond the corner data and `hv`. -/
-- blueprint.tex cup:tate (Prop. 2.13) general cup representative;
-- cup:tate-explicit (Prop. 2.14): p = -2 branch, q = 1 (snake-free)
theorem tateNegOneClass_tateNegTwoQ1CupElement_eq (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y)) = 0) :
    tateNegOneClass C (tateNegTwoQ1CupElement A B C φ x y) hv
      = (eqToHom (congrArg (tateCohomology C)
          (by ring : (-1 : ℤ) = (-2 : ℤ) + (1 : ℤ)))).hom
        ((tateCup (k := k) (G := G) A B C φ (-2) (1 : ℤ)).hom
          (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B 1 y hy)) := by
  -- Pick any diagonal approximation for the general cup representative.
  obtain ⟨D⟩ := exists_diagonalApprox (k := k) (H := G)
  -- Rewrite the abstract cup on the RHS by its general chain representative
  -- (`tateCup_homologyπ_tmul`) at the corner `(-2, 1)`, feeding the two
  -- comparison-bridge factor identities from siblings `-1` and `-2`; then
  -- collapse the resulting bridge-inverse homology class to the explicit
  -- target class via sibling `-3`.  The degree bridge `(-2) + 1 ≡ -1` is
  -- definitional in `ℤ`, so the degree `eqToHom` on the RHS is an `eqToHom`
  -- between defeq-equal degrees; `simp`/`eqToHom` collapse it to the identity.
  rw [tateCup_homologyπ_tmul D φ (-2) 1 (tateNegTwoHomCycle A x hx)
      (tateCocycleClassHomCochainCycle B y hy) (tateNegClass A 1 x hx)
      (tateCocycleClass B 1 y hy)
      (tateCohomologyIsoLinearYonedaHomology_tateNegClass A x hx)
      (tateCohomologyIsoLinearYonedaHomology_hom_tateCocycleClass B y hy),
    ← tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_cyclesCup_negTwo_one
      A B C φ x hx y hy hv D]
  -- Both sides are now the same bridge-inverse homology class; the only residue
  -- is the degree `eqToHom` on the RHS between the defeq degrees `-1` and
  -- `-2 + 1`, which `simp` collapses to `LinearMap.id`; `rfl` closes it.
  simp

/-- **Snake/cochain-class residual for the `p = -2`, `q = 1` target seam**
(deliverable of `cup-13-5-2-3-2-2-3-1-2-1-1-1-2-3-1`; consumed by
`tateδ_shiftDown_tateNegOneClass_cup`).

This is the genuine `Ĥ⁰(shiftDown C)` cochain-class residual of the `(-2,1)` target
seam, one Tate degree below `tateδ_shiftDown_tateH0Class_cup_snake`.  It asserts
that the negative-seam pullback representative produced by
`tateδ_shiftDown_tateNegOneClass` on the `Ĥ⁻¹ = ₙC/I_G·C` corner element
`E := tateNegTwoQ1CupElement A B C φ x y` — namely
`tateH0Class (shiftDown C) ⟨negSeamPullback (SES C) ⟨[E], _⟩, _⟩` — coincides, as a
degree-`0` Tate class of `shiftDown C`, with the shifted `(-1,1)` cup on the
`shiftDown A` seam representative `tateNegOneClass (shiftDown A) r hr`
(`r = negDegSeamPullback (SES A) 0 x hx (fun _ => 1)`, the same representative
produced by `tateCup_shiftDown_delta_left_negTwo_one`).

This is the deep snake/cup-descent identity of the corner.  **Independent,
snake-free proof** (`cup-13-5-2-3-2-2-3-1-2-1-1-3`, replacing the former circular
route through `negSeam_tateH0Class_coboundary_witness` /
`negSeamSection_cancellation_m0_*` / `negSeam_pullback_diff_mem_norm_range`, which
consumed the downstream consumer `cup-13-5-2-3-2-2-3-1-2-1-1`): read the LHS class
as `tateδ_C(-1)(tateNegOneClass C E hv)` (F1 = `tateδ_shiftDown_tateNegOneClass`),
rewrite the corner class to the abstract `(-2,1)` Tate cup via the snake-free
chain-level identity `tateNegOneClass_tateNegTwoQ1CupElement_eq`
(`cup-13-5-2-3-2-2-3-1-2-1-1-3-1`), and close with the abstract first-slot
δ-Leibniz `tateCup_shiftDown_delta_left_negTwo_one` (DL).  The degree bridge
`(-1) = (-2) + 1` is definitional in `ℤ`, so the `eqToHom` collapses to `𝟙` and
`tateδ_C(-1) ≡ tateδ_C(-2+1)`; the goal is then definitionally DL.  No added
hypotheses. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = -2 branch, q = 1 target seam (cochain level)
theorem tateδ_shiftDown_tateNegOneClass_cup_snake (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y)) = 0) :
    tateH0Class (shiftDown C)
        ⟨CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
            ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
              LinearMap.mem_ker.2 hv⟩,
          CFT.Foundations.negSeamPullback_mem_invariants
            (shiftDownShortComplex_shortExact C) _⟩
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (-1) (1 : ℤ)).hom
          (tateNegOneClass (shiftDown A)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
                (shiftDownShortComplex_shortExact A) x hx)
            ⊗ₜ[k] tateCocycleClass B 1 y hy) := by
  classical
  -- **Independent (snake-free, non-circular) route** (`cup-13-5-2-3-2-2-3-1-2-1-1-3`).
  -- The former proof closed via `negSeam_tateH0Class_coboundary_witness`, which
  -- consumes the consumer task `cup-13-5-2-3-2-2-3-1-2-1-1` (a cycle).  Instead we
  -- assemble `[a] = [b]` from three landed, mutually-independent facts:
  --   F1 = `tateδ_shiftDown_tateNegOneClass C E hv` (target seam of the connecting
  --        map): `[a] = tateH0Class (shiftDown C) ⟨negSeamPullback … E, _⟩
  --                    = tateδ_C(-1)(tateNegOneClass C E hv)`;
  --   IDENT = `tateNegOneClass_tateNegTwoQ1CupElement_eq` (snake-free chain-level
  --        cup representative, `cup-13-5-2-3-2-2-3-1-2-1-1-3-1`):
  --        `tateNegOneClass C E hv = eqToHom (tateCup A B C φ (-2) 1 (x̄ ⊗ ȳ))`;
  --   DL = `tateCup_shiftDown_delta_left_negTwo_one` (abstract first-slot
  --        `IsTateCup.delta_left` at `(-2,1)`):
  --        `tateδ_C(-2+1)(tateCup A B C φ (-2) 1 (x̄ ⊗ ȳ)) = shifted (-1,1) cup(r ⊗ ȳ)`.
  -- The degree bridge `(-1) = (-2) + 1` is definitional in `ℤ`
  -- (`(-2) + 1 ≡ Int.negSucc 0 ≡ -1`), so the `eqToHom` from IDENT is defeq to
  -- `𝟙` and `tateδ_C(-1) ≡ tateδ_C(-2+1)`; hence after F1 and IDENT the goal is
  -- definitionally exactly DL.
  rw [← tateδ_shiftDown_tateNegOneClass C (tateNegTwoQ1CupElement A B C φ x y) hv,
      tateNegOneClass_tateNegTwoQ1CupElement_eq A B C φ x hx y hy hv]
  exact tateCup_shiftDown_delta_left_negTwo_one A B C φ x hx y hy

/-- **Target-side seam identification for the `p = -2`, `q = 1` cup**
(blueprint `cup:tate-explicit`, Prop. 2.14, `p = -2` branch, boundary subcase
`q = 1`, target degree `-1`; deliverable of `cup-13-5-2-3-2-2-3-1-2-1-1-1-2-3`).

The `(-2,1)` analogue of the proven `p = -1` seam identity
`tateδ_shiftDown_tateH0Class_cup`, one Tate degree lower.  Instead of an
(unsatisfiable) degree-`0` `G`-invariant lift of the corner element, it works with
the honest `Ĥ⁻¹(C) = ₙC/I_G·C` coinvariants class
`(tateCohomologyNegOneIsoKerNorm C).inv ⟨[E], _⟩`
(`E := tateNegTwoQ1CupElement A B C φ x y`), whose `ker N_G` membership is the
hypothesis `hv` (discharged upstream by `tateNegTwoQ1CupElement_mem_kerNorm`).

The Tate connecting map `TateCohomology.δ (shiftDownShortComplex_shortExact C) (-1)` sends
this `Ĥ⁻¹` class (target degree `-1`) to the shifted `(-1,1)` cup on `shiftDown A`
applied to the negative-seam pullback representative
`tateNegOneClass (shiftDown A) r hr` (with `r`, `hr` the norm-kernel representative
from `tateδ_shiftDown_tateNegOneClass` / `tateCup_shiftDown_delta_left_negTwo_one`)
and the second-slot cocycle class `tateCocycleClass B 1 y hy`.

Proof: rewrite the `Ĥ⁻¹` class to `tateNegOneClass C E hv`
(`tateCohomologyNegOneIsoKerNorm_inv_coinvariantsMk`), then evaluate `TateCohomology.δ (-1)` on
it via the first-slot seam `tateδ_shiftDown_tateNegOneClass` — this lands the
degree-`0` `Ĥ⁰(shiftDown C)` class of the negative-seam pullback of `E`.  The
remaining `Ĥ⁰(shiftDown C)` cochain-class equality with the shifted `(-1,1)` cup is
the deep residual, isolated in `tateδ_shiftDown_tateNegOneClass_cup_snake`.  This
lemma is consumed by the upstream assembly `cup-13-5-2` of
`tateCup_explicit_pNegTwo_q1`, mirroring `tateCup_explicit_pNegOne_q1`.  No added
hypotheses beyond the corner data and `hv`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = -2 branch, q = 1 target seam
theorem tateδ_shiftDown_tateNegOneClass_cup (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y)) = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) (-1)).hom
        ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm C).inv.hom
          ⟨((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y), LinearMap.mem_ker.2 hv⟩)
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (-1) (1 : ℤ)).hom
          (tateNegOneClass (shiftDown A)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
                (shiftDownShortComplex_shortExact A) x hx)
            ⊗ₜ[k] tateCocycleClass B 1 y hy) := by
  rw [tateCohomologyNegOneIsoKerNorm_inv_coinvariantsMk C
        (tateNegTwoQ1CupElement A B C φ x y) hv,
      tateδ_shiftDown_tateNegOneClass C (tateNegTwoQ1CupElement A B C φ x y) hv]
  exact tateδ_shiftDown_tateNegOneClass_cup_snake A B C φ x hx y hy hv

/-- **Degree-`(-2)` target seam lemma** (verbatim deliverable of `cup-13-5-2-3`,
assembled by `cup-13-5-2-3-3`).  The one-Tate-degree-lower companion of
`tateδ_shiftDown_tateH0Class_cup` (`cup-13-4-2-2`), stated with the source degree
written as `-2 + 1` (rather than the reduced `-1`) so it composes verbatim with
the source-slot reduction `tateCup_shiftDown_delta_left_negTwo_one`
(`cup-13-5-2-2`) to close the parent `cup-13-5-2` (`tateCup_explicit_pNegTwo_q1`).

The target connecting map `TateCohomology.δ (SES C) (-2 + 1)` sends the `Ĥ⁻¹(C)` corner class
`(tateCohomologyNegOneIsoKerNorm C).inv ⟨[E], _⟩`
(`E := tateNegTwoQ1CupElement A B C φ x y`, `ker N_G` membership `hv`) to the
shifted `(-2+1, 1)` cup on `shiftDown A` applied to the negative-seam pullback
representative `tateNegOneClass (shiftDown A) r hr`
(`r = negDegSeamPullback (SES A) 0 x hx (fun _ => 1)`, the representative fixed by
`tateδ_shiftDown_tateNegClass_boundary`, `cup-13-5-2-1`) cupped with
`tateCocycleClass B 1 y hy`.

Proof: the degree `-2 + 1` reduces definitionally to `-1`, so this is exactly the
landed `tateδ_shiftDown_tateNegOneClass_cup` (which itself glues the transport
helper `tateCohomologyNegOneIsoKerNorm_inv_coinvariantsMk` (`cup-13-5-2-3-1`), the
first-slot seam `tateδ_shiftDown_tateNegOneClass`, and the cochain seam-descent
crux `tateδ_shiftDown_tateNegOneClass_cup_snake` (`cup-13-5-2-3-2`)).  No new
`sorry`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = -2 branch, q = 1 target seam
theorem tateδ_shiftDown_tateNegTwoClass_cup (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
            (((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y)) = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) (-2 + 1)).hom
        ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm C).inv.hom
          ⟨((Rep.coinvariantsMk k G).app C).hom
              (tateNegTwoQ1CupElement A B C φ x y), LinearMap.mem_ker.2 hv⟩)
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (-2 + 1) (1 : ℤ)).hom
          (tateNegOneClass (shiftDown A)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
                (shiftDownShortComplex_shortExact A) x hx)
            ⊗ₜ[k] tateCocycleClass B 1 y hy) :=
  tateδ_shiftDown_tateNegOneClass_cup A B C φ x hx y hy hv

/-- **Target-seam `Ĥ⁰(shiftDown C)` class identity `[a] = [b]`**
(`cup-13-5-2-3-2-2-3-1-2-1-1`, abstract snake-free half).  This declaration is
also the verbatim deliverable of the cochain seam-descent crux `cup-13-5-2-3-2`:
the two `G`-invariant target-seam representatives have equal `Ĥ⁰(shiftDown C)`
class.  It is proved here via the decoupled snake route
(`tateδ_shiftDown_tateNegOneClass_cup_snake` + `tateCup_explicit_pNegOne_q1`),
not the coboundary-witness chase, avoiding the circular dependency flagged in the
`negSeam_tateH0Class_coboundary_witness` docstring.

The two `(-2,1)` target-seam representatives — `a := negSeamPullback (SES C) ⟨[E], _⟩`
(`E := tateNegTwoQ1CupElement A B C φ x y`) and the shifted `p = -1` cup `0`-cochain
`b := tateNegOneCupCochain (shiftDown A) B (shiftDown C) … 0 r y 1` — represent the
*same* class in `Ĥ⁰(shiftDown C)`.  Proof: `[a]` is the target seam of the
connecting map on the `Ĥ⁻¹(C)` corner class `E`
(`tateδ_shiftDown_tateNegOneClass_cup_snake`), which equals the shifted `(-1,1)`
cup, itself `[b]` (`tateCup_explicit_pNegOne_q1` on the shifted data).  The
`(0) = (-1)+1` degree `eqToHom` collapses definitionally.  This is the genuinely
abstract, snake-free content that decouples the augmentation crux
`exists_negSeamSection_cancellation_m0_augmentation_preimage` from the circular
`negSeam_tateH0Class_coboundary_witness` chase. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, target degree -1): class identity
theorem negSeamTarget_tateH0Class_eq (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    tateH0Class (CFT.Foundations.shiftDown C)
        ⟨CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
            ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
              LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩,
          negSeamPullback_tateNegTwoQ1CupElement_mem_invariants A B C φ x hx y hy⟩
      = tateH0Class (CFT.Foundations.shiftDown C)
          ⟨tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
              (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1),
            tateNegOneCupCochain_negDegSeamPullback_mem_invariants A B C φ x hx y hy⟩ :=
  -- Snake: `[a] = tateCup (shiftDown A) B (shiftDown C) … (-1) 1 (…)`.
  (tateδ_shiftDown_tateNegOneClass_cup_snake A B C φ x hx y hy
      (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)).trans
    -- Explicit `(-1,1)` cup on the shifted data `= eqToHom (…) [b]`, and the
    -- `(0) = (-1)+1` degree `eqToHom` is collapsed cheaply via the `subst`-based
    -- `tateCohomology_eqToHom_hom_heq` (no heavy `whnf` over `tateCohomology`).
    ((tateCup_explicit_pNegOne_q1 (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
      (shiftDownPairingLeft A B C φ)
      ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
          (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
      (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
          (shiftDownShortComplex_shortExact A) x hx) y hy).trans
      (eq_of_heq (tateCohomology_eqToHom_hom_heq (CFT.Foundations.shiftDown C)
          ((-1 : ℤ) + 1) (by ring) _)))

open CFT.Foundations CategoryTheory.Limits in
/-- **`[seam cup]_{M0} = δ_C[α_{M0}]` in `Ĥ⁰(shiftDown C)`** (index-0 / `(-2,1)`-frame
analogue of the base-frame `seamDescentCupClass_eq_deltaC`; deliverable of
`cup-13-5-2-3-2-2-3-1-2-1-1-1-3-1-2-4-2-1-1`, HALF A of the index-0 δ_C-cancellation
tower).

The class in `Ĥ⁰(shiftDown C)` of the index-0 (constant) seam cup `0`-cochain
`b := tateNegOneCupCochain (shiftDown A) B (shiftDown C) … 0 r y 1`
(`r = negDegSeamPullback (SES A) 0 x hx (fun _ => 1)`) equals the norm-SES
connecting-map image `δ_C^{(-1)}` of the `Ĥ⁻¹(C)` class
`α_{M0} := (tateCohomologyNegOneIsoKerNorm C).inv ⟨[V], _⟩` of the degree-`(-2,1)`
contraction element `V := tateNegTwoQ1CupElement A B C φ x y` (its `ker N_G`
membership from `tateNegTwoQ1CupElement_mem_kerNorm`).

This is the CLASS-LEVEL cup-δ transport half; it is NOT `[w'] = 0` and NOT a
restatement of `negSeamTarget_tateH0Class_eq` (`[a] = [b]`).  It carries the
honest index-0 content flagged in the parent's SPEC CORRECTION: unlike the
base-frame `seamDescentCupClass_eq_deltaC` (which uses `δ_C^{(0)}` of a `Ĥ⁰(C)`
class `α`), the index-0 degeneration drops the seam element `V` from a `Cᴳ`-class
to a `ker N_G`-class, so `α_{M0} ∈ Ĥ⁻¹(C)` and the connecting map is `δ_C^{(-1)}`
(F2 = `tateCup_shiftDown_delta_left_negTwo_one`, the source degree `-2` case).

CRUX-FREE F1/F2/F3 ASSEMBLY (index-0 version of `seamDescentCupClass_eq_deltaC`),
from three landed, mutually-independent identities:
  * (F1+F2) `tateδ_shiftDown_tateNegOneClass_cup`: `δ_C^{(-1)}[α_{M0}]` equals the
    shifted `(-1,1)` cup on `tateNegOneClass (shiftDown A) r hr ⊗ ȳ` — this is the
    composite of the snake-free chain-level cup formula F1
    (`tateNegOneClass_tateNegTwoQ1CupElement_eq`) and the first-slot δ-Leibniz
    transport F2 (`tateCup_shiftDown_delta_left_negTwo_one`, already proven);
  * (F3) `tateδ_shiftDown_tateNegOneClass_cup_snake`: that shifted `(-1,1)` cup
    equals `[a]` (the seam pullback of `V`);
  * `negSeamTarget_tateH0Class_eq`: `[a] = [b]`, the index-0 seam cup class.
Chaining `[b] = [a] = shifted cup = δ_C^{(-1)}[α_{M0}]` closes the goal. No new
`sorry` (all three inputs are landed statements). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, target deg 0): [seam]_{M0} = δ_C[α]
theorem seamDescentCupClassM0_eq_deltaC (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    tateH0Class (CFT.Foundations.shiftDown C)
        ⟨tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
            (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
            ((CFT.Foundations.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) 0 x hx :
                (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1),
          tateNegOneCupCochain_negDegSeamPullback_mem_invariants A B C φ x hx y hy⟩
      = (TateCohomology.δ (shiftDownShortComplex_shortExact C) (-1)).hom
          ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm C).inv.hom
            ⟨((Rep.coinvariantsMk k G).app C).hom
                (tateNegTwoQ1CupElement A B C φ x y),
              LinearMap.mem_ker.2
                (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩) := by
  classical
  -- Pin the `ker N_G` witness so `δ_C^{(-1)}` transport (F1+F2) fires on the RHS.
  set hv := tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy with hhv
  -- RHS: `δ_C^{(-1)}[α_{M0}] = shifted (-1,1) cup` (F1+F2).
  rw [tateδ_shiftDown_tateNegOneClass_cup A B C φ x hx y hy hv]
  -- LHS `[b] = [a]` (`negSeamTarget_tateH0Class_eq`), then `[a] = shifted cup` (F3).
  exact (negSeamTarget_tateH0Class_eq A B C φ x hx y hy).symm.trans
    (tateδ_shiftDown_tateNegOneClass_cup_snake A B C φ x hx y hy hv)

-- Long proof (41 lines), the three questions: (1) necessary? Yes: the `p ≤ -2, q = 1` boundary has
-- the same shape as `tateCup_explicit_pNegOne_q1` (delta reduction, seam identity, injective target
-- `δ`, degree casts). (2) lemma to extract? The shared cast step `tδeq` cannot use
-- `tateδ_hom_eqToHom` (object `C` vs `X₃`, see the twin). (3) suboptimal or circular? No.
/-- **Deliverable 3 of `cup-13-5-1`: the faithful `p ≤ -2`, `q = 1` boundary
statement.**  The explicit low-degree Tate cup
`Ĥ⁻²(G, A) × Ĥ¹(G, B) → Ĥ⁻¹(G, C)` (blueprint `cup:tate-explicit`, Prop. 2.14,
case `p = -2`, `q = 1`, target degree `-1 ≤ 0`).

The source class is `tateNegClass A 1 x hx` (a complete-resolution `2`-cochain,
living in `Ĥ⁻²(G, A) = Ĥ^{Int.negSucc 1}`) cupped with the `1`-cocycle class
`tateCocycleClass B 1 y hy ∈ Ĥ¹(G, B)`.  The result equals the `Ĥ⁻¹(G, C)` class of
the explicit degree-`(-2,1)` contraction element `tateNegTwoQ1CupElement A B C φ x y`
(`cup-13-5-1-1`), read through the concrete kernel identification
`Ĥ⁻¹ ≅ ₙC / I_G C` (`CFT.Foundations.tateCohomologyNegOneIsoKerNorm C`); its
`ker N_G` membership is discharged inline (`have hv`) from
`tateNegTwoQ1CupElement_mem_kerNorm` (`cup-13-5-1-2`), exactly as the invariance
`have hv` in `tateCup_explicit_pNegOne_q1`.  The degree bridge
`(-1 : ℤ) = (-2) + 1` is absorbed by `eqToHom`.

The final cohomology-class equality is discharged (`cup-13-5-2`) by the
dimension-shift / snake-descent route one Tate degree below the `p = -1`
boundary: cancel the injective target connecting map `TateCohomology.δ hS (-2+1)` (Ind-acyclic
middle), rewrite the source side with the landed δ-Leibniz
`tateCup_shiftDown_delta_left_negTwo_one` and the target side with the landed
dimension-shift `tateδ_shiftDown_tateNegOneClass_cup`.  Axiom-clean (no `sorry`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): p = -2 branch, q = 1 boundary
theorem tateCup_explicit_pNegTwo_q1 (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    (tateCup (k := k) (G := G) A B C φ (-2) (1 : ℤ)).hom
        (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B 1 y hy) =
      (eqToHom (congrArg (tateCohomology C)
          (by ring : (-1 : ℤ) = (-2 : ℤ) + (1 : ℤ)))).hom
        (have hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
              (((Rep.coinvariantsMk k G).app C).hom
                (tateNegTwoQ1CupElement A B C φ x y)) = 0 := by
            exact tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy
          (CFT.Foundations.tateCohomologyNegOneIsoKerNorm C).inv.hom
            ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
              LinearMap.mem_ker.2 hv⟩) := by
  -- ABSTRACT (-2,1) cup route (q̄-BYPASS, `cup-negtwo-m0-deltaboth-reroute-1`).
  -- Mirror of `tateCup_explicit_pNegOne_q1`, one Tate degree lower: the target
  -- connecting map `TateCohomology.δ (SES C) (-2+1)` is an iso (Ind-acyclic middle,
  -- `isZero_tateCohomology_ind_full`), hence injective; prove the `Ĥ⁻¹(C)`
  -- equality after applying it.  On the source side the landed δ-Leibniz
  -- `tateCup_shiftDown_delta_left_negTwo_one` (F2) lands the abstract cup; on the
  -- target side the landed dimension-shift `tateδ_shiftDown_tateNegOneClass_cup`
  -- (F1) lands the SAME shifted `(-1,1)` cup on `tateNegOneClass (shiftDown A) r`.
  -- No naive-lift primitive `P`, norm value `q̄ ∈ Ĥ⁰(C)`, or M0 seam cocycle `w'`
  -- is ever constructed.
  classical
  have hS := shiftDownShortComplex_shortExact C
  have hac : ∀ n, CategoryTheory.Limits.IsZero
      (tateCohomology (shiftDownShortComplex C).X₂ n) :=
    fun n => isZero_tateCohomology_ind_full C n
  have : IsIso (TateCohomology.δ hS ((-2 : ℤ) + 1)) := isIso_tateδ_of_acyclic_middle hS hac (-2 + 1)
  -- Naturality of `TateCohomology.δ` under the degree-`eqToHom` (verbatim as in
  -- `tateCup_explicit_pNegOne_q1`): it slides past the source degree `eqToHom`,
  -- producing the target degree `eqToHom`.
  have tδeq : ∀ (p1 p2 : ℤ) (h : p1 = p2) (t : tateCohomology C p1),
      (TateCohomology.δ hS p2).hom ((eqToHom (congrArg (tateCohomology C) h)).hom t)
        = (eqToHom (congrArg (tateCohomology (shiftDown C))
            (by rw [h] : p1 + 1 = p2 + 1))).hom ((TateCohomology.δ hS p1).hom t) := by
    intro p1 p2 h t; subst h; simp only [eqToHom_refl, ModuleCat.id_apply]
  -- The `ker N_G` membership of the contraction element `V`.
  have hv : (CFT.Foundations.normCoinvariantsToInvariants C).hom
      (((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y)) = 0 :=
    tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy
  -- Cancel the injective target connecting map `TateCohomology.δ hS (-2 + 1)`.
  apply (ModuleCat.mono_iff_injective (TateCohomology.δ hS ((-2 : ℤ) + 1))).1 inferInstance
  -- LHS: F2 (source δ-Leibniz).  RHS: slide the degree `eqToHom` past `TateCohomology.δ`
  -- (`tδeq`), then F1 (target dimension-shift).  Both sides land the same shifted
  -- `(-1,1)` cup (degrees `-2 + 1 ≡ -1`); the degree `eqToHom` collapses.
  rw [tateCup_shiftDown_delta_left_negTwo_one A B C φ x hx y hy,
      tδeq (-1) (-2 + 1) (by ring),
      tateδ_shiftDown_tateNegOneClass_cup A B C φ x hx y hy hv]
  simp


/-- **A-slot `delta_left` transport of `tateCup (-2, q)` (n = 1 boundary) at target
Tate degree 0** (deliverable of `profinite-cup-1-1-1-1-3-1-3-4-1-2-1-2`, boundary
branch; the `n = 1` companion of `tateCup_shiftDown_delta_left_negSucc`, blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, `q = 0` boundary).

Boundary of the `q = 0` LHS glue half: with source degree `Int.negSucc 1 = -2`
(so `n = 1`), second-slot length `N = (1+1)+0 = 2`, the shifted first slot lands
in Tate degree `Int.negSucc 1 + 1 = -1`, i.e. the `ker N_G` model
`tateNegOneClass (shiftDown A)`, NOT a `tateNegClass` (which needs `[NeZero (n-1)]`,
failing at `n = 1`).  This is the exact analogue of
`tateCup_shiftDown_delta_left_negTwo_one` (which handled the `q = 1` boundary), one
target degree lower (`q = 0`, second-slot length `2` instead of `1`).

Proof: the raw `delta_left` identity `tateCup_shiftDown_delta_left A B C φ (-2) 2`
(no acyclicity needed) evaluated on the pure class `x̄ ⊗ ȳ`, then track the first
slot with `tateδ_shiftDown_tateNegClass_boundary` (`cup-13-5-2-1`).  No new `sorry`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) delta_left;
-- cup:tate-explicit (Prop. 2.14, p = -2 boundary, q = 0)
theorem tateCup_shiftDown_delta_left_pNeg1_q0 (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
        (show ((Int.negSucc 1 + ((((1 + 1) + 0 : ℕ)) : ℤ)) + 1)
            = ((Int.negSucc 1 + 1) + ((((1 + 1) + 0 : ℕ)) : ℤ)) by ring))).hom
        ((TateCohomology.δ (shiftDownShortComplex_shortExact C)
            (Int.negSucc 1 + ((((1 + 1) + 0 : ℕ)) : ℤ))).hom
          ((tateCup A B C φ (Int.negSucc 1) ((((1 + 1) + 0 : ℕ)) : ℤ)).hom
            (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B ((1 + 1) + 0) y hy)))
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (Int.negSucc 1 + 1)
            ((((1 + 1) + 0 : ℕ)) : ℤ)).hom
          (tateNegOneClass (shiftDown A)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
                (shiftDownShortComplex_shortExact A) x hx)
            ⊗ₜ[k] tateCocycleClass B ((1 + 1) + 0) y hy) := by
  -- Raw `delta_left` identity at `p = -2 = Int.negSucc 1`, `q = 2` for the shiftDown
  -- SESs (no acyclicity needed: the identity holds unconditionally).
  -- Use the literal `-2` (≡ `Int.negSucc 1`) so the boundary seam identity
  -- (`cup-13-5-2-1`, stated at `-2`) fires syntactically on the first slot.
  have hd := tateCup_shiftDown_delta_left A B C φ (-2 : ℤ) ((((1 + 1) + 0 : ℕ)) : ℤ)
  -- Evaluate on the pure class `x̄ ⊗ ȳ`.
  have happ := congr($(hd).hom
    (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B ((1 + 1) + 0) y hy))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at happ
  rw [tateδ_shiftDown_tateNegClass_boundary] at happ
  exact happ.symm

/-- **A-slot `delta_left` reduction of `tateCup (-2, (1+1)+q)` to the shiftDown
`(-1)` cup on `tateNegOneClass (shiftDown A)`, general target Tate degree `q ≥ 0`**
(base-case first-slot half of `profinite-cup-1-1-1-1-3-2-4-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, base `n = 1`, source degree `-2`).

The general-`q` analogue of `tateCup_shiftDown_delta_left_pNeg1_q0` (which is the
`q = 0` boundary).  Since the source degree is `-2` (`n = 1`), the first-slot
dimension shift lands in the `ker N_G` model `tateNegOneClass (shiftDown A)`
(degree `-1`), NOT a `tateNegClass` (which needs `[NeZero 0]`), so it cannot be
obtained from `tateCup_shiftDown_delta_left_negSucc`.  Same single step as the
`q = 0` lemma: the raw `delta_left` identity `tateCup_shiftDown_delta_left A B C φ
(-2) ((1+1)+q)` (no acyclicity needed) evaluated on the pure class `x̄ ⊗ ȳ`, then
the boundary seam `tateδ_shiftDown_tateNegClass_boundary` (`cup-13-5-2-1`) tracks
the first slot.  No new `sorry`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) delta_left;
-- cup:tate-explicit (Prop. 2.14, boundary p = -2, n = 1, general q)
theorem tateCup_shiftDown_delta_left_pNeg1_qgen (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
        (show ((-2 + ((((1 + 1) + q : ℕ)) : ℤ)) + 1)
            = ((-2 + 1) + ((((1 + 1) + q : ℕ)) : ℤ)) by ring))).hom
        ((TateCohomology.δ (shiftDownShortComplex_shortExact C)
            (-2 + ((((1 + 1) + q : ℕ)) : ℤ))).hom
          ((tateCup A B C φ (-2) ((((1 + 1) + q : ℕ)) : ℤ)).hom
            (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B ((1 + 1) + q) y hy)))
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (-2 + 1)
            ((((1 + 1) + q : ℕ)) : ℤ)).hom
          (tateNegOneClass (shiftDown A)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
                (shiftDownShortComplex_shortExact A) x hx)
            ⊗ₜ[k] tateCocycleClass B ((1 + 1) + q) y hy) := by
  -- Raw `delta_left` identity at `p = -2`, `q = (1+1)+q` for the shiftDown SESs.
  have hd := tateCup_shiftDown_delta_left A B C φ (-2 : ℤ) ((((1 + 1) + q : ℕ)) : ℤ)
  -- Evaluate on the pure class `x̄ ⊗ ȳ`.
  have happ := congr($(hd).hom
    (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B ((1 + 1) + q) y hy))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at happ
  rw [tateδ_shiftDown_tateNegClass_boundary] at happ
  exact happ.symm

/-- **A-slot `delta_left` transport of `tateCup (Int.negSucc (m+2), q)` at target Tate
degree 0** (deliverable of `profinite-cup-1-1-1-1-3-1-3-4-1-2-1-2`, generic branch;
blueprint `cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, `q = 0` boundary,
`n = m+2 ≥ 2`).

Generic (`n ≥ 2`) LHS glue half.  With source degree `Int.negSucc (m+2)`,
second-slot length `N = ((m+2)+1)+0 = m+3`, the shifted first slot lands in Tate
degree `Int.negSucc (m+2) + 1 = Int.negSucc (m+1)`, i.e.
`tateNegClass (shiftDown A) (m+1)` on the seam pullback `negDegSeamPullback … (m+1) x hx`.
Parent-friendly re-indexing of the already-proved general reduction
`tateCup_shiftDown_delta_left_negSucc` (its `n := m+1`, `N := ((m+2)+1)+0`); the
`[NeZero (m+1)]` hypothesis it needs holds automatically, and the second-slot
`[NeZero N]` is supplied inline.  No new `sorry`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) delta_left;
-- cup:tate-explicit (Prop. 2.14, p = Int.negSucc (m+2) ≤ -2, q = 0)
theorem tateCup_shiftDown_delta_left_pNegSucc_q0 (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0) :
    (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
        (show ((Int.negSucc (m + 2) + ((((m + 2) + 1) + 0 : ℕ) : ℤ)) + 1)
            = ((Int.negSucc (m + 2) + 1) + ((((m + 2) + 1) + 0 : ℕ) : ℤ)) by
          ring))).hom
        ((TateCohomology.δ (shiftDownShortComplex_shortExact C)
            (Int.negSucc (m + 2) + ((((m + 2) + 1) + 0 : ℕ) : ℤ))).hom
          ((tateCup A B C φ (Int.negSucc (m + 2)) ((((m + 2) + 1) + 0 : ℕ) : ℤ)).hom
            (tateNegClass A (m + 2) x hx
              ⊗ₜ[k] tateCocycleClass B (((m + 2) + 1) + 0) y hy)))
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (Int.negSucc (m + 2) + 1)
            ((((m + 2) + 1) + 0 : ℕ) : ℤ)).hom
          (tateNegClass (shiftDown A) (m + 1)
              (CFT.Foundations.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) (m + 1) x hx)
              (CFT.Foundations.negDegSeamPullback_isCocycle
                (shiftDownShortComplex_shortExact A) (m + 1) x hx)
            ⊗ₜ[k] tateCocycleClass B (((m + 2) + 1) + 0) y hy) := by
  -- Direct re-index of the general negative-degree reduction (`n := m+1`).
  have : NeZero ((((m + 2) + 1) + 0 : ℕ)) := ⟨by omega⟩
  exact tateCup_shiftDown_delta_left_negSucc A B C φ (m + 1) x hx
    (((m + 2) + 1) + 0) y hy

/-- **Shifted `(-1, 2)` cup expansion for the `n = 1`, `q = 0` seam RHS**
(blueprint `cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`,
`n = 1`).

The RHS explicit-cochain expansion consumed by the assembly of
`tateδ_shiftDown_tateNegOneClass_cup_q0`: the shifted negative-degree Tate cup
`tateCup (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
  (Int.negSucc 1 + 1) 2` (source degree `Int.negSucc 1 + 1 = -1`, second-slot
degree `2`) applied to `tateNegOneClass (shiftDown A) r hr ⊗ₜ tateCocycleClass B 2 y hy`
(with `r`/`hr` the norm-kernel seam pullback matching
`tateδ_shiftDown_tateNegClass_boundary`) equals the `Ĥ¹(shiftDown C)` class
(`tateCocycleClass`) of the explicit shiftDown cup cochain
`tateNegOneCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
  (0 + 1) r y`, since `(Int.negSucc 1 + 1) + 2 = 1`.

This is the `p = -1`, `q = 2` (first slot `tateNegOneClass`, Tate degree `-1`)
analogue of `tateCup_explicit_p0_base_q1` (which handles the `p = 0` first slot
via `tateH0Class`).  It is a direct specialisation of the general `p = -1`,
`q ≥ 2` explicit cup formula `tateCup_explicit_pNegOne_q_ge_two` at `m = 0`,
instantiated on the shifted data `shiftDown A`, `shiftDown C`,
`shiftDownPairingLeft A B C φ` and the seam-pullback first-slot representative
`r = negDegSeamPullback … 0 x hx (fun _ => 1)` (`hr` its `ker N_G` membership).
The explicit cochain named in the conclusion is the SAME one used by the
snake-crux sibling. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): RHS cup expansion
theorem tateCup_shiftDown_tateNegOneClass_q0_explicit (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
        (shiftDownPairingLeft A B C φ) (Int.negSucc 1 + 1) ((1 + 1 : ℕ) : ℤ)).hom
        (tateNegOneClass (shiftDown A)
            ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
                : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
            (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
              (shiftDownShortComplex_shortExact A) x hx)
          ⊗ₜ[k] tateCocycleClass B (1 + 1) y hy) =
      have hcocycle : inhomogeneousCochains.d (shiftDown C) (0 + 1)
          (tateNegOneCupCochain (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (0 + 1)
            ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
                : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
            y) = 0 :=
        tateNegOneCupCochain_isCocycle (shiftDown A) B (shiftDown C)
          (shiftDownPairingLeft A B C φ)
          ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
              : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
          (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
            (shiftDownShortComplex_shortExact A) x hx)
          0 y hy
      tateCocycleClass (shiftDown C) (0 + 1)
        (tateNegOneCupCochain (shiftDown A) B (shiftDown C)
          (shiftDownPairingLeft A B C φ) (0 + 1)
          ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
              : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
          y) hcocycle :=
  tateCup_explicit_pNegOne_q_ge_two (shiftDown A) B (shiftDown C)
    (shiftDownPairingLeft A B C φ)
    ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
        : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
    (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
      (shiftDownShortComplex_shortExact A) x hx)
    0 y hy

/-- Class-level congruence for `tateCocycleClass`: equal cochains give equal
classes (the cocycle-hypothesis argument is proof-irrelevant).  A small utility
used to transport a `tateCocycleClass` along a pointwise reformulation of its
representative cochain. -/
theorem tateCocycleClass_congr (B : Rep k G) (q : ℕ) [NeZero (q + 1)]
    (a a' : (Fin (q + 1) → G) → B)
    (ha : inhomogeneousCochains.d B (q + 1) a = 0)
    (ha' : inhomogeneousCochains.d B (q + 1) a' = 0)
    (h : a = a') :
    tateCocycleClass B (q + 1) a ha = tateCocycleClass B (q + 1) a' ha' := by
  subst h; rfl

/-- **Reformulation of the raw-`y`, `q = 0` cup cochain via the homogeneous cochain
`Psi B (m+3) y`.**  Since `Φ ∘ Ψ = id` (`Phi_Psi`), evaluating the inhomogeneous
cocycle `y` at a tuple `u` equals evaluating the *homogeneous* cochain
`Psi B (m+3) y` at `Fin.partialProd u`.  Hence the raw-`y`, `q = 0` cup cochain
`tateNegCupCochain A B C φ (m+2) 0 x y` is the contraction of `x` against
`Psi B (m+3) y` on the `Fin.partialProd`-normalised absolute tuples
`Fin.partialProd (Fin.append (τ.rev) σ)`.  Feeds the crux of
`tateNegCupCochain_q0_class_eq_PhiPsi_q1`. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
theorem tateNegCupCochain_q0_eq_Psi_partialProd (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : (Fin (m + 2) → G) → A) (y : (Fin (m + 3) → G) → B) :
    tateNegCupCochain A B C φ (m + 2) 0 x y
      = fun σ => ∑ τ : Fin (m + 2) → G,
          φ.hom (x τ ⊗ₜ[k]
            Psi B (m + 3) y
              (Fin.partialProd (@Fin.append (m + 2) 1 G (fun i => τ i.rev) σ))) := by
  funext σ
  rw [tateNegCupCochain_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact congrArg (fun b => φ.hom (x τ ⊗ₜ[k] b))
    (congrFun (Phi_Psi B (m + 3) y).symm (@Fin.append (m + 2) 1 G (fun i => τ i.rev) σ))

/-- **Reformulation of the `Phi`/`Psi`, `q = 1` cup cochain via the homogeneous
cochain `Psi B (m+3) y`.**  Unfolding `Phi C 1` (evaluate at `Fin.partialProd σ`)
and `tateNegCupCochain … 1`, the `q = 1` cup cochain
`Phi C 1 (tateNegCupCochain A B C φ (m+2) 1 x (Psi B (m+3) y))` is the contraction
of `x` against the SAME homogeneous cochain `Psi B (m+3) y`, but on the tuples
`Fin.append (τ.rev) (Fin.partialProd σ)` (raw reversed `τ`, then the normalised
`σ`-block).  Feeds the crux of `tateNegCupCochain_q0_class_eq_PhiPsi_q1`. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2)
theorem PhiPsi_q1_eq_Psi_append (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : (Fin (m + 2) → G) → A) (y : (Fin (m + 3) → G) → B) :
    Phi C 1 (tateNegCupCochain A B C φ (m + 2) 1 x (Psi B (m + 3) y))
      = fun σ => ∑ τ : Fin (m + 2) → G,
          φ.hom (x τ ⊗ₜ[k]
            Psi B (m + 3) y
              (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (Fin.partialProd σ))) := by
  funext σ
  change tateNegCupCochain A B C φ (m + 2) 1 x (Psi B (m + 3) y) (Fin.partialProd σ) = _
  rw [tateNegCupCochain_apply]

/-- **PP-form boundary descent RHS collapse (pure reindexing).**  The homogeneous
(`Psi`-framed) analogue of `negDegSeamBoundaryDescent_rhs_collapse`, differing only
in that the second tensor factor is the *homogeneous* cochain
`Psi B (m+3) y` on the `Fin.partialProd g` (`Fin 2`) block rather than the raw-`y`
`Fin 1` block.  After the section has been eliminated by
`negDegSeamDiff_eq_alt_residual`, the `τ`-summed alternating `insertNth` `ker ν`
residual double sum collapses — by the reindexing `s ↔ (h, τ)` via
`sum_eq_sum_insertNth`/`Fin.removeNth_insertNth` — to a single sum over
`s : Fin (m+3) → G` of the `p`-independent residual paired against the inner
alternating `removeNth` `Psi`-face sum.  Pure reindexing (no cocycle relation is
used); the proof is identical to `negDegSeamBoundaryDescent_rhs_collapse` because
the second tensor factor is carried through as an opaque function of `τ`.

ROUTE (i) (profinite-cup-1-1-1-1-3-2-3-4-1-1-1-1; PP-ROUTE-CANONICAL-DECISION.md,
FACESUM-REFUTATION.md): the residual is now the section-FREE canonical residual
`negDegSeamLiftCanon - negSeamCanonSingle` (written per-coordinate at `t` in the
carrier `A.V` to avoid the `ind A` / `(shiftDownShortComplex A).X₂` `HSub` friction),
mirroring `negDegSeamDiffCanon_eq_alt_residual`; the canonical `negSeamCanonSingle`
piece still cancels under the alternating `insertNth` sum.  Feeds the canonical
`_rawLHS` discharge (profinite-cup-seamdescent-redesign-2-1-1-1-1-1-1-2). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p≤-2, i+N=0, n=m+2): PP descent reindexing (canon)
theorem negDegSeamBoundaryDescent_rhs_collapse_PP (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (g : Fin (0 + 1) → G) (t : G) :
    (∑ τ : Fin (m + 2) → G,
        φ.hom
          ((∑ p : Fin (m + 3), ∑ h : G, (-1 : k) ^ (p : ℕ) •
              ((CFT.Foundations.negDegSeamLiftCanon A (m + 1) x (Fin.insertNth p h τ)) t
                - (CFT.Foundations.negSeamCanonSingle A
                    ((x : (Fin ((m + 2) + 1) → G) → A) (Fin.insertNth p h τ))) t))
            ⊗ₜ[k] Psi B (m + 3) y
                (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (Fin.partialProd g))))
      = ∑ s : Fin (m + 3) → G,
          φ.hom
            (((CFT.Foundations.negDegSeamLiftCanon A (m + 1) x s) t
                - (CFT.Foundations.negSeamCanonSingle A
                    ((x : (Fin ((m + 2) + 1) → G) → A) s)) t)
              ⊗ₜ[k] ∑ p : Fin (m + 3), (-1 : k) ^ (p : ℕ) •
                Psi B (m + 3) y
                  (@Fin.append (m + 2) 2 G (fun i => (Fin.removeNth p s) i.rev)
                    (Fin.partialProd g))) := by
  -- Identical to `negDegSeamBoundaryDescent_rhs_collapse`: push `φ`/`⊗` over the
  -- sums, pull the `(-1)^p` scalar out, reorder so the insert position `p` is
  -- outermost, and collapse the joint `(h, τ)` sum to a single `s`-sum per fixed
  -- `p` via `sum_eq_sum_insertNth`.  The `Psi`-framed second tensor factor is an
  -- opaque function of `τ`, so the reindexing is unaffected.
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [sum_eq_sum_insertNth (m + 2) p]
  simp only [Fin.removeNth_insertNth]

/-- **General-`q` PP-form boundary descent RHS collapse (pure reindexing).**  The
general-`q` analogue of `negDegSeamBoundaryDescent_rhs_collapse_PP`, in which the
second `Fin.append` block is `Fin (q + 2)` (the `Fin.partialProd g` block for
`g : Fin (q + 1) → G`) rather than `Fin 2`, and the seam length is `m`
(`τ : Fin (m + 1) → G`, `s : Fin (m + 2) → G`).  Exactly as in the `q = 0`
specialisation, the `τ`-summed alternating `insertNth` canonical-residual double
sum collapses — by the reindexing `s ↔ (h, τ)` via
`sum_eq_sum_insertNth`/`Fin.removeNth_insertNth` — to a single sum over
`s : Fin (m + 2) → G` of the `p`-independent residual paired against the inner
alternating `removeNth` `Psi`-face sum.  Pure reindexing (no cocycle relation is
used); the `Psi`-framed second tensor factor is an opaque function of `τ`, so the
reindexing is unaffected — the proof is byte-identical to the `q = 0` case up to
the seam-length index `(m + 1)` in `sum_eq_sum_insertNth`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p≤-2, i+N=0): general-q PP descent reindexing
-- (canon)
theorem negDegSeamBoundaryDescent_rhs_collapse_PP_qgen (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) [DecidableEq G] (m : ℕ) (q : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (y : (Fin ((m + 1) + (q + 1)) → G) → B)
    (g : Fin (q + 1) → G) (t : G) :
    (∑ τ : Fin (m + 1) → G,
        φ.hom
          ((∑ p : Fin (m + 2), ∑ h : G, (-1 : k) ^ (p : ℕ) •
              ((CFT.Foundations.negDegSeamLiftCanon A m x (Fin.insertNth p h τ)) t
                - (CFT.Foundations.negSeamCanonSingle A
                    ((x : (Fin (m + 2) → G) → A) (Fin.insertNth p h τ))) t))
            ⊗ₜ[k] Psi B ((m + 1) + (q + 1)) y
                (@Fin.append (m + 1) (q + 2) G (fun i => τ i.rev) (Fin.partialProd g))))
      = ∑ s : Fin (m + 2) → G,
          φ.hom
            (((CFT.Foundations.negDegSeamLiftCanon A m x s) t
                - (CFT.Foundations.negSeamCanonSingle A
                    ((x : (Fin (m + 2) → G) → A) s)) t)
              ⊗ₜ[k] ∑ p : Fin (m + 2), (-1 : k) ^ (p : ℕ) •
                Psi B ((m + 1) + (q + 1)) y
                  (@Fin.append (m + 1) (q + 2) G (fun i => (Fin.removeNth p s) i.rev)
                    (Fin.partialProd g))) := by
  -- Identical to `negDegSeamBoundaryDescent_rhs_collapse_PP`: push `φ`/`⊗` over the
  -- sums, pull the `(-1)^p` scalar out, reorder so the insert position `p` is
  -- outermost, and collapse the joint `(h, τ)` sum to a single `s`-sum per fixed
  -- `p` via `sum_eq_sum_insertNth` (seam length `m + 1`).  The `Psi`-framed second
  -- tensor factor is an opaque function of `τ`, so the reindexing is unaffected.
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [sum_eq_sum_insertNth (m + 1) p]
  simp only [Fin.removeNth_insertNth]

omit [Finite G] in
/-- **Recognition of the raw-`y` `removeNth` face as a reversed `Psi` of the
capped cochain** (structural helper for
`negDegSeamBoundaryDescent_rawFaceSum_collapse`, child
`profinite-cup-seamdescent-redesign-2-1-1-1-1-1-1-1`).

The single raw-`y` face appearing in the RHS inner alternating `removeNth` sum,
with its leading twist `B.ρ (w (last (m+1)))`, the internal reversed `w`-ratios,
the boundary coordinate `(w 0)⁻¹`, and the fixed cap `g 0`, is *exactly*
`Psi B (m+2) (cap y at g 0)` evaluated at the reversed tuple `w∘rev` extended by
`1`.  Indeed, with `W := snoc (w∘rev) 1 : Fin (m+3) → G`, one has `W 0 = w (last)`
(the twist), and the `Fin (m+2)` inhomogeneous ratios of `W`
`(W i.castSucc)⁻¹ * W i.succ` are precisely `snoc (reversed w-ratios) ((w 0)⁻¹)`
(the boundary coordinate arises at `i = last` where `W (last-1) = w 0` meets
`W last = 1`).  This is the recognition step that turns the reversed homogeneous
coboundary of these faces into `homogD B (m+2) (Psi …)`, to which the chain-map
identity `Psi_d` applies. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0): raw-y face = reversed Psi
-- of cap
theorem tateNegCupCochain_rawFace_eq_Psi_snoc (B : Rep k G) (m : ℕ)
    (y : (Fin (m + 3) → G) → B) (g : Fin (0 + 1) → G) (w : Fin (m + 2) → G) :
    B.ρ (w (Fin.last (m + 1)))
        (y (Fin.snoc
            (Fin.snoc
              (fun j : Fin (m + 1) =>
                (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
              ((w 0)⁻¹))
            (g 0)))
      = Psi B (m + 2) (fun u => y (Fin.snoc u (g 0)))
          (Fin.snoc (fun i : Fin (m + 2) => w i.rev) (1 : G)) := by
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
  set W : Fin (m + 3) → G := Fin.snoc (fun i : Fin (m + 2) => w i.rev) (1 : G) with hW
  -- The leading twist: `W 0 = w (last (m+1))`.
  have h0 : W 0 = w (Fin.last (m + 1)) := by
    have : (0 : Fin (m + 3)) = Fin.castSucc (0 : Fin (m + 2)) := by ext; simp
    rw [hW, this, Fin.snoc_castSucc, Fin.rev_zero]
  -- The inhomogeneous ratios of `W` are `snoc (reversed w-ratios) (w 0)⁻¹`.
  have hratio : (fun i : Fin (m + 2) => (W i.castSucc)⁻¹ * W i.succ)
      = Fin.snoc
          (fun j : Fin (m + 1) =>
            (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
          ((w 0)⁻¹) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · -- i = last (m+1): boundary coordinate `(w 0)⁻¹`.
      have hc : (Fin.last (m + 1)).castSucc = Fin.castSucc (Fin.last (m + 1)) := rfl
      have hcW : W ((Fin.last (m + 1)).castSucc) = w 0 := by
        rw [hW, Fin.snoc_castSucc, Fin.rev_last]
      have hsW : W ((Fin.last (m + 1)).succ) = 1 := by
        have : (Fin.last (m + 1)).succ = Fin.last (m + 2) := by ext; simp
        rw [hW, this, Fin.snoc_last]
      rw [hcW, hsW, Fin.snoc_last, mul_one]
    · -- i = j.castSucc (j : Fin (m+1)): internal reversed `w`-ratio.
      have hcW : W ((Fin.castSucc j).castSucc) = w (Fin.castSucc j).rev := by
        rw [hW, Fin.snoc_castSucc]
      have hsW : W ((Fin.castSucc j).succ) = w (Fin.succ j).rev := by
        have : (Fin.castSucc j).succ = Fin.castSucc (Fin.succ j) := by
          ext; simp [Fin.val_succ]
        rw [hW, this, Fin.snoc_castSucc]
      rw [Fin.snoc_castSucc, hcW, hsW]
  rw [h0, hratio]

omit [Finite G] in
/-- **Interior `snoc`-split of the homogeneous differential** (structural helper
for `negDegSeamBoundaryDescent_rawFaceSum_collapse`, child
`profinite-cup-seamdescent-redesign-2-1-1-1-1-1-1-1-1`).

For a homogeneous `N`-cochain `F` on `Fin (N+1) → G` and a tuple `sr`, the
alternating sum of `F` over the `Fin (N+1)` interior `removeNth` faces of
`Fin.snoc sr 1` (each re-capped by `1`) is the full homogeneous differential of
`F` at `Fin.snoc sr 1` minus its single boundary face (`removeNth (last)`, which
drops the appended `1` and returns `F sr`).  Pure `Fin` combinatorics
(`Fin.sum_univ_castSucc` block split, `Fin.removeNth_last`/`init_snoc`, and the
interior `removeNth (castSucc ·) (snoc · 1) = snoc (removeNth · ·) 1` commutation);
no cocycle relation is used. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0): homogD interior snoc-split
theorem homogD_snoc_interiorSplit (B : Rep k G) (N : ℕ)
    (F : (Fin (N + 1) → G) → B) (sr : Fin (N + 1) → G) :
    (∑ p : Fin (N + 1), (-1 : k) ^ (p : ℕ) • F (Fin.snoc (Fin.removeNth p sr) (1 : G)))
      = homogD B N F (Fin.snoc sr (1 : G)) - (-1 : k) ^ (N + 1) • F sr := by
  simp only [homogD, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  rw [Fin.succAbove_last]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc]
  rw [add_sub_cancel_right]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine congrArg (fun z => (-1 : k) ^ (i : ℕ) • F z) ?_
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [Fin.succAbove_of_le_castSucc _ _
        (by rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_last];
            exact Nat.lt_succ_iff.mp i.isLt),
      Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
      Fin.removeNth_apply]

-- Long proof (42 lines), the three questions: (1) necessary? Yes: the alternating `removeNth` face
-- sum is split into its first two faces and the rest, each rewritten by `Fin.removeNth` index
-- identities into the two-`Psi` capped differential. (2) lemma to extract? The `_base` and `_qgen`
-- variants repeat the index work on other shapes; the identities are Mathlib `Fin` lemmas. (3)
-- suboptimal or circular? No.
omit [Finite G] in
/-- **Standalone `y`-only collapse of the RHS inner alternating `removeNth`
raw-`y` `p`-face sum to the capped-cochain differential** (deliverable of child
`profinite-cup-seamdescent-redesign-2-1-1-1-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`,
`n = m + 2 ≥ 2`).

The pure combinatorial content of the PP `q = 0` raw-`y` crux, stripped of all
`x`, `φ`, and seam machinery.  The inner alternating `removeNth` `p`-face sum
(with its `p`-dependent leading twist `B.ρ ((removeNth p s)(last))`, reversed
internal ratios, boundary coordinate `(removeNth p s 0)⁻¹`, and fixed cap `g 0`)
is *exactly* the reversed homogeneous coboundary of the degree-`(m+1)`
homogeneous cochain `Y w = B.ρ (w (last)) (y (snoc (snoc (rev-ratios w) (w 0)⁻¹)
(g 0)))`.  Recognising each face as a reversed `Psi` of the cochain `yc`
obtained by capping `y` at `g 0` (`tateNegCupCochain_rawFace_eq_Psi_snoc`),
reindexing the `p`-sum by `Fin.rev`, isolating the boundary face via the interior
`snoc`-split (`homogD_snoc_interiorSplit`), and applying the chain-map identity
`Psi_d` (`homogD ∘ Psi = Psi ∘ d`) collapses the length-`(m+3)` alternating
`removeNth` sum to the closed form below: `(-1)^(m+2)` times the difference of the
`Psi`-framed **capped-cochain differential** `Psi B (m+3) (d yc)` at
`snoc (s∘rev) 1` and its boundary `Psi` face `(-1)^(m+3) • Psi B (m+2) yc (s∘rev)`.
No `x`, no `φ`; this is the genuine lossy step of the crux, fully machine-checked.

NOTE / CORRECTION (this session): the parent-notes premise that the capped
differential `d yc` further collapses (via `hy`) to a *single* leftover `y`-face,
yielding a clean *two-face* form, is **inaccurate**.  Evaluating `d y = 0` at
`snoc v (g 0)` and matching faces to `d yc` leaves **three** distinct raw-`y`
terms (the interior faces cancel, but the cap boundary produces
`(-1)^(m+3) y(v) + (-1)^(m+4) y(contract v(last) with g 0) +
(-1)^(m+3) y(snoc (init v) (g 0))`, of which the middle two differ only in the
last coordinate `v(last)*g 0` vs `g 0`).  So the honest closed form is the
`Psi (d yc)` form stated here; the `hy`-expansion of `d yc` into those raw faces
is a downstream step (left to child `-2`, which carries `hy`).  Faithful to
blueprint `cup:tate-explicit`; C2-VERIFIED TRUE (`ROUTE2-C2-PROBE.py`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=m+2): y-only removeNth
-- face collapse to Psi(d yc)
theorem negDegSeamBoundaryDescent_rawFaceSum_collapse (B : Rep k G) (m : ℕ)
    (y : (Fin (m + 3) → G) → B)
    (s : Fin (m + 3) → G) (g : Fin (0 + 1) → G) :
    (∑ p : Fin (m + 3), (-1 : k) ^ (p : ℕ) •
        B.ρ ((Fin.removeNth p s) (Fin.last (m + 1)))
          (y (Fin.snoc
              (Fin.snoc
                (fun j : Fin (m + 1) =>
                  ((Fin.removeNth p s) (Fin.castSucc j).rev)⁻¹ *
                    (Fin.removeNth p s) (Fin.succ j).rev)
                (((Fin.removeNth p s) 0)⁻¹))
              (g 0))))
      = (-1 : k) ^ (m + 2) •
          (Psi B (m + 3)
              ((inhomogeneousCochains.d B (m + 2)).hom
                (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0))))
              (Fin.snoc (fun i : Fin (m + 3) => s i.rev) (1 : G))
            - (-1 : k) ^ (m + 3) •
                Psi B (m + 2) (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0)))
                  (fun i : Fin (m + 3) => s i.rev)) := by
  set sr : Fin (m + 3) → G := fun i => s i.rev with hsr
  -- Reversal of `removeNth`: `(removeNth p s)∘rev = removeNth p.rev sr`.
  have hrev : ∀ p : Fin (m + 3),
      (fun i : Fin (m + 2) => (Fin.removeNth p s) i.rev) = Fin.removeNth p.rev sr := by
    intro p; funext i
    simp only [hsr, Fin.removeNth_apply, Fin.succAbove_rev_right]
  -- Step 1: recognise each raw-`y` face as a reversed `Psi` of the capped cochain.
  have hstep1 :
      (∑ p : Fin (m + 3), (-1 : k) ^ (p : ℕ) •
          B.ρ ((Fin.removeNth p s) (Fin.last (m + 1)))
            (y (Fin.snoc
                (Fin.snoc
                  (fun j : Fin (m + 1) =>
                    ((Fin.removeNth p s) (Fin.castSucc j).rev)⁻¹ *
                      (Fin.removeNth p s) (Fin.succ j).rev)
                  (((Fin.removeNth p s) 0)⁻¹))
                (g 0))))
        = ∑ p : Fin (m + 3), (-1 : k) ^ (p : ℕ) •
            Psi B (m + 2) (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0)))
              (Fin.snoc (Fin.removeNth p.rev sr) (1 : G)) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [tateNegCupCochain_rawFace_eq_Psi_snoc B m y g (Fin.removeNth p s), hrev p]
  rw [hstep1]
  -- Step 2: reindex the `p`-sum by `Fin.rev` (clears the `.rev` on `removeNth`).
  rw [← Equiv.sum_comp Fin.revPerm
        (fun p : Fin (m + 3) => (-1 : k) ^ (p : ℕ) •
          Psi B (m + 2) (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0)))
            (Fin.snoc (Fin.removeNth p.rev sr) (1 : G)))]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  -- Step 3: factor out `(-1)^(m+2)` from the reversed signs.
  have hsign : ∀ p : Fin (m + 3),
      (-1 : k) ^ ((p.rev : Fin (m + 3)) : ℕ) = (-1 : k) ^ (m + 2) * (-1 : k) ^ (p : ℕ) :=
    fun p => neg_one_pow_val_rev (m + 2) p
  rw [Finset.sum_congr rfl (fun p _ => by rw [hsign p, mul_smul]), ← Finset.smul_sum]
  -- Step 4: interior `snoc`-split → homogeneous differential minus boundary face.
  rw [homogD_snoc_interiorSplit B (m + 2)
      (Psi B (m + 2) (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0)))) sr]
  -- Step 5: chain-map identity `homogD ∘ Psi = Psi ∘ d`.
  have hPsid := LinearMap.congr_fun (Psi_d B (m + 2))
    (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0)))
  simp only [LinearMap.comp_apply] at hPsid
  rw [← hPsid]

-- Long proof (42 lines), the three questions: (1) necessary? Yes: `Psi` of the appended tuple is
-- unfolded at the leading coordinate (`hlead`, `Fin.partialProd` at `0` and `1`) and at the ratio
-- coordinates (`harg`), each an index computation on `Fin.append`. (2) lemma to extract? The
-- general-`q` version `Psi_append_partialProd_snoc_qgen` follows the same two steps on `Fin (q +
-- 2)`; the `Fin 2` case does not specialise from it syntactically (`Fin.snoc` vs `Fin.append`
-- shapes), so both stay. (3) suboptimal or circular? No.
omit [Finite G] in
/-- **RHS `Psi`-elimination on the `Fin 2` `partialProd` block** (genuine
computational sub-step of the PP `q = 0` raw-LHS crux
`kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS`, child
`profinite-cup-seamdescent-redesign-2-1-1-1-1-1`).

Unlike the LHS `Fin 1` face (handled by `Fin.append_right_eq_snoc` in the
caller), the PP RHS second block is `Fin.partialProd g` of length `Fin 2`
(`= ![1, g 0]`).  Applying the homogeneous framing `Psi B (m+3) y` to the
`Fin.append`ed tuple extracts the leading twist `B.ρ (w (last (m+1)))` and
rewrites the inner ratio tuple, which crosses the block boundary at index `m+1`,
into the explicit doubly-`snoc`'d raw-`y` coordinates: the internal `w`-ratios
for `j : Fin (m+1)`, then the boundary coordinate `(w 0)⁻¹` (from
`(w 0)⁻¹ * partialProd g 0 = (w 0)⁻¹ * 1`), then the last coordinate `g 0`
(from `(partialProd g 0)⁻¹ * partialProd g 1 = 1⁻¹ * g 0`).  This is the
boundary (`Fin 2`) analogue of the caller's `Fin 1` `hPsi` computation; it
eliminates `Psi` from the RHS, leaving the pure raw-`y` combinatorial matching. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0): PP RHS Psi-elim, Fin 2
-- block
theorem Psi_append_partialProd_snoc (B : Rep k G) (m : ℕ)
    (y : (Fin (m + 3) → G) → B) (w : Fin (m + 2) → G) (g : Fin (0 + 1) → G) :
    Psi B (m + 3) y
        (@Fin.append (m + 2) 2 G (fun i => w i.rev) (Fin.partialProd g))
      = B.ρ (w (Fin.last (m + 1)))
          (y (Fin.snoc
              (Fin.snoc
                (fun j : Fin (m + 1) =>
                  (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
                ((w 0)⁻¹))
              (g 0))) := by
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
  -- The two `partialProd g` coordinates.
  have hpp0 : Fin.partialProd g (0 : Fin 2) = 1 := Fin.partialProd_zero g
  have hpp1 : Fin.partialProd g (1 : Fin 2) = g 0 := by
    have := Fin.partialProd_succ g (0 : Fin 1)
    simpa [Fin.partialProd_zero] using this
  -- Leading twist: `append … 0 = w (last (m+1))`.
  have hlead : (@Fin.append (m + 2) 2 G (fun i => w i.rev) (Fin.partialProd g)) 0
      = w (Fin.last (m + 1)) := by
    have h0 : (0 : Fin (m + 2 + 2)) = Fin.castAdd 2 (0 : Fin (m + 2)) := by ext; simp
    rw [h0, Fin.append_left, Fin.rev_zero]
  -- Inner ratio tuple.
  have harg : (fun i : Fin (m + 3) =>
        ((@Fin.append (m + 2) 2 G (fun i => w i.rev) (Fin.partialProd g)) i.castSucc)⁻¹ *
          (@Fin.append (m + 2) 2 G (fun i => w i.rev) (Fin.partialProd g)) i.succ)
      = Fin.snoc
          (Fin.snoc
            (fun j : Fin (m + 1) => (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
            ((w 0)⁻¹))
          (g 0) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · -- i = last (m+2): both indices land in the `Fin 2` block.
      have hc : (Fin.last (m + 2)).castSucc = Fin.natAdd (m + 2) (0 : Fin 2) := by ext; simp
      have hs : (Fin.last (m + 2)).succ = Fin.natAdd (m + 2) (1 : Fin 2) := by ext; simp
      rw [hc, hs, Fin.append_right, Fin.append_right, hpp0, hpp1, Fin.snoc_last,
        inv_one, one_mul]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · -- j = last (m+1): boundary coordinate `(w 0)⁻¹`.
        have hc : ((Fin.last (m + 1)).castSucc : Fin (m + 3)).castSucc
            = Fin.castAdd 2 (Fin.last (m + 1)) := by ext; simp
        have hs : ((Fin.last (m + 1)).castSucc : Fin (m + 3)).succ
            = Fin.natAdd (m + 2) (0 : Fin 2) := by ext; simp
        rw [Fin.snoc_castSucc, Fin.snoc_last, hc, hs, Fin.append_left, Fin.append_right,
          Fin.rev_last, hpp0, mul_one]
      · -- j = j'.castSucc: internal `w`-ratio.
        have hc : ((j'.castSucc : Fin (m + 2)).castSucc : Fin (m + 3)).castSucc
            = Fin.castAdd 2 (Fin.castSucc j' : Fin (m + 2)) := by ext; simp
        have hs : ((j'.castSucc : Fin (m + 2)).castSucc : Fin (m + 3)).succ
            = Fin.castAdd 2 (Fin.succ j' : Fin (m + 2)) := by ext; simp
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hc, hs, Fin.append_left, Fin.append_left]
  rw [hlead, harg]
/-! ### `Fin.contractNth`/`Fin.snoc` interaction lemmas

Purely combinatorial identities describing how `Fin.contractNth` interacts with a
`Fin.snoc`-extended tuple (contraction at the last position, an interior
`castSucc` position, and the seam position adjacent to the appended entry).  They
are consumed by `capDiff_expand` below to expand the capped inhomogeneous
differential (blueprint.tex `cup:tate-explicit`, Prop. 2.14, `p ≤ -2`). -/
section FinHelpers
variable {α : Type*}

-- blueprint.tex cup:tate-explicit (Prop. 2.14): contraction at the last snoc position drops it
theorem contractNth_last_snoc (n : ℕ) (op : α → α → α) (g : Fin (n + 1) → α) (a : α) :
    Fin.contractNth (Fin.last (n + 1)) op (Fin.snoc g a) = g := by
  funext k
  rw [Fin.contractNth_apply_of_lt _ op _ k (by rw [Fin.val_last]; exact k.isLt),
    Fin.snoc_castSucc]

theorem contractNth_castSucc_snoc_of_lt (n : ℕ) (op : α → α → α) (g : Fin (n + 1) → α) (a : α)
    (j : Fin (n + 1)) (hj : (j : ℕ) < n) :
    Fin.contractNth (Fin.castSucc j) op (Fin.snoc g a)
      = Fin.snoc (Fin.contractNth j op g) a := by
  funext k
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · -- k = last n
    rw [Fin.contractNth_apply_of_gt _ op _ _
        (by rw [Fin.val_castSucc, Fin.val_last]; exact hj),
      Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · -- k = castSucc k', k' : Fin n
    rw [Fin.snoc_castSucc]
    rcases lt_trichotomy (k' : ℕ) (j : ℕ) with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ op _ _
          (by rw [Fin.val_castSucc, Fin.val_castSucc]; exact h),
        Fin.contractNth_apply_of_lt _ op _ _ h]
      rw [Fin.snoc_castSucc]
    · rw [Fin.contractNth_apply_of_eq _ op _ _
          (by rw [Fin.val_castSucc, Fin.val_castSucc]; exact h),
        Fin.contractNth_apply_of_eq _ op _ _ h]
      congr 1
      · rw [Fin.snoc_castSucc]
      · rw [show (Fin.castSucc k').succ = Fin.castSucc k'.succ from rfl, Fin.snoc_castSucc]
    · rw [Fin.contractNth_apply_of_gt _ op _ _
          (by rw [Fin.val_castSucc, Fin.val_castSucc]; exact h),
        Fin.contractNth_apply_of_gt _ op _ _ h]
      rw [show (Fin.castSucc k').succ = Fin.castSucc k'.succ from rfl, Fin.snoc_castSucc]

theorem contractNth_castSucc_last_snoc (n : ℕ) (op : α → α → α) (g : Fin (n + 1) → α) (a : α) :
    Fin.contractNth (Fin.castSucc (Fin.last n)) op (Fin.snoc g a)
      = Fin.snoc (Fin.init g) (op (g (Fin.last n)) a) := by
  funext k
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · rw [Fin.snoc_last,
      Fin.contractNth_apply_of_eq _ op _ (Fin.last n) (by rw [Fin.val_castSucc]),
      Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.init_def,
      Fin.contractNth_apply_of_lt _ op _ _
        (by simp only [Fin.val_castSucc, Fin.val_last]; exact k'.isLt),
      Fin.snoc_castSucc]

theorem contractNth_last_self (n : ℕ) (op : α → α → α) (g : Fin (n + 1) → α) :
    Fin.contractNth (Fin.last n) op g = Fin.init g := by
  funext k
  rw [Fin.init_def,
    Fin.contractNth_apply_of_lt _ op _ _ (by rw [Fin.val_last]; exact k.isLt)]

end FinHelpers

-- Long proof (46 lines), the three questions: (1) necessary? Yes: the capped differential is
-- expanded through `inhomogeneousCochains.d` at the `snoc`-extended tuple, separating the leading
-- term `P`, the inner faces `Q` and the last face, each by an index identity (`hlead`, `htail`,
-- `hQeq`). (2) lemma to extract? The index identities are specific to `Fin.snoc v (g 0)`. (3)
-- suboptimal or circular? No.
omit [Finite G] in
theorem capDiff_expand (B : Rep k G) (m : ℕ)
    (y : (Fin (m + 3) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0)
    (g : Fin (0 + 1) → G) (v : Fin (m + 3) → G) :
    (inhomogeneousCochains.d B (m + 2)).hom (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0))) v
      = (-1 : k) ^ (m + 3) • y v
        + (-1 : k) ^ (m + 4) • y (Fin.snoc (Fin.init v) (v (Fin.last (m + 2)) * g 0))
        + (-1 : k) ^ (m + 3) • y (Fin.snoc (Fin.init v) (g 0)) := by
  -- Common abbreviations (P = leading, Q = interior face sum).
  set P : B := B.ρ (v 0) (y (Fin.snoc (fun i => v i.succ) (g 0))) with hP
  set Q : B := ∑ i : Fin (m + 2), (-1 : k) ^ ((i : ℕ) + 1) •
      y (Fin.snoc (Fin.contractNth (Fin.castSucc i) (· * ·) v) (g 0)) with hQ
  -- LHS expansion.
  have hLHS : (inhomogeneousCochains.d B (m + 2)).hom
        (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0))) v
      = P + Q + (-1 : k) ^ (m + 3) • y (Fin.snoc (Fin.init v) (g 0)) := by
    rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_castSucc, Fin.val_last,
      contractNth_last_self]
    simp only [Fin.val_castSucc]
    rw [← hP, ← hQ, ← add_assoc]
  -- Cocycle relation `hy` at `snoc v (g 0)`.
  have h := congrFun hy (Fin.snoc v (g 0))
  simp only [inhomogeneousCochains.d_hom_apply] at h
  -- Rewrite the leading term and split the length-`(m+4)` sum.
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  -- last face (j = last (m+3)) : contractNth last (snoc v g0) = v
  rw [Fin.val_last, contractNth_last_snoc] at h
  -- seam face (j = castSucc (last (m+2)))
  rw [Fin.val_castSucc, Fin.val_last, contractNth_castSucc_last_snoc] at h
  -- leading term of `h`.
  have hlead : (Fin.snoc v (g 0) : Fin (m + 4) → G) 0 = v 0 := by
    rw [show (0 : Fin (m + 4)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
  have htail : (fun i : Fin (m + 3) => (Fin.snoc v (g 0) : Fin (m + 4) → G) i.succ)
      = Fin.snoc (fun i : Fin (m + 2) => v i.succ) (g 0) := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    · rw [show (Fin.castSucc i').succ = Fin.castSucc i'.succ from rfl, Fin.snoc_castSucc,
        Fin.snoc_castSucc]
  rw [hlead, htail] at h
  rw [Pi.zero_apply] at h
  -- fold the leading term into `P`.
  rw [← hP] at h
  -- fold the interior face sum into `Q`.
  have hQeq : (∑ i : Fin (m + 2), (-1 : k) ^ ((↑(i.castSucc.castSucc) : ℕ) + 1) •
      y (Fin.contractNth (i.castSucc.castSucc) (· * ·) (Fin.snoc v (g 0)))) = Q := by
    rw [hQ]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.val_castSucc, Fin.val_castSucc,
      contractNth_castSucc_snoc_of_lt _ (· * ·) v (g 0) (Fin.castSucc i)
        (by simp only [Fin.val_castSucc]; exact i.isLt)]
  rw [hQeq] at h
  rw [hLHS]
  linear_combination (norm := module) h

-- Long proof (43 lines), the three questions: (1) necessary? Yes: general-`q` twin of
-- `Psi_append_partialProd_snoc` (leading coordinate `hlead`, ratio coordinates `harg`). (2) lemma
-- to extract? See the twin. (3) suboptimal or circular? No.
omit [Finite G] in
/-- **General-`q` RHS `Psi`-elimination on the `Fin (q+2)` `partialProd` block**
(`profinite-cup-1-1-1-1-3-2-3-4-1-2-1-1-3`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`).

The general-`q` analogue of `Psi_append_partialProd_snoc` (:7716): applying the
homogeneous framing `Psi B ((m+1)+(q+1)) y` to the `Fin.append`ed tuple whose
first block is `fun i => w i.rev` (`Fin (m+1)`) and whose second block is
`Fin.partialProd g` (`Fin (q+2)`, `g : Fin (q+1) → G`) extracts the leading
twist `B.ρ (w (last m))` and rewrites the inner ratio tuple, which crosses the
block boundary at index `m`, into the explicit raw-`y` coordinates:

* the internal `w`-ratios for `j : Fin m`,
* the boundary coordinate `(w 0)⁻¹` (from `(w 0)⁻¹ * partialProd g 0 = (w 0)⁻¹`),
  packaged with the internal ratios as a single `Fin.snoc` of length `m+1`,
* the `q+1` `partialProd`-difference coordinates
  `(partialProd g s.castSucc)⁻¹ * partialProd g s.succ = g s` (`s : Fin (q+1)`),
  which telescope to `g` itself and form the `Fin (q+1)` second `Fin.append` block.

At `q = 0` (`m := m+1`) the second `Fin.append` block is `g : Fin 1` and the
first block is `Fin.snoc _ ((w 0)⁻¹)`, reproducing the double-`snoc` of the
boundary (`Fin 2`) case. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0): PP RHS Psi-elim, Fin (q+2)
-- block
theorem Psi_append_partialProd_snoc_qgen (B : Rep k G) (m q : ℕ)
    (y : (Fin ((m + 1) + (q + 1)) → G) → B) (w : Fin (m + 1) → G) (g : Fin (q + 1) → G) :
    Psi B ((m + 1) + (q + 1)) y
        (@Fin.append (m + 1) (q + 2) G (fun i => w i.rev) (Fin.partialProd g))
      = B.ρ (w (Fin.last m))
          (y (Fin.append
                (Fin.snoc
                  (fun j : Fin m => (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
                  ((w 0)⁻¹))
                g)) := by
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
  -- Leading twist: `append … 0 = w (last m)`.
  have hlead : (@Fin.append (m + 1) (q + 2) G (fun i => w i.rev) (Fin.partialProd g)) 0
      = w (Fin.last m) := by
    have h0 : (0 : Fin ((m + 1) + (q + 2))) = Fin.castAdd (q + 2) (0 : Fin (m + 1)) := by
      ext; simp
    rw [h0, Fin.append_left, Fin.rev_zero]
  -- Inner ratio tuple.
  have harg : (fun i : Fin ((m + 1) + (q + 1)) =>
        ((@Fin.append (m + 1) (q + 2) G (fun i => w i.rev) (Fin.partialProd g)) i.castSucc)⁻¹ *
          (@Fin.append (m + 1) (q + 2) G (fun i => w i.rev) (Fin.partialProd g)) i.succ)
      = Fin.append
          (Fin.snoc
            (fun j : Fin m => (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
            ((w 0)⁻¹))
          g := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · -- i = castAdd (q+1) j, j : Fin (m+1): first (w) block
      rw [Fin.append_left]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · -- j = last m: boundary coordinate `(w 0)⁻¹`.
        have hc : (Fin.castAdd (q + 1) (Fin.last m)).castSucc
            = Fin.castAdd (q + 2) (Fin.last m) := by ext; simp
        have hs : (Fin.castAdd (q + 1) (Fin.last m)).succ
            = Fin.natAdd (m + 1) (0 : Fin (q + 2)) := by ext; simp
        rw [hc, hs, Fin.append_left, Fin.append_right, Fin.rev_last,
          Fin.partialProd_zero, mul_one, Fin.snoc_last]
      · -- j = castSucc j': internal `w`-ratio.
        have hc : (Fin.castAdd (q + 1) (Fin.castSucc j')).castSucc
            = Fin.castAdd (q + 2) (Fin.castSucc j') := by ext; simp
        have hs : (Fin.castAdd (q + 1) (Fin.castSucc j')).succ
            = Fin.castAdd (q + 2) (Fin.succ j') := by ext; simp [Fin.val_succ]
        rw [hc, hs, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
    · -- i = natAdd (m+1) j, j : Fin (q+1): `partialProd g` block
      rw [Fin.append_right]
      have hc : (Fin.natAdd (m + 1) j).castSucc
          = Fin.natAdd (m + 1) (Fin.castSucc j) := by ext; simp
      have hs : (Fin.natAdd (m + 1) j).succ
          = Fin.natAdd (m + 1) (Fin.succ j) := by ext; simp [Fin.val_succ]; omega
      rw [hc, hs, Fin.append_right, Fin.append_right, Fin.partialProd_succ,
        inv_mul_cancel_left]
  rw [hlead, harg]

omit [Finite G] in
/-- **General-`q` recognition of the raw-`y` `removeNth` face as a reversed `Psi`
of the capped cochain** (general-`q` analogue of
`tateNegCupCochain_rawFace_eq_Psi_snoc`, child
`profinite-cup-1-1-1-1-3-2-3-4-1-2-1-1-4`).

Same content as the `q = 0` helper but with the cap folding in the whole
`Fin.partialProd g` tail via `Fin.append u g` (instead of a single `Fin.snoc u
(g 0)`), and the seam length reduced by one (`w : Fin (m + 1) -> G`).  With
`W := snoc (w rev) 1 : Fin (m+2) -> G` one has `W 0 = w (last m)` and the
`Fin (m+1)` inhomogeneous ratios of `W` are `snoc (reversed w-ratios over Fin m)
((w 0)inv)`; the cap `fun u => y (append u g)` is carried opaquely. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): general-q raw-y face = reversed Psi of cap
theorem tateNegCupCochain_rawFace_eq_Psi_snoc_qgen (B : Rep k G) (m q : ℕ)
    (y : (Fin ((m + 1) + (q + 1)) → G) → B) (g : Fin (q + 1) → G) (w : Fin (m + 1) → G) :
    B.ρ (w (Fin.last m))
        (y (Fin.append
              (Fin.snoc
                (fun j : Fin m => (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
                ((w 0)⁻¹))
              g))
      = Psi B (m + 1) (fun u => y (Fin.append u g))
          (Fin.snoc (fun i : Fin (m + 1) => w i.rev) (1 : G)) := by
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
  set W : Fin (m + 2) → G := Fin.snoc (fun i : Fin (m + 1) => w i.rev) (1 : G) with hW
  have h0 : W 0 = w (Fin.last m) := by
    have : (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) := by ext; simp
    rw [hW, this, Fin.snoc_castSucc, Fin.rev_zero]
  have hratio : (fun i : Fin (m + 1) => (W i.castSucc)⁻¹ * W i.succ)
      = Fin.snoc
          (fun j : Fin m =>
            (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
          ((w 0)⁻¹) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hcW : W ((Fin.last m).castSucc) = w 0 := by
        rw [hW, Fin.snoc_castSucc, Fin.rev_last]
      have hsW : W ((Fin.last m).succ) = 1 := by
        have : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
        rw [hW, this, Fin.snoc_last]
      rw [hcW, hsW, Fin.snoc_last, mul_one]
    · have hcW : W ((Fin.castSucc j).castSucc) = w (Fin.castSucc j).rev := by
        rw [hW, Fin.snoc_castSucc]
      have hsW : W ((Fin.castSucc j).succ) = w (Fin.succ j).rev := by
        have : (Fin.castSucc j).succ = Fin.castSucc (Fin.succ j) := by
          ext; simp [Fin.val_succ]
        rw [hW, this, Fin.snoc_castSucc]
      rw [Fin.snoc_castSucc, hcW, hsW]
  rw [h0, hratio]

omit [Finite G] in
/-- **General-`q` standalone `y`-only collapse of the RHS inner alternating
`removeNth` raw-`y` `p`-face sum to the capped-cochain differential**
(general-`q` analogue of `negDegSeamBoundaryDescent_rawFaceSum_collapse`, child
`profinite-cup-1-1-1-1-3-2-3-4-1-2-1-1-4`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p <= -2`, boundary `i + N = 0`).

The section-independent `y`-only collapse of the inner alternating `removeNth`
`p`-face sum into the closed two-`Psi` capped-cochain differential form.  Unlike
the `q = 0` case (single `Fin.snoc`, cap `fun u => y (snoc u (g 0))`), at general
`q` the cap folds in the whole `Fin.partialProd g` tail (`q + 1` extra coordinates
via `Fin.append u g`), so the capped cochain is `fun u => y (Fin.append u g)` and
the differential is `inhomogeneousCochains.d B (m+1)` of that cap.  Same route as
`q = 0`: reversal-of-`removeNth` (`hrev`), recognise each raw-`y` face as a
reversed `Psi` of the cap (`tateNegCupCochain_rawFace_eq_Psi_snoc_qgen`), reindex
the `p`-sum by `Fin.rev`, factor the reversed signs, split off the boundary face
via `homogD_snoc_interiorSplit`, and apply the chain-map identity `Psi_d`.  Pure
identity, no `hx`, no `hy`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): general-q y-only face collapse to Psi(d cap)
theorem negDegSeamBoundaryDescent_rawFaceSum_collapse_qgen (B : Rep k G) (m q : ℕ)
    (y : (Fin ((m + 1) + (q + 1)) → G) → B)
    (s : Fin (m + 2) → G) (g : Fin (q + 1) → G) :
    (∑ p : Fin (m + 2), (-1 : k) ^ (p : ℕ) •
        B.ρ ((Fin.removeNth p s) (Fin.last m))
          (y (Fin.append
              (Fin.snoc
                (fun j : Fin m =>
                  ((Fin.removeNth p s) (Fin.castSucc j).rev)⁻¹ *
                    (Fin.removeNth p s) (Fin.succ j).rev)
                (((Fin.removeNth p s) 0)⁻¹))
              g)))
      = (-1 : k) ^ (m + 1) •
          (Psi B (m + 2)
              ((inhomogeneousCochains.d B (m + 1)).hom
                (fun u : Fin (m + 1) → G => y (Fin.append u g)))
              (Fin.snoc (fun i : Fin (m + 2) => s i.rev) (1 : G))
            - (-1 : k) ^ (m + 2) •
                Psi B (m + 1) (fun u : Fin (m + 1) → G => y (Fin.append u g))
                  (fun i : Fin (m + 2) => s i.rev)) := by
  set sr : Fin (m + 2) → G := fun i => s i.rev with hsr
  have hrev : ∀ p : Fin (m + 2),
      (fun i : Fin (m + 1) => (Fin.removeNth p s) i.rev) = Fin.removeNth p.rev sr := by
    intro p; funext i
    simp only [hsr, Fin.removeNth_apply, Fin.succAbove_rev_right]
  have hstep1 :
      (∑ p : Fin (m + 2), (-1 : k) ^ (p : ℕ) •
          B.ρ ((Fin.removeNth p s) (Fin.last m))
            (y (Fin.append
                (Fin.snoc
                  (fun j : Fin m =>
                    ((Fin.removeNth p s) (Fin.castSucc j).rev)⁻¹ *
                      (Fin.removeNth p s) (Fin.succ j).rev)
                  (((Fin.removeNth p s) 0)⁻¹))
                g)))
        = ∑ p : Fin (m + 2), (-1 : k) ^ (p : ℕ) •
            Psi B (m + 1) (fun u : Fin (m + 1) → G => y (Fin.append u g))
              (Fin.snoc (Fin.removeNth p.rev sr) (1 : G)) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [tateNegCupCochain_rawFace_eq_Psi_snoc_qgen B m q y g (Fin.removeNth p s), hrev p]
  rw [hstep1]
  rw [← Equiv.sum_comp Fin.revPerm
        (fun p : Fin (m + 2) => (-1 : k) ^ (p : ℕ) •
          Psi B (m + 1) (fun u : Fin (m + 1) → G => y (Fin.append u g))
            (Fin.snoc (Fin.removeNth p.rev sr) (1 : G)))]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hsign : ∀ p : Fin (m + 2),
      (-1 : k) ^ ((p.rev : Fin (m + 2)) : ℕ) = (-1 : k) ^ (m + 1) * (-1 : k) ^ (p : ℕ) :=
    fun p => neg_one_pow_val_rev (m + 1) p
  rw [Finset.sum_congr rfl (fun p _ => by rw [hsign p, mul_smul]), ← Finset.smul_sum]
  rw [homogD_snoc_interiorSplit B (m + 1)
      (Psi B (m + 1) (fun u : Fin (m + 1) → G => y (Fin.append u g))) sr]
  have hPsid := LinearMap.congr_fun (Psi_d B (m + 1))
    (fun u : Fin (m + 1) → G => y (Fin.append u g))
  simp only [LinearMap.comp_apply] at hPsid
  rw [← hPsid]

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
-- Long proof (48 lines), the three questions: (1) necessary? Yes: the two raw `y`-faces are
-- rewritten as `Psi` values at the reversed tuple `sr` and its ratios (`hsr0`, `hvv`, `hvv'`,
-- `hPsi1`, `hPsi2`), then matched with the alternating face sum through the cocycle relation `hy`
-- and two sign identities. (2) lemma to extract? Its base twin
-- `kernelι_PP_hyFaceMatch_fibre_rawFaces_base` repeats the steps in `Fin 2`; a common statement
-- would need the general lemma at `m = -1`, which `m + 2` cannot express. (3) suboptimal or
-- circular? No.
set_option linter.unusedDecidableInType false in
omit [Finite G] in
/-- **`hy`-face-matching fibre residual (raw-`y` faces), `t ≠ 1` branch**
(`profinite-cup-seamdescent-redesign-2-1-1-1-1-1-1-2-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`,
`n = m + 2 ≥ 2`).

The pure `y`-side combinatorial core isolated from the `t ≠ 1` branch of
`kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS`, after the `φ.hom`,
`x`, tensor and outer double-sum bookkeeping has been stripped away fibrewise
(machine-checked in the caller via `Finset.sum_sub_distrib`, `Finset.sum_congr`,
`map_sub`, `TensorProduct.tmul_sub`) and the RHS `Psi`-differential `W`-form has
been re-expressed as the alternating `removeNth` raw-`y` `p`-face sum through
`negDegSeamBoundaryDescent_rawFaceSum_collapse` (a pure identity, no `hy`).  What
remains is the genuine `hy` usage: the two-face raw-`y` difference (last
coordinate `t⁻¹ * g 0` vs `t⁻¹ * 1`), with the leading `B.ρ (τ (last (m+1)))`
twist, equals the alternating sum of the `(m+3)` raw-`y` faces of the capped
differential — precisely the degree-`(((m+2)+1)+0)` cocycle relation `hy` on `y`.
C2-VERIFIED TRUE section-freely (`ROUTE2-CANON-PASS.py`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=m+2): hy raw-face
-- collapse, t≠1
theorem kernelι_PP_hyFaceMatch_fibre_rawFaces (B : Rep k G) [DecidableEq G] (m : ℕ)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0)
    (g : Fin (0 + 1) → G) (t : G) (τ : Fin (m + 2) → G) :
    (B.ρ (τ (Fin.last (m + 1))))
        (y (Fin.snoc
            (fun j : Fin (m + 2) =>
              ((Fin.cons t τ : Fin (m + 2 + 1) → G) (Fin.castSucc j).rev)⁻¹ *
                (Fin.cons t τ : Fin (m + 2 + 1) → G) (Fin.succ j).rev)
            (t⁻¹ * g 0)))
      - (B.ρ (τ (Fin.last (m + 1))))
        (y (Fin.snoc
            (fun j : Fin (m + 2) =>
              ((Fin.cons t τ : Fin (m + 2 + 1) → G) (Fin.castSucc j).rev)⁻¹ *
                (Fin.cons t τ : Fin (m + 2 + 1) → G) (Fin.succ j).rev)
            (t⁻¹ * (1 : G))))
      = ∑ p : Fin (m + 3), (-1 : k) ^ (p : ℕ) •
          (B.ρ ((Fin.removeNth p (Fin.cons t τ : Fin (m + 2 + 1) → G)) (Fin.last (m + 1))))
            (y (Fin.snoc
                (Fin.snoc
                  (fun j : Fin (m + 1) =>
                    ((Fin.removeNth p (Fin.cons t τ : Fin (m + 2 + 1) → G))
                      (Fin.castSucc j).rev)⁻¹ *
                      (Fin.removeNth p (Fin.cons t τ : Fin (m + 2 + 1) → G)) (Fin.succ j).rev)
                  (((Fin.removeNth p (Fin.cons t τ : Fin (m + 2 + 1) → G)) 0)⁻¹))
                (g 0))) := by
  rw [negDegSeamBoundaryDescent_rawFaceSum_collapse B m y (Fin.cons t τ) g]
  set sr : Fin (m + 3) → G := fun i => (Fin.cons t τ : Fin (m + 2 + 1) → G) i.rev with hsr
  set ratios : Fin (m + 2) → G :=
    fun j => ((Fin.cons t τ : Fin (m + 2 + 1) → G) (Fin.castSucc j).rev)⁻¹ *
      (Fin.cons t τ : Fin (m + 2 + 1) → G) (Fin.succ j).rev with hratios
  -- twist coordinates
  have hsr0 : sr 0 = τ (Fin.last (m + 1)) := by
    rw [hsr]
    change (Fin.cons t τ : Fin (m + 2 + 1) → G) ((0 : Fin (m + 3)).rev) = _
    rw [Fin.rev_zero, ← Fin.succ_last, Fin.cons_succ]
  have hsnoc0 : (Fin.snoc sr 1 : Fin (m + 4) → G) 0 = τ (Fin.last (m + 1)) := by
    rw [show (0 : Fin (m + 4)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc, hsr0]
  -- ratio tuples
  have hvv : (fun i : Fin (m + 3) =>
        ((Fin.snoc sr 1 : Fin (m + 4) → G) i.castSucc)⁻¹ * (Fin.snoc sr 1 : Fin (m + 4) → G) i.succ)
      = Fin.snoc ratios t⁻¹ := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
      rw [show (Fin.last (m + 2)).castSucc = Fin.castSucc (Fin.last (m + 2)) from rfl,
        Fin.snoc_castSucc, hsr]
      change ((Fin.cons t τ : Fin (m + 2 + 1) → G) ((Fin.last (m + 2)).rev))⁻¹ * 1 = t⁻¹
      rw [Fin.rev_last, Fin.cons_zero, mul_one]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  have hvv' : (fun i : Fin (m + 2) => (sr i.castSucc)⁻¹ * sr i.succ) = ratios := by
    funext i
    rw [hsr, hratios]
  -- The two `Psi` values, with the leading twist extracted and the ratio tuples resolved.
  have hPsi1 : Psi B (m + 3)
        ((inhomogeneousCochains.d B (m + 2)).hom (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0))))
        (Fin.snoc sr 1)
      = B.ρ (τ (Fin.last (m + 1)))
          ((inhomogeneousCochains.d B (m + 2)).hom (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0)))
            (Fin.snoc ratios t⁻¹)) := by
    simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsnoc0, hvv]
  have hPsi2 : Psi B (m + 2) (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0))) sr
      = B.ρ (τ (Fin.last (m + 1))) (y (Fin.snoc ratios (g 0))) := by
    simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsr0, hvv']
  rw [hPsi1, hPsi2, capDiff_expand B m y hy g (Fin.snoc ratios t⁻¹), Fin.init_snoc,
    Fin.snoc_last]
  have hA : (-1 : k) ^ (m + 2) * (-1) ^ (m + 3) = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨m + 2, by ring⟩
  have hB : (-1 : k) ^ (m + 2) * (-1) ^ (m + 4) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨m + 3, by ring⟩
  simp only [map_add, map_smul, mul_one, smul_sub, smul_add, smul_smul, hA, hB]
  module

/-- **Degree-generic per-coordinate-at-`t` canonical seam-differential `ker ν`
residual** (`profinite-cup-1-1-1-1-3-2-3-4-1-2-1-1-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p ≤ -2`).  The section-FREE canonical seam differential
`negDegSeamDiffCanon A m x τ`, evaluated at the coordinate `t`, equals the
alternating `insertNth` sum of the *difference* of the canonical lift
`negDegSeamLiftCanon` and the canonical single section `negSeamCanonSingle` —
i.e. its `ker ν` residual — because the `negSeamCanonSingle` aggregate vanishes
under the alternating `insertNth` sum via the complete-resolution cocycle
relation `hx` (`IsCompleteResolutionCocycle.insertNth_sum`).  This is the
degree-generic (`m ↦ m − 1`) analogue of the inline `hres` step used in the
`q = 0` raw-LHS `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS`.
Consumes `hx` genuinely; no added/weakened hypotheses. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2): canonical seam diff → ker ν residual at t
theorem negDegSeamDiffCanon_eq_alt_residual (A : Rep k G) [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (τ : Fin (m + 1) → G) (t : G) :
    (CFT.Foundations.negDegSeamDiffCanon A m x τ) t
      = ∑ p : Fin (m + 2), ∑ h : G, (-1 : k) ^ (p : ℕ) •
          ((CFT.Foundations.negDegSeamLiftCanon A m x (Fin.insertNth p h τ)) t
            - (CFT.Foundations.negSeamCanonSingle A
                ((x : (Fin (m + 2) → G) → A) (Fin.insertNth p h τ))) t) := by
  have : NeZero (m + 1) := ⟨m.succ_ne_zero⟩
  -- The canonical-single sum, evaluated at `t`, vanishes (via `hx`/`insertNth_sum`).
  -- `(negSeamCanonSingle A a) t = Pi.single 1 a t = if t = 1 then a else 0`.
  have key_t : (∑ p : Fin (m + 2), ∑ h : G, (-1 : k) ^ (p : ℕ) •
      (CFT.Foundations.negSeamCanonSingle A
        ((x : (Fin (m + 2) → G) → A) (Fin.insertNth p h τ))) t) = 0 := by
    simp only [CFT.Foundations.negSeamCanonSingle,
      CFT.Foundations.negSeamCanonSingleHom_apply, Pi.single_apply]
    by_cases ht : t = 1
    · simp only [ite_eq_left ht]
      exact CFT.Foundations.IsCompleteResolutionCocycle.insertNth_sum A (m + 1) x hx τ
    · simp only [ite_eq_right ht, smul_zero, Finset.sum_const_zero]
  -- Push the coordinate evaluation `(·) t` through the seam-differential double
  -- sum in `ind A`.
  have hEval : (CFT.Foundations.negDegSeamDiffCanon A m x τ) t
      = ∑ p : Fin (m + 2), ∑ h : G, (-1 : k) ^ (p : ℕ) •
          (CFT.Foundations.negDegSeamLiftCanon A m x (Fin.insertNth p h τ)) t := by
    rw [CFT.Foundations.negDegSeamDiffCanon]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rfl
  rw [hEval]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [key_t, sub_zero]

/-- **Cocycle–coboundary pairing over `removeNth` faces vanishes.**

For a complete-resolution cocycle `x` (degree `n`) and any `B`-valued face family
`w : (Fin n → G) → B`, the alternating `removeNth`-face coboundary of `w`, paired
against `x` through `φ` and summed over ALL argument tuples `s : Fin (n+1) → G`,
vanishes:

  `∑ s, φ (x s ⊗ ∑ p (-1)^p • w (removeNth p s)) = 0`.

This is the summation-by-parts / cocycle-coboundary cancellation used to discharge
the aggregate identity-face `x`-residual (child
`profinite-cup-seamdescent-redesign-2-1-1-1-1-1-1-2-1-1-2-1`).  Distributing `φ`
over the inner `p`-sum and reindexing the outer `s`-sum by `Fin.insertNth p` at
each face position (`sum_eq_sum_insertNth`, `Fin.removeNth_insertNth`) makes the
second slot fiber-constant along the inserted coordinate, so the pairing pulls the
fiber sum `∑ h, x (insertNth p h c)` out
(`pairing_sum_insertNth_of_fiber_const`); the alternating `∑ p (-1)^p` combination
is then exactly `IsCompleteResolutionCocycle.insertNth_sum A n x hx c = 0`.
Neither `hy` nor any differential appears — this is the `x`-side of the identity.
-- Long proof (49 lines), the three questions: (1) necessary? Yes: the `removeNth` analogue of
-- `tateNegCup_xBlock_vanish`: pull the face sum through `φ` (`step1`), reindex each face (`hp`),
-- and reduce to the alternating `insertNth` sum of `x` (`hzero`,
-- `IsCompleteResolutionCocycle.insertNth_sum`). (2) lemma to extract? The `removeNth`/`insertNth`
-- reindexing differs from the `succAbove`/`castAdd` one of `tateNegCup_xBlock_reindex`; the shared
-- ingredient is the Foundations cocycle identity. (3) suboptimal or circular? No.
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): removeNth x-block vanishing -/
theorem tateNegCup_removeNth_xBlock_vanish (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x)
    (w : (Fin n → G) → B) :
    (∑ s : Fin (n + 1) → G, φ.hom ((x : (Fin (n + 1) → G) → A) s ⊗ₜ[k]
        ∑ p : Fin (n + 1), (-1 : k) ^ (p : ℕ) • w (Fin.removeNth p s))) = 0 := by
  classical
  -- Step 1: distribute `φ` over the inner `p`-sum, then swap `∑ s` / `∑ p`.
  have step1 : ∀ s : Fin (n + 1) → G,
      φ.hom ((x : (Fin (n + 1) → G) → A) s ⊗ₜ[k]
          ∑ p : Fin (n + 1), (-1 : k) ^ (p : ℕ) • w (Fin.removeNth p s))
        = ∑ p : Fin (n + 1), (-1 : k) ^ (p : ℕ) •
            φ.hom ((x : (Fin (n + 1) → G) → A) s ⊗ₜ[k] w (Fin.removeNth p s)) := by
    intro s
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [TensorProduct.tmul_smul, map_smul]
  refine (Finset.sum_congr rfl (fun s _ => step1 s)).trans ?_
  rw [Finset.sum_comm]
  -- Step 2: for each face position `p`, reindex `s = insertNth p h c` and pull the
  -- fiber sum `∑ h, x (insertNth p h c)` out of the (fiber-constant) pairing.
  have hp : ∀ p : Fin (n + 1),
      (∑ s : Fin (n + 1) → G, (-1 : k) ^ (p : ℕ) •
          φ.hom ((x : (Fin (n + 1) → G) → A) s ⊗ₜ[k] w (Fin.removeNth p s)))
        = (-1 : k) ^ (p : ℕ) • ∑ c : Fin n → G,
            φ.hom ((∑ h : G, (x : (Fin (n + 1) → G) → A) (Fin.insertNth p h c))
              ⊗ₜ[k] w c) := by
    intro p
    rw [← Finset.smul_sum]
    congr 1
    rw [CFT.Cup.sum_eq_sum_insertNth n p
      (fun s => φ.hom ((x : (Fin (n + 1) → G) → A) s ⊗ₜ[k] w (Fin.removeNth p s)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    exact pairing_sum_insertNth_of_fiber_const A B C φ
      (x : (Fin (n + 1) → G) → A) (fun s => w (Fin.removeNth p s)) p c (w c)
      (fun h => by rw [Fin.removeNth_insertNth])
  refine (Finset.sum_congr rfl (fun p _ => hp p)).trans ?_
  -- Step 3: swap `∑ p` / `∑ c`, then reduce the alternating fiber sum to `hx`.
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  have hpull : ∀ p : Fin (n + 1),
      (-1 : k) ^ (p : ℕ) • φ.hom ((∑ h : G,
          (x : (Fin (n + 1) → G) → A) (Fin.insertNth p h c)) ⊗ₜ[k] w c)
        = φ.hom (((-1 : k) ^ (p : ℕ) • ∑ h : G,
            (x : (Fin (n + 1) → G) → A) (Fin.insertNth p h c)) ⊗ₜ[k] w c) := by
    intro p; rw [← map_smul, TensorProduct.smul_tmul']
  refine (Finset.sum_congr rfl (fun p _ => hpull p)).trans ?_
  rw [← map_sum, ← TensorProduct.sum_tmul]
  have hzero : (∑ p : Fin (n + 1), (-1 : k) ^ (p : ℕ) • ∑ h : G,
      (x : (Fin (n + 1) → G) → A) (Fin.insertNth p h c)) = 0 := by
    simp_rw [Finset.smul_sum]
    exact CFT.Foundations.IsCompleteResolutionCocycle.insertNth_sum A n x hx c
  rw [hzero, TensorProduct.zero_tmul, map_zero]

/-- **`Fin.cons`-split form of `tateNegCup_removeNth_xBlock_vanish`.**

The same cocycle–coboundary pairing vanishing, but with the outer `s`-sum already
split by `Fin.consEquiv` into a seam-head sum `∑ s0 : G` and a fibre sum
`∑ τ : Fin n → G` (`s = Fin.cons s0 τ`).  This is the shape produced by the
identity-face correction in `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS`
(child `profinite-cup-seamdescent-redesign-2-1-1-1-1-1-1-2-1-1-2-1`); the proof
just reindexes back to the single `s`-sum and applies
`tateNegCup_removeNth_xBlock_vanish`.
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): removeNth x-block vanishing (cons
split) -/
theorem tateNegCup_removeNth_xBlock_vanish_cons (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x)
    (w : (Fin n → G) → B) :
    (∑ s0 : G, ∑ τ : Fin n → G,
        φ.hom ((x : (Fin (n + 1) → G) → A) (Fin.cons s0 τ) ⊗ₜ[k]
          ∑ p : Fin (n + 1), (-1 : k) ^ (p : ℕ) •
            w (Fin.removeNth p (Fin.cons s0 τ : Fin (n + 1) → G)))) = 0 := by
  rw [← tateNegCup_removeNth_xBlock_vanish A B C φ n x hx w,
    ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => G))
      (fun s : Fin (n + 1) → G => φ.hom ((x : (Fin (n + 1) → G) → A) s ⊗ₜ[k]
        ∑ p : Fin (n + 1), (-1 : k) ^ (p : ℕ) • w (Fin.removeNth p s))),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]

/-- STEP 1 of `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS` (extracted, rule 7):
the canonical seam differential evaluated at a coordinate `t` is its section-free `ker ν`
residual — the canonical-single pieces cancel under the alternating `insertNth` sum by the
complete-resolution cocycle relation `hx`. -/
private theorem negDegSeamDiffCanon_apply_residual (A : Rep k G) [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x) (t : G)
    (τ : Fin (m + 2) → G) :
    (CFT.Foundations.negDegSeamDiffCanon A (m + 1) x τ) t
      = ∑ p : Fin (m + 3), ∑ h : G, (-1 : k) ^ (p : ℕ) •
          ((CFT.Foundations.negDegSeamLiftCanon A (m + 1) x (Fin.insertNth p h τ)) t
            - (CFT.Foundations.negSeamCanonSingle A
                ((x : (Fin ((m + 2) + 1) → G) → A) (Fin.insertNth p h τ))) t) := by
  -- The canonical-single sum, evaluated at `t`, vanishes (via `hx`/`insertNth_sum`).
  -- `(negSeamCanonSingle A a) t = Pi.single 1 a t = if t = 1 then a else 0`.
  have key_t : (∑ p : Fin (m + 3), ∑ h : G, (-1 : k) ^ (p : ℕ) •
      (CFT.Foundations.negSeamCanonSingle A
        ((x : (Fin ((m + 2) + 1) → G) → A) (Fin.insertNth p h τ))) t) = 0 := by
    simp only [CFT.Foundations.negSeamCanonSingle,
      CFT.Foundations.negSeamCanonSingleHom_apply, Pi.single_apply]
    by_cases ht : t = 1
    · simp only [ite_eq_left ht]
      exact CFT.Foundations.IsCompleteResolutionCocycle.insertNth_sum A (m + 2) x hx τ
    · simp only [ite_eq_right ht, smul_zero, Finset.sum_const_zero]
  -- Push the coordinate evaluation `(·) t` through the seam-differential double
  -- sum in `ind A` (as in `kernelι_shiftDown_tateNegOneCupCochain_apply`).
  have hEval : (CFT.Foundations.negDegSeamDiffCanon A (m + 1) x τ) t
      = ∑ p : Fin (m + 3), ∑ h : G, (-1 : k) ^ (p : ℕ) •
          (CFT.Foundations.negDegSeamLiftCanon A (m + 1) x (Fin.insertNth p h τ)) t := by
    rw [CFT.Foundations.negDegSeamDiffCanon]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rfl
  rw [hEval]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [key_t, sub_zero]

omit [Finite G] in
/-- STEP 3 of `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS` (extracted, rule 7):
eliminate the homogeneous framing `Psi` on the `Fin.partialProd g` block
(`Psi_append_partialProd_snoc`) and collapse the alternating `removeNth` raw-`y` face sum
(`negDegSeamBoundaryDescent_rawFaceSum_collapse`). -/
private theorem psi_removeNth_faceSum_partialProd (B : Rep k G) (m : ℕ)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B) (g : Fin (0 + 1) → G) (s : Fin (m + 3) → G) :
    (∑ p : Fin (m + 3), (-1 : k) ^ (p : ℕ) •
        Psi B (m + 3) y
          (@Fin.append (m + 2) 2 G (fun i => (Fin.removeNth p s) i.rev)
            (Fin.partialProd g)))
      = (-1 : k) ^ (m + 2) •
          (Psi B (m + 3)
              ((inhomogeneousCochains.d B (m + 2)).hom
                (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0))))
              (Fin.snoc (fun i : Fin (m + 3) => s i.rev) (1 : G))
            - (-1 : k) ^ (m + 3) •
                Psi B (m + 2) (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0)))
                  (fun i : Fin (m + 3) => s i.rev)) := by
  rw [show (∑ p : Fin (m + 3), (-1 : k) ^ (p : ℕ) •
        Psi B (m + 3) y
          (@Fin.append (m + 2) 2 G (fun i => (Fin.removeNth p s) i.rev)
            (Fin.partialProd g)))
      = (∑ p : Fin (m + 3), (-1 : k) ^ (p : ℕ) •
          B.ρ ((Fin.removeNth p s) (Fin.last (m + 1)))
            (y (Fin.snoc
                (Fin.snoc
                  (fun j : Fin (m + 1) =>
                    ((Fin.removeNth p s) (Fin.castSucc j).rev)⁻¹ *
                      (Fin.removeNth p s) (Fin.succ j).rev)
                  (((Fin.removeNth p s) 0)⁻¹))
                (g 0)))) from ?_]
  · rw [negDegSeamBoundaryDescent_rawFaceSum_collapse B m y s g]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Psi_append_partialProd_snoc B m y (Fin.removeNth p s) g]

/-- Closed indicator form of the canonical seam residual at a coordinate `t`: the induced
action (`ind_ρ_apply`) and the canonical single section (`negSeamCanonSingle = Pi.single 1`)
collapse `negDegSeamLiftCanon` / `negSeamCanonSingle` to indicators, using only the equivariance
of `x` and `(s 0)⁻¹ * t = 1 ↔ s 0 = t`.  (STEP 4 of
`kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS` and
`kernelι_PP_base_faceCollapse_rawLHS`.) -/
private theorem negDegSeamLiftCanon_sub_canonSingle_apply (A : Rep k G) [DecidableEq G] (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 2) → G)) (s : Fin (n + 2) → G) (t : G) :
    CFT.Foundations.negDegSeamLiftCanon A n x s t
        - (CFT.Foundations.negSeamCanonSingle A ((x : (Fin (n + 2) → G) → A) s)) t
      = (if s 0 = t then ((x : (Fin (n + 2) → G) → A) s) else 0)
          - (if t = (1 : G) then ((x : (Fin (n + 2) → G) → A) s) else 0) := by
  congr 1
  · rw [CFT.Foundations.negDegSeamLiftCanon, ind_ρ_apply,
      CFT.Foundations.negSeamCanonSingle,
      CFT.Foundations.negSeamCanonSingleHom_apply, Pi.single_apply]
    by_cases h : (s 0)⁻¹ * t = 1
    · rw [ite_eq_left h, ite_eq_left ((inv_mul_eq_one (a := s 0) (b := t)).mp h),
        show (x : (Fin (n + 2) → G) → A) ((s 0)⁻¹ • s)
            = A.ρ (s 0)⁻¹ ((x : (Fin (n + 2) → G) → A) s) from x.2 (s 0)⁻¹ s,
        ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    · rw [ite_eq_right h,
        ite_eq_right (fun hc => h ((inv_mul_eq_one (a := s 0) (b := t)).mpr hc)),
        map_zero]
  · rw [CFT.Foundations.negSeamCanonSingle,
      CFT.Foundations.negSeamCanonSingleHom_apply, Pi.single_apply]

omit [Finite G] in
/-- A pairing `φ` pushed through an indicator in the first tensor factor. -/
private theorem hom_ite_tmul {A B C : Rep k G} (φ : A ⊗ B ⟶ C) (P : Prop) [Decidable P]
    (a : A) (b : B) :
    φ.hom ((if P then a else (0 : A)) ⊗ₜ[k] b) = if P then φ.hom (a ⊗ₜ[k] b) else 0 := by
  split_ifs
  · rfl
  · rw [TensorProduct.zero_tmul, map_zero]

/-- STEP 9 of `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS` (identity-face
correction vanishes): the two-`Psi` capped-differential factor is the alternating `removeNth`-face
coboundary of the homogeneous face family `c ↦ Psi B (m+3) y (append c.rev (partialProd g))`
(reverse of `Psi_append_partialProd_snoc` + `negDegSeamBoundaryDescent_rawFaceSum_collapse`), so
the `∑ s0 ∑ τ` pairing against the complete-resolution cocycle `x` vanishes by
`tateNegCup_removeNth_xBlock_vanish_cons`. -/
private theorem kernelι_PP_rawLHS_correction_eq_zero (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B) (g : Fin (0 + 1) → G) :
    (∑ s0 : G, ∑ τ : Fin (m + 2) → G,
        φ.hom ((x : (Fin ((m + 2) + 1) → G) → A) (Fin.cons s0 τ) ⊗ₜ[k]
          ((-1 : k) ^ (m + 2) •
            (Psi B (m + 3)
                ((inhomogeneousCochains.d B (m + 2)).hom
                  (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0))))
                (Fin.snoc (fun i : Fin (m + 3) => (Fin.cons s0 τ : Fin (m + 3) → G) i.rev)
                  (1 : G))
              - (-1 : k) ^ (m + 3) •
                  Psi B (m + 2) (fun u : Fin (m + 2) → G => y (Fin.snoc u (g 0)))
                    (fun i : Fin (m + 3) => (Fin.cons s0 τ : Fin (m + 3) → G) i.rev)))))
      = 0 := by
  -- `Y s` is the two-`Psi` capped-differential factor; recognise it as the
  -- alternating `removeNth`-face coboundary of the homogeneous face family
  -- `w c = Psi B (m+3) y (append c.rev (partialProd g))` (reverse of the
  -- `Psi_append_partialProd_snoc` + `negDegSeamBoundaryDescent_rawFaceSum_collapse`
  -- collapse), then reindex `∑ s0 ∑ τ` back to `∑ s` (`Fin.consEquiv`) and
  -- apply the cocycle–coboundary pairing `tateNegCup_removeNth_xBlock_vanish`.
  rw [← tateNegCup_removeNth_xBlock_vanish_cons A B C φ (m + 2) x hx
    (fun c : Fin (m + 2) → G =>
      Psi B (m + 3) y
        (@Fin.append (m + 2) 2 G (fun i => c i.rev) (Fin.partialProd g)))]
  refine Finset.sum_congr rfl (fun s0 _ => Finset.sum_congr rfl (fun τ _ => ?_))
  rw [psi_removeNth_faceSum_partialProd B m y g (Fin.cons s0 τ)]

-- Long proof (56 lines), the three questions: (1) necessary? Yes after extraction (186 → 56 lines):
-- STEPS 1–3 rewrite the RHS (`negDegSeamDiffCanon_apply_residual`,
-- `negDegSeamBoundaryDescent_rhs_collapse_PP`, `psi_removeNth_faceSum_partialProd`), STEPS 4–7 the
-- indicator algebra, STEPS 8–10 the identity-face case split. (2) lemma to extract? Done: the
-- indicator form (`negDegSeamLiftCanon_sub_canonSingle_apply`), the indicator push (`hom_ite_tmul`)
-- and the vanishing correction (`kernelι_PP_rawLHS_correction_eq_zero`) are lemmas shared with the
-- base and general-`q` twins; the stale diary prose was removed. (3) suboptimal or circular? No.
/-- **Raw-LHS (Psi-eliminated) two-face collapse to the PP (`Phi`/`Psi`) form**
(`profinite-cup-seamdescent-redesign-2-1-1-1-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`, `n = m + 2 ≥ 2`).

Genuine combinatorial residual of `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core`
after the *homogeneous framing* `Psi B (m+3) y` has been stripped off the two
`negDegSeamNaiveLift` faces on the LHS (machine-checked inside the caller via the
`Fin 1`-append `Fin.append_right_eq_snoc` `hPsi` computation, identical to the
retired raw-`y` core's Psi-elimination but now toward the CORRECT PP RHS).  On the
LHS the two `Fin 1` faces `![g 0]` / `![1]` have become raw-`y` values in explicit
ratio coordinates that agree in every coordinate *except the last* (`t⁻¹ * g 0`
vs `t⁻¹ * 1`), with the leading `B.ρ (τ' (last (m+1)))` twist factored out; the
RHS is the τ-summed PP `W`-form against the homogeneous cochain `Psi B (m+3) y`
on the `Fin.partialProd g` block.  The residual identity collapses — through the
`(((m+2)+1)+0)`-cocycle relation `hy` on `y` and the complete-resolution cocycle
relation `hx` on `x` (inside `negDegSeamDiff`, via `negDegSeamDiff_eq_alt_residual`
+ the boundary reindexing analogue of `negDegSeamBoundaryDescent_rhs_collapse`) —
to the PP `W`-form.  C2-VERIFIED TRUE (`ROUTE2-C2-PROBE.py` PP-ROUTE GATE (ii)). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=m+2): raw-LHS PP collapse
theorem kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0)
    (g : Fin (0 + 1) → G) (t : G) :
    (∑ τ' : Fin (m + 2) → G,
        (φ.hom ((x : (Fin ((m + 2) + 1) → G) → A) (Fin.cons t τ') ⊗ₜ[k]
              B.ρ (τ' (Fin.last (m + 1)))
                (y (Fin.snoc
                    (fun j : Fin (m + 2) =>
                      ((Fin.cons t τ' : Fin (m + 2 + 1) → G) (Fin.castSucc j).rev)⁻¹ *
                        (Fin.cons t τ' : Fin (m + 2 + 1) → G) (Fin.succ j).rev)
                    (t⁻¹ * g 0))))
          - φ.hom ((x : (Fin ((m + 2) + 1) → G) → A) (Fin.cons t τ') ⊗ₜ[k]
              B.ρ (τ' (Fin.last (m + 1)))
                (y (Fin.snoc
                    (fun j : Fin (m + 2) =>
                      ((Fin.cons t τ' : Fin (m + 2 + 1) → G) (Fin.castSucc j).rev)⁻¹ *
                        (Fin.cons t τ' : Fin (m + 2 + 1) → G) (Fin.succ j).rev)
                    (t⁻¹ * (1 : G)))))))
      = ∑ τ : Fin (m + 2) → G,
          φ.hom
            ((CFT.Foundations.negDegSeamDiffCanon A (m + 1) x τ) t
              ⊗ₜ[k] Psi B (m + 3) y
                (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (Fin.partialProd g))) := by
  have : NeZero (m + 2) := ⟨(m + 1).succ_ne_zero⟩
  -- STEP 1 (RHS).  The seam differential at `t` in its section-free canonical `ker ν`
  -- residual form (`hx` via `IsCompleteResolutionCocycle.insertNth_sum`).
  have hres := negDegSeamDiffCanon_apply_residual A m x hx t
  simp only [hres]
  -- STEP 2 (RHS).  Reindex the residual double sum to a single `s`-sum paired against the
  -- alternating `removeNth` `Psi`-face sum.
  rw [negDegSeamBoundaryDescent_rhs_collapse_PP A B C φ m x y g t]
  -- STEP 3 (RHS).  Strip the framing `Psi` off the `Fin.partialProd g` block and collapse the
  -- `p`-face sum to the closed two-`Psi` capped differential.
  have hface := psi_removeNth_faceSum_partialProd B m y g
  simp only [hface]
  -- STEP 4 (x-side).  The canonical residual at `t` in closed indicator form.
  have hxres : ∀ s : Fin (m + 3) → G,
      (CFT.Foundations.negDegSeamLiftCanon A (m + 1) x s t
          - (CFT.Foundations.negSeamCanonSingle A
              ((x : (Fin ((m + 2) + 1) → G) → A) s)) t)
        = (if s 0 = t then ((x : (Fin ((m + 2) + 1) → G) → A) s) else 0)
            - (if t = (1 : G) then ((x : (Fin ((m + 2) + 1) → G) → A) s) else 0) :=
    fun s => negDegSeamLiftCanon_sub_canonSingle_apply A (m + 1) x s t
  simp only [hxres]
  -- STEP 5 (x-side).  Reindex the `s`-sum by `Fin.consEquiv` (`s = Fin.cons s0 τ`), so that
  -- the seam-head indicator reads `s0 = t`.
  conv_rhs =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 3) => G)),
      Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero]
  -- STEP 6.  Push `φ.hom` through the indicator difference and split the double sum into
  -- the seam-head term (`if s0 = t`) and the identity-face term (`if t = 1`).
  simp only [TensorProduct.sub_tmul, map_sub, hom_ite_tmul φ, Finset.sum_sub_distrib]
  -- STEP 7.  Collapse the seam-head `∑ s0` via `if s0 = t`.
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq']
  -- STEP 8.  The identity-face indicator `if t = 1` is `s0`/`τ`-independent: it kills the
  -- correction term (`t ≠ 1`) or exposes the full `∑ s0 ∑ τ` correction (`t = 1`).
  by_cases ht : t = 1
  · simp only [ite_eq_left ht]
    -- STEP 9.  The correction vanishes (`hx`, `kernelι_PP_rawLHS_correction_eq_zero`).
    rw [kernelι_PP_rawLHS_correction_eq_zero A B C φ m x hx y g, sub_zero,
      ← Finset.sum_sub_distrib]
    -- STEP 10.  Fibrewise, the two-face raw-`y` difference is the alternating `removeNth`
    -- `p`-face sum (`hy`, `kernelι_PP_hyFaceMatch_fibre_rawFaces`, for every `t`), which
    -- collapses to the capped differential (`negDegSeamBoundaryDescent_rawFaceSum_collapse`).
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← map_sub, ← TensorProduct.tmul_sub]
    refine congrArg
      (fun z : B => φ.hom ((x : (Fin ((m + 2) + 1) → G) → A) (Fin.cons t τ) ⊗ₜ[k] z)) ?_
    rw [kernelι_PP_hyFaceMatch_fibre_rawFaces B m y hy g t τ,
      negDegSeamBoundaryDescent_rawFaceSum_collapse B m y (Fin.cons t τ) g]
  · -- `t ≠ 1`: no correction; the same fibrewise two-lemma bridge as STEP 10.
    simp only [ite_eq_right ht, Finset.sum_const_zero, sub_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← map_sub, ← TensorProduct.tmul_sub,
      ← negDegSeamBoundaryDescent_rawFaceSum_collapse B m y (Fin.cons t τ) g,
      kernelι_PP_hyFaceMatch_fibre_rawFaces B m y hy g t τ]

-- Long proof (47 lines), the three questions: (1) necessary? Yes: the two naive-lift faces are
-- expanded and the homogeneous framing `Psi` is stripped off each `Fin 1`-append face (`hPsi`,
-- `Fin.append_right_eq_snoc`) before handing over to the raw-`LHS` core. (2) lemma to extract?
-- `hPsi` is the only closed step and is specific to these two faces. (3) suboptimal or circular?
-- No.
/-- **CORRECTED boundary `q = 0` two-face collapse to the PP (`Phi`/`Psi`) form**
(`profinite-cup-seamdescent-redesign-2-1-1-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`, `n = m + 2 ≥ 2`).

The genuine combinatorial crux of the CORRECTED boundary descent, isolated after
the `Phi (ind C) 1 / homogD (ind C) 0 / Fin.partialProd` reduction (via
`Phi_homogD` + `isHomogeneous_negDegSeamNaiveLift`) has collapsed the two `Fin 2`
faces of `homogD (ind C) 0 L` on the `partialProd`-reindexed `0 + 1` face to the
constant length-`1` tuples `![g 0]` and `![1]` — and after the `kernel.ι ∘ PP`
side has been unfolded (via `PhiPsi_q1_eq_Psi_append` +
`shiftDownPairingLeft_kernelι_apply` + `negDegSeamPullback_spec`) to the τ-summed
PP `W`-form against the homogeneous cochain `Psi B (m+3) y`.

This is the general-`n` analogue of the base-case two-face collapse inside
`kernelι_negSeamCupCochain_eq_d_targetLift0` (`d_negSeamNaiveLift0`), and the
CORRECTED replacement of the FALSE raw-`y` `d_negDegSeamTargetLift0Gen_faceCollapse_core`
(whose RHS used the inhomogeneous `y (append τ.rev g)` block and disagreed with
`∂⁰u` at the identity face — `W-form(1_G) = ±3 ≠ 0`).  The PP `W`-form (RHS below,
using the *homogeneous* cochain `Psi B (m+3) y` on the `Fin.partialProd g` block)
vanishes at the identity face and matches `∂⁰u` on the nose (C2-VERIFIED TRUE by
`tasks/sources/ROUTE2-C2-PROBE.py` PP-ROUTE GATE (ii)).

Both faces are `τ'`-sums (over `Fin (m+2) → G`, via `negDegSeamNaiveLift_apply`)
of `φ.hom (x (cons t τ') ⊗ Psi_y (append (cons t τ').rev _))`; their difference
collapses — through the `(((m+2)+1)+0)`-cocycle relation `hy` on `y` and the
complete-resolution cocycle relation `hx` on `x` (inside `negDegSeamDiff`) — to
the `τ`-summed PP `W`-form of the seam differential
`negDegSeamDiff (shiftDownShortComplex_shortExact A) (m+1) x`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=m+2): PP-form face diff
theorem kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0)
    (g : Fin (0 + 1) → G) (t : G) :
    negDegSeamNaiveLift A B C φ (m + 1) 0 (x : (Fin ((m + 2) + 1) → G) → A)
          (Psi B (((m + 2) + 1) + 0) y) (fun _ : Fin (0 + 1) => g 0) t
        - negDegSeamNaiveLift A B C φ (m + 1) 0 (x : (Fin ((m + 2) + 1) → G) → A)
          (Psi B (((m + 2) + 1) + 0) y) (fun _ : Fin (0 + 1) => (1 : G)) t
      = ∑ τ : Fin (m + 2) → G,
          φ.hom
            ((CFT.Foundations.negDegSeamDiffCanon A (m + 1) x τ) t
              ⊗ₜ[k] Psi B (m + 3) y
                (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (Fin.partialProd g))) := by
  -- **Psi-elimination (genuine lossy step).**  Expand both `negDegSeamNaiveLift`
  -- faces (`negDegSeamNaiveLift_apply`), combine into a single `τ'`-sum
  -- (`← Finset.sum_sub_distrib`), and strip the homogeneous framing `Psi B (m+3) y`
  -- off each `Fin 1`-append face via `Fin.append_right_eq_snoc` (`hPsi`, identical
  -- to the retired raw-`y` core's Psi-elimination): the leading `B.ρ (τ' (last))`
  -- twist is `σ0`-independent and the two faces differ ONLY in the last
  -- `y`-coordinate (`t⁻¹ * g 0` vs `t⁻¹ * 1`).  This discharges the homogeneous
  -- layer that distinguishes this boundary core, leaving the raw-`y` residual
  -- `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS`.
  rw [negDegSeamNaiveLift_apply, negDegSeamNaiveLift_apply, ← Finset.sum_sub_distrib]
  have hPsi : ∀ (τ' : Fin (m + 2) → G) (σ0 : G),
      (Psi B (m + 2 + 1 + 0) y)
          (Fin.append (fun i => (Fin.cons t τ' : Fin (m + 2 + 1) → G) i.rev)
            (fun _ : Fin (0 + 1) => σ0))
        = B.ρ (τ' (Fin.last (m + 1)))
            (y (Fin.snoc
                (fun j : Fin (m + 2) =>
                  ((Fin.cons t τ' : Fin (m + 2 + 1) → G) (Fin.castSucc j).rev)⁻¹ *
                    (Fin.cons t τ' : Fin (m + 2 + 1) → G) (Fin.succ j).rev)
                (t⁻¹ * σ0))) := by
    intro τ' σ0
    rw [Fin.append_right_eq_snoc]
    simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : ((Fin.snoc (fun i => (Fin.cons t τ' : Fin (m + 2 + 1) → G) i.rev) σ0 :
            Fin (m + 2 + 1 + 1) → G))
          0
        = τ' (Fin.last (m + 1)) := by
      rw [Fin.snoc_apply_zero, Fin.rev_zero, ← Fin.succ_last, Fin.cons_succ]
    have harg : (fun i : Fin (m + 2 + 1 + 0) =>
          ((Fin.snoc (fun i => (Fin.cons t τ' : Fin (m + 2 + 1) → G) i.rev) σ0 :
              Fin (m + 2 + 1 + 1) → G) i.castSucc)⁻¹ *
            (Fin.snoc (fun i => (Fin.cons t τ' : Fin (m + 2 + 1) → G) i.rev) σ0 :
              Fin (m + 2 + 1 + 1) → G) i.succ)
        = Fin.snoc
            (fun j : Fin (m + 2) =>
              ((Fin.cons t τ' : Fin (m + 2 + 1) → G) (Fin.castSucc j).rev)⁻¹ *
                (Fin.cons t τ' : Fin (m + 2 + 1) → G) (Fin.succ j).rev)
            (t⁻¹ * σ0) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_castSucc, Fin.rev_last, Fin.cons_zero, Fin.succ_last, Fin.snoc_last,
          Fin.snoc_last]
      · rw [show (Fin.castSucc j).succ = (Fin.succ j).castSucc from rfl]
        simp only [Fin.snoc_castSucc]
    rw [h0, harg]
  simp only [hPsi]
  exact kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS A B C φ m x hx y hy g t

/-! ### Base-case (n = 1) y-side descent analogues

The general-`n` y-side descent lemmas are indexed over `Fin (m + 3)` with `m ≥ 0`
(dimension ≥ 3) and CANNOT instantiate to the `n = 1` base case, which lives on
`Fin 2` (the second-slot cochain `y`, on `Fin ((1+1)+0) = Fin 2`).  The following
lemmas are the exact `Fin 2` / `Fin 1` / `Fin 0` analogues obtained from the general
templates by the substitution `Fin (m+3) → Fin 2`, `Fin (m+2) → Fin 1`,
`Fin (m+1) → Fin 0`, `Fin.last (m+1) → Fin.last 0`, signs `(-1)^(m+2) → (-1)^1`,
`(-1)^(m+3) → (-1)^2`.  Each proof is a faithful transcription of the landed
general-`n` proof with the dimensions specialised.  They are placed immediately
before `canon_match` (deliverable of
`profinite-cup-1-1-1-1-3-1-3-4-1-2-1-1-1-1-2-1-1-1-2-2`). -/

omit [Finite G] in
/-- Base-case (`Fin 2`) analogue of `tateNegCupCochain_rawFace_eq_Psi_snoc`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=1): raw-y face
theorem tateNegCupCochain_rawFace_eq_Psi_snoc_base (B : Rep k G)
    (y : (Fin 2 → G) → B) (g : Fin (0 + 1) → G) (w : Fin 1 → G) :
    B.ρ (w (Fin.last 0))
        (y (Fin.snoc
            (Fin.snoc
              (fun j : Fin 0 =>
                (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
              ((w 0)⁻¹))
            (g 0)))
      = Psi B 1 (fun u => y (Fin.snoc u (g 0)))
          (Fin.snoc (fun i : Fin 1 => w i.rev) (1 : G)) := by
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
  set W : Fin 2 → G := Fin.snoc (fun i : Fin 1 => w i.rev) (1 : G) with hW
  have h0 : W 0 = w (Fin.last 0) := by
    have : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := by ext; simp
    rw [hW, this, Fin.snoc_castSucc, Fin.rev_zero]
  have hratio : (fun i : Fin 1 => (W i.castSucc)⁻¹ * W i.succ)
      = Fin.snoc
          (fun j : Fin 0 =>
            (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
          ((w 0)⁻¹) := by
    funext i
    refine Fin.lastCases ?_ (fun j => j.elim0) i
    have hcW : W ((Fin.last 0).castSucc) = w 0 := by
      rw [hW, Fin.snoc_castSucc, Fin.rev_last]
    have hsW : W ((Fin.last 0).succ) = 1 := by
      have : (Fin.last 0).succ = Fin.last 1 := by ext; simp
      rw [hW, this, Fin.snoc_last]
    rw [hcW, hsW, Fin.snoc_last, mul_one]
  rw [h0, hratio]

omit [Finite G] in
/-- Base-case (`Fin 2`) analogue of
`negDegSeamBoundaryDescent_rawFaceSum_collapse`: the alternating `removeNth`
raw-`y` `p`-face sum (over `Fin 2`) collapses to the two-`Psi` capped-differential
form via `homogD_snoc_interiorSplit` (N = 1) and `Psi_d`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=1): face collapse
theorem negDegSeamBoundaryDescent_rawFaceSum_collapse_base (B : Rep k G)
    (y : (Fin 2 → G) → B)
    (s : Fin 2 → G) (g : Fin (0 + 1) → G) :
    (∑ p : Fin 2, (-1 : k) ^ (p : ℕ) •
        B.ρ ((Fin.removeNth p s) (Fin.last 0))
          (y (Fin.snoc
              (Fin.snoc
                (fun j : Fin 0 =>
                  ((Fin.removeNth p s) (Fin.castSucc j).rev)⁻¹ *
                    (Fin.removeNth p s) (Fin.succ j).rev)
                (((Fin.removeNth p s) 0)⁻¹))
              (g 0))))
      = (-1 : k) ^ 1 •
          (Psi B 2
              ((inhomogeneousCochains.d B 1).hom
                (fun u : Fin 1 → G => y (Fin.snoc u (g 0))))
              (Fin.snoc (fun i : Fin 2 => s i.rev) (1 : G))
            - (-1 : k) ^ 2 •
                Psi B 1 (fun u : Fin 1 → G => y (Fin.snoc u (g 0)))
                  (fun i : Fin 2 => s i.rev)) := by
  set sr : Fin 2 → G := fun i => s i.rev with hsr
  have hrev : ∀ p : Fin 2,
      (fun i : Fin 1 => (Fin.removeNth p s) i.rev) = Fin.removeNth p.rev sr := by
    intro p; funext i
    simp only [hsr, Fin.removeNth_apply, Fin.succAbove_rev_right]
  have hstep1 :
      (∑ p : Fin 2, (-1 : k) ^ (p : ℕ) •
          B.ρ ((Fin.removeNth p s) (Fin.last 0))
            (y (Fin.snoc
                (Fin.snoc
                  (fun j : Fin 0 =>
                    ((Fin.removeNth p s) (Fin.castSucc j).rev)⁻¹ *
                      (Fin.removeNth p s) (Fin.succ j).rev)
                  (((Fin.removeNth p s) 0)⁻¹))
                (g 0))))
        = ∑ p : Fin 2, (-1 : k) ^ (p : ℕ) •
            Psi B 1 (fun u : Fin 1 → G => y (Fin.snoc u (g 0)))
              (Fin.snoc (Fin.removeNth p.rev sr) (1 : G)) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [tateNegCupCochain_rawFace_eq_Psi_snoc_base B y g (Fin.removeNth p s), hrev p]
  rw [hstep1]
  rw [← Equiv.sum_comp Fin.revPerm
        (fun p : Fin 2 => (-1 : k) ^ (p : ℕ) •
          Psi B 1 (fun u : Fin 1 → G => y (Fin.snoc u (g 0)))
            (Fin.snoc (Fin.removeNth p.rev sr) (1 : G)))]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hsign : ∀ p : Fin 2,
      (-1 : k) ^ ((p.rev : Fin 2) : ℕ) = (-1 : k) ^ 1 * (-1 : k) ^ (p : ℕ) :=
    fun p => neg_one_pow_val_rev 1 p
  rw [Finset.sum_congr rfl (fun p _ => by rw [hsign p, mul_smul]), ← Finset.smul_sum]
  rw [homogD_snoc_interiorSplit B 1
      (Psi B 1 (fun u : Fin 1 → G => y (Fin.snoc u (g 0)))) sr]
  have hPsid := LinearMap.congr_fun (Psi_d B 1)
    (fun u : Fin 1 → G => y (Fin.snoc u (g 0)))
  simp only [LinearMap.comp_apply] at hPsid
  rw [← hPsid]

omit [Finite G] in
/-- Base-case (`Fin 2` block) analogue of `Psi_append_partialProd_snoc`:
RHS `Psi`-elimination on the `Fin 2` `partialProd` block, first slot `Fin 1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=1): PP RHS Psi-elim
theorem Psi_append_partialProd_snoc_base (B : Rep k G)
    (y : (Fin 2 → G) → B) (w : Fin 1 → G) (g : Fin (0 + 1) → G) :
    Psi B 2 y
        (@Fin.append 1 2 G (fun i => w i.rev) (Fin.partialProd g))
      = B.ρ (w (Fin.last 0))
          (y (Fin.snoc
              (Fin.snoc
                (fun j : Fin 0 =>
                  (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
                ((w 0)⁻¹))
              (g 0))) := by
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
  have hpp0 : Fin.partialProd g (0 : Fin 2) = 1 := Fin.partialProd_zero g
  have hpp1 : Fin.partialProd g (1 : Fin 2) = g 0 := by
    have := Fin.partialProd_succ g (0 : Fin 1)
    simpa [Fin.partialProd_zero] using this
  have hlead : (@Fin.append 1 2 G (fun i => w i.rev) (Fin.partialProd g)) 0
      = w (Fin.last 0) := by
    have h0 : (0 : Fin (1 + 2)) = Fin.castAdd 2 (0 : Fin 1) := by ext; simp
    rw [h0, Fin.append_left, Fin.rev_zero]
  have harg : (fun i : Fin 2 =>
        ((@Fin.append 1 2 G (fun i => w i.rev) (Fin.partialProd g)) i.castSucc)⁻¹ *
          (@Fin.append 1 2 G (fun i => w i.rev) (Fin.partialProd g)) i.succ)
      = Fin.snoc
          (Fin.snoc
            (fun j : Fin 0 => (w (Fin.castSucc j).rev)⁻¹ * w (Fin.succ j).rev)
            ((w 0)⁻¹))
          (g 0) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hc : (Fin.last 1).castSucc = Fin.natAdd 1 (0 : Fin 2) := by ext; simp
      have hs : (Fin.last 1).succ = Fin.natAdd 1 (1 : Fin 2) := by ext; simp
      rw [hc, hs, Fin.append_right, Fin.append_right, hpp0, hpp1, Fin.snoc_last,
        inv_one, one_mul]
    · refine Fin.lastCases ?_ (fun j' => j'.elim0) j
      have hc : ((Fin.last 0).castSucc : Fin 2).castSucc
          = Fin.castAdd 2 (Fin.last 0) := by ext; simp
      have hs : ((Fin.last 0).castSucc : Fin 2).succ
          = Fin.natAdd 1 (0 : Fin 2) := by ext; simp
      rw [Fin.snoc_castSucc, Fin.snoc_last, hc, hs, Fin.append_left, Fin.append_right,
        Fin.rev_last, hpp0, mul_one]
  rw [hlead, harg]

omit [Finite G] in
/-- Base-case (`Fin 2`) analogue of `capDiff_expand`: the capped inhomogeneous
differential `d B 1 (cap y at g 0)` expanded via the degree-2 cocycle `hy`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=1): capped diff
theorem capDiff_expand_base (B : Rep k G)
    (y : (Fin 2 → G) → B)
    (hy : inhomogeneousCochains.d B 2 y = 0)
    (g : Fin (0 + 1) → G) (v : Fin 2 → G) :
    (inhomogeneousCochains.d B 1).hom (fun u : Fin 1 → G => y (Fin.snoc u (g 0))) v
      = (-1 : k) ^ 2 • y v
        + (-1 : k) ^ 3 • y (Fin.snoc (Fin.init v) (v (Fin.last 1) * g 0))
        + (-1 : k) ^ 2 • y (Fin.snoc (Fin.init v) (g 0)) := by
  set P : B := B.ρ (v 0) (y (Fin.snoc (fun i => v i.succ) (g 0))) with hP
  set Q : B := ∑ i : Fin 1, (-1 : k) ^ ((i : ℕ) + 1) •
      y (Fin.snoc (Fin.contractNth (Fin.castSucc i) (· * ·) v) (g 0)) with hQ
  have hLHS : (inhomogeneousCochains.d B 1).hom
        (fun u : Fin 1 → G => y (Fin.snoc u (g 0))) v
      = P + Q + (-1 : k) ^ 2 • y (Fin.snoc (Fin.init v) (g 0)) := by
    rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_castSucc, Fin.val_last,
      contractNth_last_self]
    simp only [Fin.val_castSucc]
    rw [← hP, ← hQ, ← add_assoc]
  have h := congrFun hy (Fin.snoc v (g 0))
  simp only [inhomogeneousCochains.d_hom_apply] at h
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  rw [Fin.val_last, contractNth_last_snoc] at h
  rw [Fin.val_castSucc, Fin.val_last, contractNth_castSucc_last_snoc] at h
  have hlead : (Fin.snoc v (g 0) : Fin 3 → G) 0 = v 0 := by
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
  have htail : (fun i : Fin 2 => (Fin.snoc v (g 0) : Fin 3 → G) i.succ)
      = Fin.snoc (fun i : Fin 1 => v i.succ) (g 0) := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
    · rw [show (Fin.castSucc i').succ = Fin.castSucc i'.succ from rfl, Fin.snoc_castSucc,
        Fin.snoc_castSucc]
  rw [hlead, htail] at h
  rw [Pi.zero_apply] at h
  rw [← hP] at h
  have hQeq : (∑ i : Fin 1, (-1 : k) ^ ((↑(i.castSucc.castSucc) : ℕ) + 1) •
      y (Fin.contractNth (i.castSucc.castSucc) (· * ·) (Fin.snoc v (g 0)))) = Q := by
    rw [hQ]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.val_castSucc, Fin.val_castSucc,
      contractNth_castSucc_snoc_of_lt _ (· * ·) v (g 0) (Fin.castSucc i)
        (by simp only [Fin.val_castSucc]; exact i.isLt)]
  rw [hQeq] at h
  rw [hLHS]
  linear_combination (norm := module) h

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
-- Long proof (45 lines), the three questions: (1) necessary? Yes: base-case (`Fin 2`) twin of
-- `kernelι_PP_hyFaceMatch_fibre_rawFaces`, same steps. (2) lemma to extract? See the twin. (3)
-- suboptimal or circular? No.
set_option linter.unusedDecidableInType false in
omit [Finite G] in
/-- Base-case (`Fin 2`) analogue of `kernelι_PP_hyFaceMatch_fibre_rawFaces`:
the `hy` face-match identity (over the `Fin 2 → B` cocycle `hy`) matching the
`t⁻¹`-carrying two-face raw-`y` difference to the alternating `removeNth` face sum,
via `capDiff_expand_base`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=1): hy raw-face collapse
theorem kernelι_PP_hyFaceMatch_fibre_rawFaces_base (B : Rep k G) [DecidableEq G]
    (y : (Fin 2 → G) → B)
    (hy : inhomogeneousCochains.d B 2 y = 0)
    (g : Fin (0 + 1) → G) (t : G) (τ : Fin 1 → G) :
    (B.ρ (τ (Fin.last 0)))
        (y (Fin.snoc
            (fun j : Fin 1 =>
              ((Fin.cons t τ : Fin 2 → G) (Fin.castSucc j).rev)⁻¹ *
                (Fin.cons t τ : Fin 2 → G) (Fin.succ j).rev)
            (t⁻¹ * g 0)))
      - (B.ρ (τ (Fin.last 0)))
        (y (Fin.snoc
            (fun j : Fin 1 =>
              ((Fin.cons t τ : Fin 2 → G) (Fin.castSucc j).rev)⁻¹ *
                (Fin.cons t τ : Fin 2 → G) (Fin.succ j).rev)
            (t⁻¹ * (1 : G))))
      = ∑ p : Fin 2, (-1 : k) ^ (p : ℕ) •
          (B.ρ ((Fin.removeNth p (Fin.cons t τ : Fin 2 → G)) (Fin.last 0)))
            (y (Fin.snoc
                (Fin.snoc
                  (fun j : Fin 0 =>
                    ((Fin.removeNth p (Fin.cons t τ : Fin 2 → G)) (Fin.castSucc j).rev)⁻¹ *
                      (Fin.removeNth p (Fin.cons t τ : Fin 2 → G)) (Fin.succ j).rev)
                  (((Fin.removeNth p (Fin.cons t τ : Fin 2 → G)) 0)⁻¹))
                (g 0))) := by
  rw [negDegSeamBoundaryDescent_rawFaceSum_collapse_base B y (Fin.cons t τ) g]
  set sr : Fin 2 → G := fun i => (Fin.cons t τ : Fin 2 → G) i.rev with hsr
  set ratios : Fin 1 → G :=
    fun j => ((Fin.cons t τ : Fin 2 → G) (Fin.castSucc j).rev)⁻¹ *
      (Fin.cons t τ : Fin 2 → G) (Fin.succ j).rev with hratios
  have hsr0 : sr 0 = τ (Fin.last 0) := by
    rw [hsr]
    change (Fin.cons t τ : Fin 2 → G) ((0 : Fin 2).rev) = _
    rw [Fin.rev_zero, ← Fin.succ_last, Fin.cons_succ]
  have hsnoc0 : (Fin.snoc sr 1 : Fin 3 → G) 0 = τ (Fin.last 0) := by
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc, hsr0]
  have hvv : (fun i : Fin 2 =>
        ((Fin.snoc sr 1 : Fin 3 → G) i.castSucc)⁻¹ * (Fin.snoc sr 1 : Fin 3 → G) i.succ)
      = Fin.snoc ratios t⁻¹ := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
      rw [show (Fin.last 1).castSucc = Fin.castSucc (Fin.last 1) from rfl,
        Fin.snoc_castSucc, hsr]
      change ((Fin.cons t τ : Fin 2 → G) ((Fin.last 1).rev))⁻¹ * 1 = t⁻¹
      rw [Fin.rev_last, Fin.cons_zero, mul_one]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  have hvv' : (fun i : Fin 1 => (sr i.castSucc)⁻¹ * sr i.succ) = ratios := by
    funext i
    rw [hsr, hratios]
  have hPsi1 : Psi B 2
        ((inhomogeneousCochains.d B 1).hom (fun u : Fin 1 → G => y (Fin.snoc u (g 0))))
        (Fin.snoc sr 1)
      = B.ρ (τ (Fin.last 0))
          ((inhomogeneousCochains.d B 1).hom (fun u : Fin 1 → G => y (Fin.snoc u (g 0)))
            (Fin.snoc ratios t⁻¹)) := by
    simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsnoc0, hvv]
  have hPsi2 : Psi B 1 (fun u : Fin 1 → G => y (Fin.snoc u (g 0))) sr
      = B.ρ (τ (Fin.last 0)) (y (Fin.snoc ratios (g 0))) := by
    simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsr0, hvv']
  rw [hPsi1, hPsi2, capDiff_expand_base B y hy g (Fin.snoc ratios t⁻¹), Fin.init_snoc,
    Fin.snoc_last]
  have hA : (-1 : k) ^ 1 * (-1 : k) ^ 2 = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨1, by ring⟩
  have hB : (-1 : k) ^ 1 * (-1 : k) ^ 3 = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨2, by ring⟩
  simp only [map_add, map_smul, mul_one, smul_sub, smul_add, smul_smul, hA, hB]
  module

/-- Base-case (`Fin 1`/`Fin 2`) analogue of `negDegSeamBoundaryDescent_rhs_collapse_PP`
(pure reindexing): the `τ`-summed alternating `insertNth` canonical-residual double
sum collapses to a single `s`-sum over `Fin 2 → G` of the residual paired against
the inner alternating `removeNth` `Psi`-face sum, via `sum_eq_sum_insertNth`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p≤-2, i+N=0, n=1): PP descent reindexing (canon)
theorem negDegSeamBoundaryDescent_rhs_collapse_PP_base (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (y : (Fin 2 → G) → B)
    (g : Fin (0 + 1) → G) (t : G) :
    (∑ τ : Fin 1 → G,
        φ.hom
          ((∑ p : Fin 2, ∑ h : G, (-1 : k) ^ (p : ℕ) •
              ((CFT.Foundations.negDegSeamLiftCanon A 0 x (Fin.insertNth p h τ)) t
                - (CFT.Foundations.negSeamCanonSingle A
                    ((x : (Fin 2 → G) → A) (Fin.insertNth p h τ))) t))
            ⊗ₜ[k] Psi B 2 y
                (@Fin.append 1 2 G (fun i => τ i.rev) (Fin.partialProd g))))
      = ∑ s : Fin 2 → G,
          φ.hom
            (((CFT.Foundations.negDegSeamLiftCanon A 0 x s) t
                - (CFT.Foundations.negSeamCanonSingle A
                    ((x : (Fin 2 → G) → A) s)) t)
              ⊗ₜ[k] ∑ p : Fin 2, (-1 : k) ^ (p : ℕ) •
                Psi B 2 y
                  (@Fin.append 1 2 G (fun i => (Fin.removeNth p s) i.rev)
                    (Fin.partialProd g))) := by
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [sum_eq_sum_insertNth 1 p]
  simp only [Fin.removeNth_insertNth]

omit [Finite G] in
/-- STEP 3 of `kernelι_PP_base_faceCollapse_rawLHS` (base-case analogue of
`psi_removeNth_faceSum_partialProd`). -/
private theorem psi_removeNth_faceSum_partialProd_base (B : Rep k G)
    (y : (Fin 2 → G) → B) (g : Fin (0 + 1) → G) (s : Fin 2 → G) :
    (∑ p : Fin 2, (-1 : k) ^ (p : ℕ) •
        Psi B 2 y
          (@Fin.append 1 2 G (fun i => (Fin.removeNth p s) i.rev)
            (Fin.partialProd g)))
      = (-1 : k) ^ 1 •
          (Psi B 2
              ((inhomogeneousCochains.d B 1).hom
                (fun u : Fin 1 → G => y (Fin.snoc u (g 0))))
              (Fin.snoc (fun i : Fin 2 => s i.rev) (1 : G))
            - (-1 : k) ^ 2 •
                Psi B 1 (fun u : Fin 1 → G => y (Fin.snoc u (g 0)))
                  (fun i : Fin 2 => s i.rev))  := by
  rw [show (∑ p : Fin 2, (-1 : k) ^ (p : ℕ) •
        Psi B 2 y
          (@Fin.append 1 2 G (fun i => (Fin.removeNth p s) i.rev)
            (Fin.partialProd g)))
      = (∑ p : Fin 2, (-1 : k) ^ (p : ℕ) •
          B.ρ ((Fin.removeNth p s) (Fin.last 0))
            (y (Fin.snoc
                (Fin.snoc
                  (fun j : Fin 0 =>
                    ((Fin.removeNth p s) (Fin.castSucc j).rev)⁻¹ *
                      (Fin.removeNth p s) (Fin.succ j).rev)
                  (((Fin.removeNth p s) 0)⁻¹))
                (g 0)))) from ?_]
  · rw [negDegSeamBoundaryDescent_rawFaceSum_collapse_base B y s g]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Psi_append_partialProd_snoc_base B y (Fin.removeNth p s) g]

/-- STEP 9 of `kernelι_PP_base_faceCollapse_rawLHS` (identity-face correction vanishes), the
base-case (`n = 1`) analogue of `kernelι_PP_rawLHS_correction_eq_zero`. -/
private theorem kernelι_PP_base_rawLHS_correction_eq_zero (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 2 → G) → B) (g : Fin (0 + 1) → G) :
    (∑ s0 : G, ∑ τ : Fin 1 → G,
        φ.hom ((x : (Fin 2 → G) → A) (Fin.cons s0 τ) ⊗ₜ[k]
          ((-1 : k) ^ 1 •
            (Psi B 2
                ((inhomogeneousCochains.d B 1).hom
                  (fun u : Fin 1 → G => y (Fin.snoc u (g 0))))
                (Fin.snoc (fun i : Fin 2 => (Fin.cons s0 τ : Fin 2 → G) i.rev) (1 : G))
              - (-1 : k) ^ 2 •
                  Psi B 1 (fun u : Fin 1 → G => y (Fin.snoc u (g 0)))
                    (fun i : Fin 2 => (Fin.cons s0 τ : Fin 2 → G) i.rev)))))
      = 0 := by
  rw [← tateNegCup_removeNth_xBlock_vanish_cons A B C φ 1 x hx
    (fun c : Fin 1 → G =>
      Psi B 2 y
        (@Fin.append 1 2 G (fun i => c i.rev) (Fin.partialProd g)))]
  refine Finset.sum_congr rfl (fun s0 _ => Finset.sum_congr rfl (fun τ _ => ?_))
  rw [psi_removeNth_faceSum_partialProd_base B y g (Fin.cons s0 τ)]

-- Long proof (45 lines), the three questions: (1) necessary? Yes after extraction (129 → 45 lines):
-- the base-case twin of `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS`, STEPS 1–10. (2)
-- lemma to extract? Done: the indicator lemmas are shared with the twin, the face sum and the
-- correction are `psi_removeNth_faceSum_partialProd_base` and
-- `kernelι_PP_base_rawLHS_correction_eq_zero`. (3) suboptimal or circular? No.
/-- Base-case (`n = 1`) analogue of `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS`:
the raw-`y` two-face difference (`t⁻¹ g 0` vs `t⁻¹ * 1` last coords) collapses to the
τ-summed PP `W`-form of the section-FREE canonical seam differential
`negDegSeamDiffCanon A 0 x`.  Faithful transcription of the general-`n` proof at the
degree-0 base framing (`Fin 2` x-block, `Fin 2` raw-`y`), consuming `hx`/`hy`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=1): raw-LHS PP collapse
theorem kernelι_PP_base_faceCollapse_rawLHS (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 2 → G) → B)
    (hy : inhomogeneousCochains.d B 2 y = 0)
    (g : Fin (0 + 1) → G) (t : G) :
    (∑ τ' : Fin 1 → G,
        (φ.hom ((x : (Fin 2 → G) → A) (Fin.cons t τ') ⊗ₜ[k]
              B.ρ (τ' (Fin.last 0))
                (y (Fin.snoc
                    (fun j : Fin 1 =>
                      ((Fin.cons t τ' : Fin 2 → G) (Fin.castSucc j).rev)⁻¹ *
                        (Fin.cons t τ' : Fin 2 → G) (Fin.succ j).rev)
                    (t⁻¹ * g 0))))
          - φ.hom ((x : (Fin 2 → G) → A) (Fin.cons t τ') ⊗ₜ[k]
              B.ρ (τ' (Fin.last 0))
                (y (Fin.snoc
                    (fun j : Fin 1 =>
                      ((Fin.cons t τ' : Fin 2 → G) (Fin.castSucc j).rev)⁻¹ *
                        (Fin.cons t τ' : Fin 2 → G) (Fin.succ j).rev)
                    (t⁻¹ * (1 : G)))))))
      = ∑ τ : Fin 1 → G,
          φ.hom
            ((CFT.Foundations.negDegSeamDiffCanon A 0 x τ) t
              ⊗ₜ[k] Psi B 2 y
                (@Fin.append 1 2 G (fun i => τ i.rev) (Fin.partialProd g))) := by
  have : NeZero 1 := ⟨one_ne_zero⟩
  -- STEP 1 (RHS): canonical `ker ν` residual.
  simp only [negDegSeamDiffCanon_eq_alt_residual A 0 x hx]
  -- STEP 2 (RHS): reindex the residual double-sum to a single `s`-sum.
  rw [negDegSeamBoundaryDescent_rhs_collapse_PP_base A B C φ x y g t]
  -- STEP 3 (RHS): eliminate the homogeneous framing and collapse the raw-`y`
  -- `p`-face sum to the two-`Psi` capped differential.
  have hface := psi_removeNth_faceSum_partialProd_base B y g
  simp only [hface]
  -- STEP 4 (x-side): closed indicator form of the canonical residual at `t`.
  have hxres : ∀ s : Fin 2 → G,
      (CFT.Foundations.negDegSeamLiftCanon A 0 x s t
          - (CFT.Foundations.negSeamCanonSingle A
              ((x : (Fin 2 → G) → A) s)) t)
        = (if s 0 = t then ((x : (Fin 2 → G) → A) s) else 0)
            - (if t = (1 : G) then ((x : (Fin 2 → G) → A) s) else 0) :=
    fun s => negDegSeamLiftCanon_sub_canonSingle_apply A 0 x s t
  simp only [hxres]
  -- STEP 5 (x-side): reindex the `s`-sum by `Fin.consEquiv`.
  conv_rhs =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 => G)),
      Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero]
  -- STEP 6: distribute and split the closed indicator subtraction.
  simp only [TensorProduct.sub_tmul, map_sub, hom_ite_tmul φ, Finset.sum_sub_distrib]
  -- STEP 7: collapse the seam-head sum via the indicator `if s0 = t`.
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq']
  -- STEP 8: identity-face case split.
  by_cases ht : t = 1
  · simp only [ite_eq_left ht]
    have hcorr := kernelι_PP_base_rawLHS_correction_eq_zero A B C φ x hx y g
    rw [hcorr, sub_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← map_sub, ← TensorProduct.tmul_sub]
    refine congrArg
      (fun z : B => φ.hom ((x : (Fin 2 → G) → A) (Fin.cons t τ) ⊗ₜ[k] z)) ?_
    rw [kernelι_PP_hyFaceMatch_fibre_rawFaces_base B y hy g t τ,
      negDegSeamBoundaryDescent_rawFaceSum_collapse_base B y (Fin.cons t τ) g]
  · simp only [ite_eq_right ht, Finset.sum_const_zero, sub_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← map_sub, ← TensorProduct.tmul_sub,
      ← negDegSeamBoundaryDescent_rawFaceSum_collapse_base B y (Fin.cons t τ) g,
      kernelι_PP_hyFaceMatch_fibre_rawFaces_base B y hy g t τ]

/-- Base-case (`n = 1`) analogue of `kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core`:
the two-face difference of the naive `Ind_G C` lift equals the τ-summed PP `W`-form
of `negDegSeamDiffCanon A 0 x`.  Strips the homogeneous framing `Psi B 2 y` off the
two `Fin 1`-append faces (`Fin.append_right_eq_snoc`) then invokes the base raw-LHS
collapse. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=1): PP-form face diff
theorem kernelι_PP_base_faceCollapse (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 2 → G) → B)
    (hy : inhomogeneousCochains.d B 2 y = 0)
    (g : Fin (0 + 1) → G) (t : G) :
    negDegSeamNaiveLift A B C φ 0 0 (x : (Fin 2 → G) → A)
          (Psi B 2 y) (fun _ : Fin (0 + 1) => g 0) t
        - negDegSeamNaiveLift A B C φ 0 0 (x : (Fin 2 → G) → A)
          (Psi B 2 y) (fun _ : Fin (0 + 1) => (1 : G)) t
      = ∑ τ : Fin 1 → G,
          φ.hom
            ((CFT.Foundations.negDegSeamDiffCanon A 0 x τ) t
              ⊗ₜ[k] Psi B 2 y
                (@Fin.append 1 2 G (fun i => τ i.rev) (Fin.partialProd g))) := by
  rw [negDegSeamNaiveLift_apply, negDegSeamNaiveLift_apply, ← Finset.sum_sub_distrib]
  have hPsi : ∀ (τ' : Fin 1 → G) (σ0 : G),
      (Psi B 2 y)
          (Fin.append (fun i => (Fin.cons t τ' : Fin 2 → G) i.rev)
            (fun _ : Fin (0 + 1) => σ0))
        = B.ρ (τ' (Fin.last 0))
            (y (Fin.snoc
                (fun j : Fin 1 =>
                  ((Fin.cons t τ' : Fin 2 → G) (Fin.castSucc j).rev)⁻¹ *
                    (Fin.cons t τ' : Fin 2 → G) (Fin.succ j).rev)
                (t⁻¹ * σ0))) := by
    intro τ' σ0
    rw [Fin.append_right_eq_snoc]
    simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : ((Fin.snoc (fun i => (Fin.cons t τ' : Fin 2 → G) i.rev) σ0 :
            Fin 3 → G)) 0
        = τ' (Fin.last 0) := by
      rw [Fin.snoc_apply_zero, Fin.rev_zero, ← Fin.succ_last, Fin.cons_succ]
    have harg : (fun i : Fin 2 =>
          ((Fin.snoc (fun i => (Fin.cons t τ' : Fin 2 → G) i.rev) σ0 :
              Fin 3 → G) i.castSucc)⁻¹ *
            (Fin.snoc (fun i => (Fin.cons t τ' : Fin 2 → G) i.rev) σ0 :
              Fin 3 → G) i.succ)
        = Fin.snoc
            (fun j : Fin 1 =>
              ((Fin.cons t τ' : Fin 2 → G) (Fin.castSucc j).rev)⁻¹ *
                (Fin.cons t τ' : Fin 2 → G) (Fin.succ j).rev)
            (t⁻¹ * σ0) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_castSucc, Fin.rev_last, Fin.cons_zero, Fin.succ_last, Fin.snoc_last,
          Fin.snoc_last]
      · rw [show (Fin.castSucc j).succ = (Fin.succ j).castSucc from rfl]
        simp only [Fin.snoc_castSucc]
    rw [h0, harg]
  simp only [hPsi]
  exact kernelι_PP_base_faceCollapse_rawLHS A B C φ x hx y hy g t


-- Long proof (91 lines), the three questions: (1) necessary? Yes: both sides are reduced to the
-- `Phi`/`Psi` form: the RHS through homogeneity of the naive lift `L` (`hL`, `Phi_homogD`), the LHS
-- through `PhiPsi` and the canonical pull-back, then the face-collapse core finishes. (2) lemma to
-- extract? `hRHS`/`hLHS` are the two halves; each is specific to this boundary degree, and the base
-- twin `kernelι_PP_eq_d_targetLift0_base` differs in the degree recast `hrec`. (3) suboptimal or
-- circular? No.
/-- **CORRECTED boundary `q = 0` degree-1 descent identity, PP (`Phi`/`Psi`)
cocycle form** (deliverable of `profinite-cup-seamdescent-redesign-2-1-1`;
blueprint `cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`,
`n = m + 2 ≥ 2`).

CORRECTED replacement of the FALSE raw-`y`
`kernelι_negDegSeamCupCochain_eq_d_targetLift0Gen`: with the SAME degree-`0` lift
`u = negDegSeamTargetLift0Gen` (section-free, built from the outer `x`), the
inhomogeneous differential `∂⁰u` equals `kernel.ι (normHom C) ∘ PP` where `PP` is
the genuine `Phi`/`Psi` degree-`1` cocycle
`Phi (shiftDown C) 1 (tateNegCupCochain (shiftDown A) B (shiftDown C)
(shiftDownPairingLeft) (m+2) 1 (negDegSeamPullback …) (Psi B (m+3) y))`.  Unlike
the raw-`y` form (`W-form(1_G) = ±3 ≠ 0`), the PP form vanishes at the identity
face and matches `∂⁰u` on the nose (C2-VERIFIED TRUE by
`tasks/sources/ROUTE2-C2-PROBE.py` PP-ROUTE GATE (ii)); it is the general-`n`
analogue of the PROVEN base case `kernelι_negSeamCupCochain_eq_d_targetLift0`.

Proof: unfold `kernel.ι ∘ PP` (LHS) via `PhiPsi_q1_eq_Psi_append` +
`shiftDownPairingLeft_kernelι_apply` + `negDegSeamPullback_spec` to the τ-summed PP
`W`-form; reduce `∂⁰u` (RHS) via `Phi_homogD` +
`isHomogeneous_negDegSeamNaiveLift` to `Phi (ind C) 1 (homogD (ind C) 0 L)` and
collapse the two `Fin 2` faces to the two-face difference; then match the two by
the genuine combinatorial core
`kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=m+2): CORRECTED q0 descent
theorem kernelι_PP_eq_d_targetLift0Gen (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0)
    (g : Fin (0 + 1) → G) :
    ((kernel.ι (normHom C)).hom
        (Phi (CFT.Foundations.shiftDown C) 1
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (m + 2) 1
            (CFT.Foundations.negDegSeamPullbackCanon A
                (m + 1) x hx :
              (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
            (Psi B (m + 3) y)) g))
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
          (negDegSeamTargetLift0Gen A B C φ m x hx y hy)
          (fun j => g (Fin.natAdd 0 j)) := by
  -- **RHS reduction**: `∂⁰u = Phi (ind C) 1 (homogD (ind C) 0 L)` (via `Phi_homogD`,
  -- needing homogeneity of `L`), whose two `Fin 2` faces on the `partialProd`-
  -- reindexed `0 + 1` face are `L ![g 0]` and `L ![1]`.
  set L := negDegSeamNaiveLift A B C φ (m + 1) 0 (x : (Fin ((m + 2) + 1) → G) → A)
    (Psi B (((m + 2) + 1) + 0) y) with hLdef
  have hL : IsHomogeneous (ind C) L :=
    isHomogeneous_negDegSeamNaiveLift A B C φ (m + 1) 0 x y
  have hRHS : (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
        (negDegSeamTargetLift0Gen A B C φ m x hx y hy)
        (fun j => g (Fin.natAdd 0 j))
      = fun t : G => L (fun _ : Fin (0 + 1) => g 0) t - L (fun _ : Fin (0 + 1) => (1 : G)) t := by
    have hlift : negDegSeamTargetLift0Gen A B C φ m x hx y hy = Phi (ind C) 0 L := rfl
    have hdd : (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
        = inhomogeneousCochains.d (ind C) 0 :=
      groupCohomology.inhomogeneousCochains.d_def (ind C) 0
    have hph : inhomogeneousCochains.d (ind C) 0 (Phi (ind C) 0 L)
        = Phi (ind C) 1 (homogD (ind C) 0 L) := (Phi_homogD (ind C) 0 L hL).symm
    rw [hlift, hdd, hph]
    funext t
    simp only [Phi, homogD, LinearMap.coe_mk, AddHom.coe_mk]
    have hf0 : (fun j : Fin (0 + 1) =>
          Fin.partialProd (fun j : Fin (0 + 1) => g (Fin.natAdd 0 j))
            ((0 : Fin (0 + 2)).succAbove j))
        = (fun _ : Fin (0 + 1) => g 0) := by
      funext j
      have hj : j = 0 := by have := j.isLt; ext; omega
      subst hj
      rw [Fin.succAbove_zero, Fin.succ_zero_eq_one,
        show (1 : Fin (0 + 2)) = Fin.succ (0 : Fin (0 + 1)) from (Fin.succ_zero_eq_one).symm,
        Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
      rfl
    have hf1 : (fun j : Fin (0 + 1) =>
          Fin.partialProd (fun j : Fin (0 + 1) => g (Fin.natAdd 0 j))
            ((1 : Fin (0 + 2)).succAbove j))
        = (fun _ : Fin (0 + 1) => (1 : G)) := by
      funext j
      have hj : j = 0 := by have := j.isLt; ext; omega
      subst hj
      rw [show (1 : Fin (0 + 2)) = Fin.succ (0 : Fin (0 + 1)) from (Fin.succ_zero_eq_one).symm,
        Fin.succ_succAbove_zero, Fin.partialProd_zero]
    rw [Fin.sum_univ_two]
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one, neg_one_smul]
    rw [hf0, hf1, ← sub_eq_add_neg]
  -- **LHS reduction**: unfold `kernel.ι ∘ PP` to the τ-summed PP `W`-form.
  have hLHS : ((kernel.ι (normHom C)).hom
        (Phi (CFT.Foundations.shiftDown C) 1
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (m + 2) 1
            (CFT.Foundations.negDegSeamPullbackCanon A
                (m + 1) x hx :
              (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
            (Psi B (m + 3) y)) g))
      = fun t : G => ∑ τ : Fin (m + 2) → G,
          φ.hom
            ((CFT.Foundations.negDegSeamDiffCanon A (m + 1) x τ) t
              ⊗ₜ[k] Psi B (m + 3) y
                (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (Fin.partialProd g))) := by
    rw [show Phi (CFT.Foundations.shiftDown C) 1
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (m + 2) 1
            (CFT.Foundations.negDegSeamPullbackCanon A
                (m + 1) x hx :
              (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
            (Psi B (m + 3) y)) g
        = ∑ τ : Fin (m + 2) → G,
            (shiftDownPairingLeft A B C φ).hom
              ((CFT.Foundations.negDegSeamPullbackCanon A
                  (m + 1) x hx :
                (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁) τ
                ⊗ₜ[k] Psi B (m + 3) y
                  (@Fin.append (m + 2) 2 G (fun i => τ i.rev) (Fin.partialProd g)))
      from congrFun (PhiPsi_q1_eq_Psi_append (CFT.Foundations.shiftDown A) B
        (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) m
        (CFT.Foundations.negDegSeamPullbackCanon A (m + 1) x hx :
          (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
        y) g]
    funext t
    rw [map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [shiftDownPairingLeft_kernelι_apply]
    congr 2
    rw [show (kernel.ι (normHom A)).hom
          ((CFT.Foundations.negDegSeamPullbackCanon A (m + 1) x hx :
              (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁) τ)
          = CFT.Foundations.negDegSeamDiffCanon A (m + 1) x τ from
        CFT.Foundations.negDegSeamPullbackCanon_spec A (m + 1) x hx τ]
  rw [hLHS, hRHS]
  funext t
  exact (kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core A B C φ m x hx y hy g t).symm

-- Long proof (98 lines), the three questions: (1) necessary? Yes: base twin of
-- `kernelι_PP_eq_d_targetLift0Gen`, plus the degree recast `hrec` of `y`. (2) lemma to extract? See
-- the twin. (3) suboptimal or circular? No.
/-- **CORRECTED boundary `q = 0` degree-1 descent identity, PP (`Phi`/`Psi`)
cocycle form, BASE CASE `n = 1`** (deliverable of
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`, `n = 1`).

The `n = 1`, `q = 0` boundary analogue of the general-`n`
`kernelι_PP_eq_d_targetLift0Gen` (which needs `x : Fin ((m+2)+1) → G`, i.e.
`n = m + 2 ≥ 2`, and cannot instantiate at `n = 1`).  With the section-FREE
degree-`0` lift `u = negDegSeamNaiveTargetLift0` (built from the outer `x`), the
inhomogeneous differential `∂⁰u` equals `kernel.ι (normHom C) ∘ PP`, where `PP` is
the genuine `Phi`/`Psi` degree-`1` cocycle on the canonical seam
`negDegSeamPullbackCanon A 0 x hx`.

The canonical cochain shape (`tateNegCupCochain … 1 1 … (Psi B ((0+1)+(0+1))
(recast y))`) is chosen byte-identical to the `q = 0` specialization of the q≥1
section-vs-canon bridge `tateNegOneCupCochain_negDegSeamPullback_sub_canon_isCoboundary`
so the base snake descent and that bridge compose without a defeq gap; the
`finCongr` recast is at index `2 = 2`, hence definitionally the identity, so it is
stripped by `rfl` at the head of the LHS reduction.

Proof: mirror `kernelι_PP_eq_d_targetLift0Gen` at the base index — RHS
`∂⁰u = Phi (ind C) 1 (homogD (ind C) 0 L)` on the `partialProd`-reindexed `0 + 1`
face (`Phi_homogD`, homogeneity of the naive lift), collapsing the two `Fin 2`
faces to `L ![g 0] − L ![1]`; LHS the τ-summed section-FREE canonical-seam `W`-form
(`tateNegCupCochain_apply` + `shiftDownPairingLeft_kernelι_apply` +
`negDegSeamPullbackCanon_spec`); then match by the base face-collapse core
`kernelι_PP_base_faceCollapse`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=1): CORRECTED q0 descent
theorem kernelι_PP_eq_d_targetLift0_base (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (g : Fin (0 + 1) → G) :
    ((kernel.ι (normHom C)).hom
        (Phi (CFT.Foundations.shiftDown C) 1
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) 1 1
            (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
              (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
            (Psi B ((0 + 1) + (0 + 1))
              (fun gg : Fin ((0 + 1) + (0 + 1)) → G =>
                y (fun i =>
                  gg (finCongr (show (0 + 2) + 0 = (0 + 1) + (0 + 1) by omega) i))))) g))
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
          (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
          (fun j => g (Fin.natAdd 0 j)) := by
  -- The `finCongr` recast is at `2 = 2`, hence definitionally `y`.
  have hrec : (fun gg : Fin ((0 + 1) + (0 + 1)) → G =>
        y (fun i => gg (finCongr (show (0 + 2) + 0 = (0 + 1) + (0 + 1) by omega) i)))
      = (y : (Fin ((1 + 1) + 0) → G) → B) := rfl
  -- **RHS reduction**: `∂⁰u = Phi (ind C) 1 (homogD (ind C) 0 L)` on the two
  -- `Fin 2` faces of the `partialProd`-reindexed `0 + 1` face.
  set L := negDegSeamNaiveLift A B C φ 0 0 (x : (Fin (1 + 1) → G) → A)
    (Psi B ((1 + 1) + 0) y) with hLdef
  have hL : IsHomogeneous (ind C) L :=
    isHomogeneous_negDegSeamNaiveLift A B C φ 0 0 x y
  have hRHS : (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
        (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
        (fun j => g (Fin.natAdd 0 j))
      = fun t : G => L (fun _ : Fin (0 + 1) => g 0) t - L (fun _ : Fin (0 + 1) => (1 : G)) t := by
    have hlift : negDegSeamNaiveTargetLift0 A B C φ x hx y hy = Phi (ind C) 0 L := rfl
    have hdd : (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
        = inhomogeneousCochains.d (ind C) 0 :=
      groupCohomology.inhomogeneousCochains.d_def (ind C) 0
    have hph : inhomogeneousCochains.d (ind C) 0 (Phi (ind C) 0 L)
        = Phi (ind C) 1 (homogD (ind C) 0 L) := (Phi_homogD (ind C) 0 L hL).symm
    rw [hlift, hdd, hph]
    funext t
    simp only [Phi, homogD, LinearMap.coe_mk, AddHom.coe_mk]
    have hf0 : (fun j : Fin (0 + 1) =>
          Fin.partialProd (fun j : Fin (0 + 1) => g (Fin.natAdd 0 j))
            ((0 : Fin (0 + 2)).succAbove j))
        = (fun _ : Fin (0 + 1) => g 0) := by
      funext j
      have hj : j = 0 := by have := j.isLt; ext; omega
      subst hj
      rw [Fin.succAbove_zero, Fin.succ_zero_eq_one,
        show (1 : Fin (0 + 2)) = Fin.succ (0 : Fin (0 + 1)) from (Fin.succ_zero_eq_one).symm,
        Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
      rfl
    have hf1 : (fun j : Fin (0 + 1) =>
          Fin.partialProd (fun j : Fin (0 + 1) => g (Fin.natAdd 0 j))
            ((1 : Fin (0 + 2)).succAbove j))
        = (fun _ : Fin (0 + 1) => (1 : G)) := by
      funext j
      have hj : j = 0 := by have := j.isLt; ext; omega
      subst hj
      rw [show (1 : Fin (0 + 2)) = Fin.succ (0 : Fin (0 + 1)) from (Fin.succ_zero_eq_one).symm,
        Fin.succ_succAbove_zero, Fin.partialProd_zero]
    rw [Fin.sum_univ_two]
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one, neg_one_smul]
    rw [hf0, hf1, ← sub_eq_add_neg]
  -- **LHS reduction**: unfold `kernel.ι ∘ PP` to the τ-summed PP `W`-form.
  have hLHS : ((kernel.ι (normHom C)).hom
        (Phi (CFT.Foundations.shiftDown C) 1
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) 1 1
            (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
              (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
            (Psi B ((0 + 1) + (0 + 1))
              (fun gg : Fin ((0 + 1) + (0 + 1)) → G =>
                y (fun i =>
                  gg (finCongr (show (0 + 2) + 0 = (0 + 1) + (0 + 1) by omega) i))))) g))
      = fun t : G => ∑ τ : Fin 1 → G,
          φ.hom
            ((CFT.Foundations.negDegSeamDiffCanon A 0 x τ) t
              ⊗ₜ[k] Psi B 2 y
                (@Fin.append 1 2 G (fun i => τ i.rev) (Fin.partialProd g))) := by
    rw [hrec]
    have hphipsi : Phi (CFT.Foundations.shiftDown C) 1
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) 1 1
            (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
              (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
            (Psi B ((0 + 1) + (0 + 1)) y))
        = fun σ => ∑ τ : Fin 1 → G,
            (shiftDownPairingLeft A B C φ).hom
              ((CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
                (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) τ
                ⊗ₜ[k] Psi B ((0 + 1) + (0 + 1)) y
                  (@Fin.append 1 2 G (fun i => τ i.rev) (Fin.partialProd σ))) := by
      funext σ
      change tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
          (shiftDownPairingLeft A B C φ) 1 1
          (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
            (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
          (Psi B ((0 + 1) + (0 + 1)) y) (Fin.partialProd σ) = _
      rw [tateNegCupCochain_apply]
    rw [congrFun hphipsi g]
    funext t
    rw [map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [shiftDownPairingLeft_kernelι_apply]
    congr 2
    rw [show (kernel.ι (normHom A)).hom
          ((CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
              (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) τ)
          = CFT.Foundations.negDegSeamDiffCanon A 0 x τ from
        CFT.Foundations.negDegSeamPullbackCanon_spec A 0 x hx τ]
  rw [hLHS, hRHS]
  funext t
  exact (kernelι_PP_base_faceCollapse A B C φ x hx y hy g t).symm


-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n≥2): C-slot snake crux
-- CORRECTED (redesign-2-1-2): the snake image `xB` descends onto the genuine
-- `Phi`/`Psi` degree-`1` cocycle `PP` (which vanishes at `1_G` and IS a cocycle),
-- NOT the raw-`y` `q = 0` cup cochain (refuted: `W-form(1_G) = ±3 ≠ 0`, redesign-2).
-- KEY SIMPLIFICATION (C2-verified GATE (ii)): the SAME lift `u = negDegSeamTargetLift0Gen`
-- gives `∂⁰u = kernel.ι ∘ PP` on the nose, so `xB := PP`, the class clause is `rfl`,
-- and no coboundary witness is needed (unlike the base-case template).
theorem tateδ_shiftDown_tateNegClass_cup_q0_snake (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0)
    (hcoc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (0 + 1)
        (Phi (CFT.Foundations.shiftDown C) 1
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (m + 2) 1
            (CFT.Foundations.negDegSeamPullbackCanon A (m + 1) x hx :
              (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
            (Psi B (m + 3) y))) = 0) :
    ∃ (u : (Fin 0 → G) → ind C)
      (xB : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
      (hxBc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (0 + 1) xB = 0),
      (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0 u
          = Phi C 0
              (tateNegCupCochain A B C φ ((m + 2) + 1) 0 (x : (Fin ((m + 2) + 1) → G) → A)
                (Psi B (((m + 2) + 1) + 0) y))
        ∧ (kernel.ι (normHom C)).hom ∘ xB
            = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u
        ∧ tateCocycleClass (CFT.Foundations.shiftDown C) (0 + 1) xB hxBc
            = tateCocycleClass (CFT.Foundations.shiftDown C) (0 + 1)
                (Phi (CFT.Foundations.shiftDown C) 1
                  (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                    (shiftDownPairingLeft A B C φ) (m + 2) 1
                    (CFT.Foundations.negDegSeamPullbackCanon A (m + 1) x hx :
                      (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
                    (Psi B (m + 3) y)))
                hcoc := by
  classical
  have : NeZero (0 + 1) := by rw [Nat.zero_add]; infer_instance
  -- `u`: the general-`n` degree-`0` boundary target lift (`-p1`); `xB := PP`, the
  -- genuine `Phi`/`Psi` degree-`1` cocycle; `hxBc = hcoc`; class clause `rfl`.
  refine ⟨negDegSeamTargetLift0Gen A B C φ m x hx y hy,
    Phi (CFT.Foundations.shiftDown C) 1
      (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) (m + 2) 1
        (CFT.Foundations.negDegSeamPullbackCanon A (m + 1) x hx :
          (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
        (Psi B (m + 3) y)),
    hcoc, ?_, ?_, rfl⟩
  · -- LIFT identity (1): `-p1`.
    exact normHom_negDegSeamTargetLift0Gen A B C φ m x hx y hy
  · -- DESCENT identity (2): the CORRECTED PP-form descent
    -- `kernelι_PP_eq_d_targetLift0Gen`, after collapsing the `0 + 1` face reindex.
    funext g
    have h := kernelι_PP_eq_d_targetLift0Gen A B C φ m x hx y hy g
    have harg : (fun j => g (Fin.natAdd 0 j)) = g := by
      funext j; congr 1; apply Fin.ext; simp only [Fin.val_natAdd, Nat.zero_add]
    rw [harg] at h
    simpa only [Function.comp_apply] using h

/-- **General-`q` PP `Phi`/`Psi` unfold** (general-degree analogue of
`PhiPsi_q1_eq_Psi_append`).  For any degree `Q` and first-block length `j`,
`Phi C Q (tateNegCupCochain A B C φ j Q x y)` is the `τ`-summed `Fin.append`
form on the `Fin.partialProd σ` block.  Immediate from `tateNegCupCochain_apply`
on `Fin.partialProd σ`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, i+N=0): PP Phi/Psi unfold (gen q)
theorem PhiPsi_qgen_eq_Psi_append (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (j Q : ℕ)
    (x : (Fin j → G) → A) (y : (Fin (j + (Q + 1)) → G) → B) :
    Phi C Q (tateNegCupCochain A B C φ j Q x y)
      = fun σ => ∑ τ : Fin j → G,
          φ.hom (x τ ⊗ₜ[k]
            y (Fin.append (fun i => τ i.rev) (Fin.partialProd σ))) := by
  funext σ
  change tateNegCupCochain A B C φ j Q x y (Fin.partialProd σ) = _
  rw [tateNegCupCochain_apply]

omit [Finite G] in
/-- STEP 3 of `kernelι_PP_eq_d_targetLiftQGen_faceCollapse_core_xBlock` (general-`q` analogue of
`psi_removeNth_faceSum_partialProd`): eliminate the homogeneous framing `Psi` on the
`Fin.partialProd g` block (`Psi_append_partialProd_snoc_qgen`) and collapse the alternating
`removeNth` raw-`y` face sum (`negDegSeamBoundaryDescent_rawFaceSum_collapse_qgen`). -/
private theorem psi_removeNth_faceSum_partialProd_qgen (B : Rep k G) (m q : ℕ)
    (yr : (Fin ((m + 1) + (q + 1)) → G) → B) (g : Fin (q + 1) → G) (s : Fin (m + 2) → G) :
    (∑ p : Fin (m + 2), (-1 : k) ^ (p : ℕ) •
        Psi B ((m + 1) + (q + 1)) yr
          (@Fin.append (m + 1) (q + 2) G (fun i => (Fin.removeNth p s) i.rev)
            (Fin.partialProd g)))
      = (-1 : k) ^ (m + 1) •
          (Psi B (m + 2)
              ((inhomogeneousCochains.d B (m + 1)).hom
                (fun u : Fin (m + 1) → G => yr (Fin.append u g)))
              (Fin.snoc (fun i : Fin (m + 2) => s i.rev) (1 : G))
            - (-1 : k) ^ (m + 2) •
                Psi B (m + 1) (fun u : Fin (m + 1) → G => yr (Fin.append u g))
                  (fun i : Fin (m + 2) => s i.rev))  := by
  rw [show (∑ p : Fin (m + 2), (-1 : k) ^ (p : ℕ) •
        Psi B ((m + 1) + (q + 1)) yr
          (@Fin.append (m + 1) (q + 2) G (fun i => (Fin.removeNth p s) i.rev)
            (Fin.partialProd g)))
      = (∑ p : Fin (m + 2), (-1 : k) ^ (p : ℕ) •
          B.ρ ((Fin.removeNth p s) (Fin.last m))
            (yr (Fin.append
                (Fin.snoc
                  (fun j : Fin m =>
                    ((Fin.removeNth p s) (Fin.castSucc j).rev)⁻¹ *
                      (Fin.removeNth p s) (Fin.succ j).rev)
                  (((Fin.removeNth p s) 0)⁻¹))
                g))) from ?_]
  · rw [negDegSeamBoundaryDescent_rawFaceSum_collapse_qgen B m q yr s g]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Psi_append_partialProd_snoc_qgen B m q yr (Fin.removeNth p s) g]

-- `[DecidableEq G]`: bound explicitly in the `port-source` statement (rule 5); the proof only
-- uses it; the statement does not depend on the instance.
set_option linter.unusedDecidableInType false in
-- `hy`: part of the `port-source` statement (rule 5), not used by the proof.
-- Long proof (72 lines), the three questions: (1) necessary? Yes after extraction (115 → under
-- 100): the degree bridge `bridge`, the face sum (now `psi_removeNth_faceSum_partialProd_qgen`),
-- the termwise face match `keyPsi` and the sign of the reversed index (now `neg_one_pow_val_rev`).
-- (2) lemma to extract? Done (the two lemmas named); `bridge` and `keyPsi` are specific to the
-- `finCongr` recast of `y`. (3) suboptimal or circular? No.
set_option linter.unusedVariables false in
omit [Finite G] in
/-- **General-`q` `hy`-face-matching fibre residual (`x`-block `l`-sum)**
(`profinite-cup-1-1-1-1-3-2-3-4-1-2-1-1-5-1-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p ≤ -2`, deg `q`).  The pure `y`-side combinatorial crux of
STEP 10 of `kernelι_PP_eq_d_targetLiftQGen_faceCollapse_core_xBlock`, isolated
fibrewise after the machine-checked STEPS 5-9 (the `consEquiv` reindex, seam-head
`∑ s0` collapse, identity-face case split, and STEP-9 `hx` correction vanishing
via `tateNegCup_removeNth_xBlock_vanish_cons`) have stripped the RHS `x`/`φ`/`⊗`
and outer-sum bookkeeping.  UNLIKE the `q = 0` raw-LHS analogue
(`kernelι_PP_hyFaceMatch_fibre_rawFaces`, whose LHS was already a two-face
difference), the general-`q` LHS is the FULL alternating `x`-block `l`-sum of the
degree-`(m+2)+q` homogeneous cochain `Psi B ((m+2)+q) y` on the
`Fin.append (cons t τ).rev (partialProd g)` face, with the `castAdd (q+2) l`
drop.  What remains is the genuine `hy` usage: this `l`-sum equals the closed
two-`Psi` capped-differential (`d`) form on the degree-bridge recast `yr`
(`yr = fun gg => y (gg ∘ finCongr ((m+2)+q = (m+1)+(q+1)))`).  Faithful; consumes
`hy`.  Cite `PP-ROUTE-CANONICAL-DECISION.md`, `FACESUM-REFUTATION.md`, and the C2
gate `profinite-cup-1-1-1-1-3-2-3-4-1-1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, deg q): hy x-block l-sum face match (gen q)
theorem kernelι_PP_hyFaceMatch_fibre_lSum_qgen (B : Rep k G) [DecidableEq G]
    (m q : ℕ) [NeZero q]
    (y : (Fin ((m + 2) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + q) y = 0)
    (yr : (Fin ((m + 1) + (q + 1)) → G) → B)
    (hyr : yr = fun gg : Fin ((m + 1) + (q + 1)) → G =>
      y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i)))
    (g : Fin (q + 1) → G) (t : G) (τ : Fin (m + 1) → G) :
    (-((-1 : k) ^ (m + 1 + 1) • ∑ l : Fin (m + 2), (-1 : k) ^ (l : ℕ) •
        (Psi B ((m + 2) + q) y)
          (fun j => (Fin.append
                (fun a => (Fin.cons t τ : Fin (m + 2) → G) a.rev) (Fin.partialProd g))
            ((Fin.castAdd (q + 2) l).succAbove j))))
      = (-1 : k) ^ (m + 1) •
          (Psi B (m + 2)
              ((inhomogeneousCochains.d B (m + 1)).hom
                (fun u : Fin (m + 1) → G => yr (Fin.append u g)))
              (Fin.snoc (fun i : Fin (m + 2) => (Fin.cons t τ : Fin (m + 2) → G) i.rev) (1 : G))
            - (-1 : k) ^ (m + 2) •
                Psi B (m + 1) (fun u : Fin (m + 1) → G => yr (Fin.append u g))
                  (fun i : Fin (m + 2) => (Fin.cons t τ : Fin (m + 2) → G) i.rev)) := by
  classical
  -- STEP-10 identity (blueprint cup:tate-explicit, Prop. 2.14, p ≤ -2, deg q).
  -- This is a pure combinatorial + degree-bridge identity: the `hy`/cocycle content was
  -- already consumed by the parent's `g`-block collapse (STEP 9,
  -- `homogD_appendGBlock_eq_neg`), so `hy` is not needed here; it is kept only for
  -- signature-compatibility with the parent call.
  -- Degree bridge: `Psi` at degree `(m+2)+q` of `y` on a `Fin.cast`-recast tuple equals
  -- `Psi` at degree `(m+1)+(q+1)` of `yr` (same underlying `y`, `finCongr` bridge).
  have bridge : ∀ V : Fin ((m + 1) + (q + 2)) → G,
      Psi B ((m + 2) + q) y
          (fun j => V (Fin.cast (show (m + 2) + (q + 1) = (m + 1) + (q + 2) by omega) j))
        = Psi B ((m + 1) + (q + 1)) yr V := by
    intro V
    rw [hyr]
    simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk]
    have hz : Fin.cast (show (m + 2) + (q + 1) = (m + 1) + (q + 2) by omega)
          (0 : Fin ((m + 2 + q) + 1)) = 0 := by
      apply Fin.ext; simp
    have hc : ∀ i : Fin (m + 2 + q),
        Fin.cast (show (m + 2) + (q + 1) = (m + 1) + (q + 2) by omega) i.castSucc
          = (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i).castSucc :=
      fun i => by apply Fin.ext; simp
    have hs : ∀ i : Fin (m + 2 + q),
        Fin.cast (show (m + 2) + (q + 1) = (m + 1) + (q + 2) by omega) i.succ
          = (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i).succ :=
      fun i => by apply Fin.ext; simp [Fin.val_succ]
    simp only [hz, hc, hs]
  -- Parent STEP 3 (`hface` at `s = cons t τ`): the removeNth `x`-block `Psi yr` sum equals
  -- the closed two-`Psi` capped-differential form.
  have hface := psi_removeNth_faceSum_partialProd_qgen B m q yr g (Fin.cons t τ)
  -- Termwise face match (degree bridge + `succAbove`/`removeNth`/`rev` reindex): the LHS
  -- `x`-block face of `Psi y` at `l` equals the `Psi yr` removeNth face at `l.rev`.
  have keyPsi : ∀ l : Fin (m + 2),
      Psi B ((m + 2) + q) y
          (fun j => (Fin.append
                (fun a => (Fin.cons t τ : Fin (m + 2) → G) a.rev) (Fin.partialProd g))
            ((Fin.castAdd (q + 2) l).succAbove j))
        = Psi B ((m + 1) + (q + 1)) yr
            (@Fin.append (m + 1) (q + 2) G
              (fun i => (Fin.removeNth l.rev (Fin.cons t τ : Fin (m + 2) → G)) i.rev)
              (Fin.partialProd g)) := by
    intro l
    have hB : (fun i : Fin (m + 1) =>
          (fun a => (Fin.cons t τ : Fin (m + 2) → G) a.rev) (l.succAbove i))
        = (fun i : Fin (m + 1) =>
          (Fin.removeNth l.rev (Fin.cons t τ : Fin (m + 2) → G)) i.rev) := by
      funext i
      simp only [Fin.removeNth_apply]
      rw [Fin.succAbove_rev_right, Fin.rev_rev]
    rw [← bridge (@Fin.append (m + 1) (q + 2) G
          (fun i => (Fin.removeNth l.rev (Fin.cons t τ : Fin (m + 2) → G)) i.rev)
          (Fin.partialProd g))]
    refine congrArg (Psi B ((m + 2) + q) y) ?_
    funext j
    rw [congrFun (append_succAbove_castAdd (fun a => (Fin.cons t τ : Fin (m + 2) → G) a.rev)
          (Fin.partialProd g) l) j, hB]
  rw [← hface]
  simp only [keyPsi]
  rw [← Equiv.sum_comp Fin.revPerm
        (fun p : Fin (m + 2) => (-1 : k) ^ (p : ℕ) •
          Psi B ((m + 1) + (q + 1)) yr
            (@Fin.append (m + 1) (q + 2) G
              (fun i => (Fin.removeNth p (Fin.cons t τ : Fin (m + 2) → G)) i.rev)
              (Fin.partialProd g)))]
  simp only [Fin.revPerm_apply]
  have hsign : ∀ l : Fin (m + 2),
      (-1 : k) ^ ((l.rev : Fin (m + 2)) : ℕ) = (-1 : k) ^ (m + 1) * (-1 : k) ^ (l : ℕ) :=
    fun l => neg_one_pow_val_rev (m + 1) l
  simp only [hsign, mul_smul]
  rw [← Finset.smul_sum,
    show (-1 : k) ^ (m + 1 + 1) = -(-1 : k) ^ (m + 1) from by rw [pow_succ]; ring,
    neg_smul, neg_neg]

/-- STEP 9 of `kernelι_PP_eq_d_targetLiftQGen_faceCollapse_core_xBlock` (general-`q` analogue of
`kernelι_PP_rawLHS_correction_eq_zero`): the identity-face correction vanishes, the capped
differential factor being the alternating `removeNth`-face coboundary
(`psi_removeNth_faceSum_partialProd_qgen`) paired against the cocycle `x`
(`tateNegCup_removeNth_xBlock_vanish_cons`). -/
private theorem kernelι_PP_qgen_correction_eq_zero (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x) (q : ℕ)
    (yr : (Fin ((m + 1) + (q + 1)) → G) → B) (g : Fin (q + 1) → G) :
    (∑ s0 : G, ∑ τ : Fin (m + 1) → G,
        φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons s0 τ) ⊗ₜ[k]
          ((-1 : k) ^ (m + 1) •
            (Psi B (m + 2)
                ((inhomogeneousCochains.d B (m + 1)).hom
                  (fun u : Fin (m + 1) → G => yr (Fin.append u g)))
                (Fin.snoc
                  (fun i : Fin (m + 2) => (Fin.cons s0 τ : Fin (m + 2) → G) i.rev) (1 : G))
              - (-1 : k) ^ (m + 2) •
                  Psi B (m + 1) (fun u : Fin (m + 1) → G => yr (Fin.append u g))
                    (fun i : Fin (m + 2) => (Fin.cons s0 τ : Fin (m + 2) → G) i.rev)))))
      = 0 := by
  rw [← tateNegCup_removeNth_xBlock_vanish_cons A B C φ (m + 1) x hx
    (fun c : Fin (m + 1) → G =>
      Psi B ((m + 1) + (q + 1)) yr
        (@Fin.append (m + 1) (q + 2) G (fun i => c i.rev) (Fin.partialProd g)))]
  refine Finset.sum_congr rfl (fun s0 _ => Finset.sum_congr rfl (fun τ _ => ?_))
  rw [psi_removeNth_faceSum_partialProd_qgen B m q yr g (Fin.cons s0 τ)]

-- Long proof (76 lines), the three questions: (1) necessary? Yes after extraction (161 → 76 lines):
-- the general-`q` twin of the raw-`LHS` core, STEPS 1–10. (2) lemma to extract? Done: it shares
-- `negDegSeamLiftCanon_sub_canonSingle_apply` and `hom_ite_tmul` with the `q = 0` cores, and its
-- face sum and correction are `psi_removeNth_faceSum_partialProd_qgen` and
-- `kernelι_PP_qgen_correction_eq_zero`. (3) suboptimal or circular? No.
/-- **General-`q` PP face-collapse core, `x`-block residual** (deliverable of child
`profinite-cup-1-1-1-1-3-2-3-4-1-2-1-1`).  After the genuine lossy `g`-block
face-collapse of `kernelι_PP_eq_d_targetLiftQGen_faceCollapse_core` — which expands
`homogD (ind C) q L`, evaluates at `t`, unfolds the naive lift `L` per `τ'`, and
consumes the entire `hy` second-block (`g`-block) alternating `succAbove` sum via
`homogD_appendGBlock_eq_neg` (+ `homogD_Psi_eq_zero`) — the LHS is left as the
`τ'`-summed **`x`-block** (first-block, `castAdd`) residual, scaled by
`-(-1)^(m+2)`.  What remains (this task) is the complete-resolution reconstruction:
match that `x`-block face residual against the `τ`-summed canonical seam
differential `negDegSeamDiffCanon` (consuming `hx`), together with the degree
bridge `finCongr ((m+2)+q = (m+1)+(q+1))` on the SAME underlying `y`.  This is the
general-`q` analogue of the still-open `q = 0` raw residual
`kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core_rawLHS`; mirror its route
(`negDegSeamDiffCanon_eq_alt_residual`, `negDegSeamBoundaryDescent_rhs_collapse_PP`,
`Psi_append_partialProd_snoc`, `negDegSeamBoundaryDescent_rawFaceSum_collapse`
general-`q` analogues, then the `hy`/`hx` crux).  Cite
`PP-ROUTE-CANONICAL-DECISION.md`, `FACESUM-REFUTATION.md`, and the C2 gate
`profinite-cup-1-1-1-1-3-2-3-4-1-1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, i+N=0, deg q): PP face-collapse x-block
-- residual (gen q)
theorem kernelι_PP_eq_d_targetLiftQGen_faceCollapse_core_xBlock (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) [DecidableEq G] (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (q : ℕ) [NeZero q]
    (y : (Fin ((m + 2) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + q) y = 0)
    (g : Fin (q + 1) → G) (t : G) :
    (∑ τ' : Fin (m + 1) → G,
        φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ') ⊗ₜ[k]
          (-((-1 : k) ^ (m + 1 + 1) • ∑ l : Fin (m + 2), (-1 : k) ^ (l : ℕ) •
            (Psi B ((m + 2) + q) y)
              (fun j => (Fin.append
                    (fun a => (Fin.cons t τ' : Fin (m + 2) → G) a.rev) (Fin.partialProd g))
                ((Fin.castAdd (q + 2) l).succAbove j))))))
      = ∑ τ : Fin (m + 1) → G,
          φ.hom
            ((CFT.Foundations.negDegSeamDiffCanon A m x τ) t
              ⊗ₜ[k] Psi B ((m + 1) + (q + 1))
                  (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                    y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i)))
                (@Fin.append (m + 1) (q + 2) G (fun i => τ i.rev) (Fin.partialProd g))) := by
  have : NeZero (m + 1) := ⟨m.succ_ne_zero⟩
  -- STEP 1 (RHS, machine-checked, consumes `hx`).  Rewrite the section-FREE canonical
  -- seam differential at coordinate `t` into its `ker ν` residual form via sibling -1
  -- (`negDegSeamDiffCanon_eq_alt_residual`): the `negSeamCanonSingle` aggregate
  -- cancels under the alternating `insertNth` sum by the complete-resolution cocycle
  -- relation `hx`.
  simp only [negDegSeamDiffCanon_eq_alt_residual A m x hx]
  -- Fold the RHS `y`-recast (degree bridge `(m+2)+q = (m+1)+(q+1)`) to `yr`.
  set yr : (Fin ((m + 1) + (q + 1)) → G) → B :=
    fun gg : Fin ((m + 1) + (q + 1)) → G =>
      y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i)) with hyr
  -- STEP 2 (RHS, machine-checked).  Reindex the residual double-sum to the single
  -- `s`-sum with the residual paired against the inner alternating `removeNth`
  -- `Psi`-face sum (sibling -2, general-`q` second block `Fin (q+2)`).
  rw [negDegSeamBoundaryDescent_rhs_collapse_PP_qgen A B C φ m q x yr g t]
  -- STEP 3 (RHS, machine-checked).  Eliminate the homogeneous framing `Psi` on the
  -- `Fin.partialProd g` block (sibling -3, `Psi_append_partialProd_snoc_qgen`), then
  -- collapse the inner alternating `removeNth` raw-`y` `p`-face sum into the closed
  -- two-`Psi` capped-cochain differential form (sibling -4,
  -- `negDegSeamBoundaryDescent_rawFaceSum_collapse_qgen`, section-INDEPENDENT).
  have hface := psi_removeNth_faceSum_partialProd_qgen B m q yr g
  simp only [hface]
  -- STEP 4 (x-side, machine-checked).  Evaluate the canonical seam residual at `t` in
  -- CLOSED indicator form: `ind_ρ_apply` + `negSeamCanonSingle = Pi.single 1`,
  -- using only `x`-equivariance (`x.2`) and `(s 0)⁻¹ * t = 1 ↔ s 0 = t`.
  have hxres : ∀ s : Fin (m + 2) → G,
      (CFT.Foundations.negDegSeamLiftCanon A m x s t
          - (CFT.Foundations.negSeamCanonSingle A
              ((x : (Fin (m + 2) → G) → A) s)) t)
        = (if s 0 = t then ((x : (Fin (m + 2) → G) → A) s) else 0)
            - (if t = (1 : G) then ((x : (Fin (m + 2) → G) → A) s) else 0) :=
    fun s => negDegSeamLiftCanon_sub_canonSingle_apply A m x s t
  simp only [hxres]
  -- STEP 5 (RHS, machine-checked reindex).  Reindex the RHS `s`-sum over
  -- `Fin (m+2) → G` by `Fin.consEquiv` (`s = Fin.cons s0 τ`), splitting it into the
  -- seam-head sum `∑ s0 : G` and the fibre sum `∑ τ : Fin (m+1) → G`; the seam-head
  -- indicator `(cons s0 τ) 0 = s0` (`Fin.cons_zero`) aligns the RHS fibre with the
  -- LHS `cons t τ'`.  (General-`q` analogue of the `q = 0` raw-LHS STEP 5.)
  conv_rhs =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 2) => G)),
      Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero]
  -- STEP 6 (algebraic, machine-checked).  Distribute `φ.hom` over the closed
  -- indicator subtraction (`TensorProduct.sub_tmul` + `map_sub` + `hom_ite_tmul`) and split
  -- the RHS double sum into the seam-head term (`if s0 = t`) and the identity-face
  -- term (`if t = 1`) via `Finset.sum_sub_distrib`.
  simp only [TensorProduct.sub_tmul, map_sub, hom_ite_tmul φ, Finset.sum_sub_distrib]
  -- STEP 7 (machine-checked).  Collapse the seam-head term's outer `∑ s0` via the
  -- indicator `if s0 = t` (`Fin.cons_zero` already aligned `(cons s0 τ) 0 = s0`).
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq']
  -- STEP 8 (machine-checked case split).  The identity-face indicator `if t = 1` is
  -- `s0`/`τ`-independent, so it either kills the correction term (`t ≠ 1`) or exposes
  -- the full `∑ s0 ∑ τ` correction (`t = 1`).
  by_cases ht : t = 1
  · simp only [ite_eq_left ht]
    -- STEP 9 (`t = 1`: correction VANISHES via `hx`).  The full `∑ s0 ∑ τ` correction
    -- is the section-carried identity-face `x`-residual paired against the
    -- capped-differential factor; recognise the factor as the alternating
    -- `removeNth`-face coboundary (reverse of siblings -3/-4), reindex
    -- `∑ s0 ∑ τ → ∑ s` (`Fin.consEquiv`), and apply the cocycle–coboundary vanishing
    -- `tateNegCup_removeNth_xBlock_vanish_cons`.
    have hcorr := kernelι_PP_qgen_correction_eq_zero A B C φ m x hx q yr g
    rw [hcorr, sub_zero]
    -- STEP 10 (pointwise `hy` face match): child `...-5-1-1`.
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine congrArg
      (fun z : B => φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ) ⊗ₜ[k] z)) ?_
    exact kernelι_PP_hyFaceMatch_fibre_lSum_qgen B m q y hy yr hyr g t τ
  · -- `t ≠ 1`: the correction vanishes; match `∑ τ φ.hom (x (cons t τ) ⊗ Ydiff)`
    -- against the LHS `x`-block `l`-sum via the STEP-10 child.
    simp only [ite_eq_right ht, Finset.sum_const_zero, sub_zero]
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine congrArg
      (fun z : B => φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ) ⊗ₜ[k] z)) ?_
    exact kernelι_PP_hyFaceMatch_fibre_lSum_qgen B m q y hy yr hyr g t τ

-- Long proof (82 lines), the three questions: (1) necessary? Yes: the `g`-block collapse expands
-- `Phi`/`homogD`, evaluates at `t`, unfolds the naive lift per coface (`hc`), consumes `hy` through
-- `homogD_appendGBlock_eq_neg` (`perτ'`, `collapse`) and hands the `x`-block over. (2) lemma to
-- extract? `hc` and `perτ'` are per-index computations of this expansion; the `x`-block residual is
-- already the separate lemma `…_xBlock`. (3) suboptimal or circular? No.
/-- **General-`q` PP face-collapse core** (genuine combinatorial residual of
`kernelι_PP_eq_d_targetLiftQGen`; deliverable of child
`profinite-cup-1-1-1-1-3-2-3-4-1-2-1`).  The general-degree analogue of
`kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core`: after the RHS `∂^q u` has been
reduced to `Phi (ind C) (q+1) (homogD (ind C) q L)` (via `Phi_homogD` +
`isHomogeneous_negDegSeamNaiveLift`, `L = negDegSeamNaiveLift … m q x (Psi …)`) and
the LHS `kernel.ι ∘ PP` unfolded to the `τ`-summed section-FREE canonical-seam
`W`-form (via `PhiPsi_qgen_eq_Psi_append` + `shiftDownPairingLeft_kernelι_apply` +
`negDegSeamPullbackCanon_spec`), the two reduced forms agree.  This is the
`(q+2)`-face alternating-sum generalization of the `q = 0` two-face difference
`kernelι_PP_eq_d_targetLift0Gen_faceCollapse_core`; the `Psi`-arg carries the
degree bridge `finCongr ((m+2)+q = (m+1)+(q+1))` on the SAME underlying `y` (see
the main theorem's DEGREE BRIDGE note).  Cite `PP-ROUTE-CANONICAL-DECISION.md`,
`FACESUM-REFUTATION.md`, and the C2 gate `profinite-cup-1-1-1-1-3-2-3-4-1-1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, i+N=0, deg q): PP face-collapse core (gen q)
theorem kernelι_PP_eq_d_targetLiftQGen_faceCollapse_core (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (q : ℕ) [NeZero q]
    (y : (Fin ((m + 2) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + q) y = 0)
    (g : Fin (q + 1) → G) (t : G) :
    Phi (ind C) (q + 1)
        (homogD (ind C) q
          (negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A)
            (Psi B ((m + 2) + q) y))) g t
      = ∑ τ : Fin (m + 1) → G,
          φ.hom
            ((CFT.Foundations.negDegSeamDiffCanon A m x τ) t
              ⊗ₜ[k] Psi B ((m + 1) + (q + 1))
                  (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                    y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i)))
                (@Fin.append (m + 1) (q + 2) G (fun i => τ i.rev) (Fin.partialProd g))) := by
  classical
  -- `Ψ y` is a homogeneous cocycle: `homogD (Ψ y) = 0` (from `d y = 0`, `Psi_d`).
  have hPsizero : homogD B ((m + 2) + q) (Psi B ((m + 2) + q) y) = 0 :=
    homogD_Psi_eq_zero B ((m + 2) + q) y hy
  -- **Genuine lossy `g`-block collapse.**  Expand `Phi`/`homogD`, evaluate at `t`,
  -- unfold the naive lift `L` per `i` (`negDegSeamNaiveLift_apply`), and reindex the
  -- second-block `succAbove`-drop through `Fin.append` (`append_succAbove_natAdd`).
  -- Per coface index `c`: push the `t`-evaluation through the `ind C`-smul (this is
  -- `rfl`, since `ind C = Map(G,–)` carries the pointwise module structure), unfold
  -- the naive lift `L` (`negDegSeamNaiveLift_apply`), and reindex the second-block
  -- `succAbove`-drop through `Fin.append` (`append_succAbove_natAdd`).  Done as an
  -- explicit summand rewrite rather than `simp only [Pi.smul_apply, …]`, which stalls
  -- because `Pi.smul_apply` cannot see the `ind C` smul as a `Pi` smul syntactically.
  have hc : ∀ c : Fin (q + 2),
      ((-1 : k) ^ (c : ℕ) • negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A)
            (Psi B ((m + 2) + q) y) (fun j => Fin.partialProd g (c.succAbove j))) t
        = (-1 : k) ^ (c : ℕ) • ∑ τ' : Fin (m + 1) → G,
            φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ') ⊗ₜ[k]
              (Psi B ((m + 2) + q) y)
                (fun j => (Fin.append
                      (fun a => (Fin.cons t τ' : Fin (m + 2) → G) a.rev) (Fin.partialProd g))
                  ((Fin.natAdd (m + 1 + 1) c).succAbove j))) := by
    intro c
    rw [show ((-1 : k) ^ (c : ℕ) • negDegSeamNaiveLift A B C φ m q
              (x : (Fin (m + 2) → G) → A) (Psi B ((m + 2) + q) y)
              (fun j => Fin.partialProd g (c.succAbove j))) t
          = (-1 : k) ^ (c : ℕ) • (negDegSeamNaiveLift A B C φ m q
              (x : (Fin (m + 2) → G) → A) (Psi B ((m + 2) + q) y)
              (fun j => Fin.partialProd g (c.succAbove j)) t) from rfl,
      negDegSeamNaiveLift_apply]
    exact congrArg (fun z => (-1 : k) ^ (c : ℕ) • z)
      (Finset.sum_congr rfl (fun τ' _ =>
        congrArg (fun z => φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ') ⊗ₜ[k] z))
          (congrArg (Psi B ((m + 2) + q) y)
            (CFT.Cup.append_succAbove_natAdd
              (fun a => (Fin.cons t τ' : Fin (m + 2) → G) a.rev) (Fin.partialProd g) c))))
  simp only [Phi, homogD, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl (fun c _ => hc c)) ?_
  -- Move the `τ'`-sum outermost and collect the `i`-sum inside the tensor.
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  -- Per `τ'`: pull `φ`/`x` out of the `i`-sum, then consume the entire `hy`
  -- second-block alternating sum via `homogD_appendGBlock_eq_neg`, leaving the
  -- `x`-block (`castAdd`) residual scaled by `-(-1)^(m+2)`.
  have perτ' : ∀ τ' : Fin (m + 1) → G,
      (∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) •
          φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ') ⊗ₜ[k]
            (Psi B ((m + 2) + q) y)
              (fun j => (Fin.append
                    (fun a => (Fin.cons t τ' : Fin (m + 2) → G) a.rev) (Fin.partialProd g))
                ((Fin.natAdd (m + 1 + 1) i).succAbove j))))
        = φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ') ⊗ₜ[k]
            ∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) • (Psi B ((m + 2) + q) y)
              (fun j => (Fin.append
                    (fun a => (Fin.cons t τ' : Fin (m + 2) → G) a.rev) (Fin.partialProd g))
                ((Fin.natAdd (m + 1 + 1) i).succAbove j))) := by
    intro τ'
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [TensorProduct.tmul_smul, map_smul]
  have collapse :
      (∑ τ' : Fin (m + 1) → G, ∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) •
          φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ') ⊗ₜ[k]
            (Psi B ((m + 2) + q) y)
              (fun j => (Fin.append
                    (fun a => (Fin.cons t τ' : Fin (m + 2) → G) a.rev) (Fin.partialProd g))
                ((Fin.natAdd (m + 1 + 1) i).succAbove j))))
        = ∑ τ' : Fin (m + 1) → G,
            φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ') ⊗ₜ[k]
              (-((-1 : k) ^ (m + 1 + 1) • ∑ l : Fin (m + 2), (-1 : k) ^ (l : ℕ) •
                (Psi B ((m + 2) + q) y)
                  (fun j => (Fin.append
                        (fun a => (Fin.cons t τ' : Fin (m + 2) → G) a.rev) (Fin.partialProd g))
                    ((Fin.castAdd (q + 2) l).succAbove j))))) :=
    Finset.sum_congr rfl (fun τ' _ => (perτ' τ').trans
      (congrArg (fun z => φ.hom ((x : (Fin (m + 2) → G) → A) (Fin.cons t τ') ⊗ₜ[k] z))
        (CFT.Cup.homogD_appendGBlock_eq_neg B (m + 1) q (Psi B ((m + 2) + q) y) hPsizero
          (Fin.append (fun a => (Fin.cons t τ' : Fin (m + 2) → G) a.rev) (Fin.partialProd g)))))
  rw [collapse]
  -- Remaining `x`-block / `hx` reconstruction, deferred to the child task.
  exact kernelι_PP_eq_d_targetLiftQGen_faceCollapse_core_xBlock A B C φ m x hx q y hy g t

-- Long proof (88 lines), the three questions: (1) necessary? Yes: general-`q` analogue of
-- `kernelι_PP_eq_d_targetLift0Gen` (homogeneity `hL`, the two reductions `hRHS`/`hLHS`, then the
-- face-collapse core). (2) lemma to extract? The halves are specific to the degree; see the `q = 0`
-- twin. (3) suboptimal or circular? No.
/-- **General-`q` (`q ≥ 1`) PP DESCENT identity, section-FREE canonical form**
(statement scaffold; deliverable of `profinite-cup-1-1-1-1-3-2-3-4-1-1-1-1`,
proof deferred to `profinite-cup-1-1-1-1-3-2-3-4-1-2`).

The general-`q` analogue of `kernelι_PP_eq_d_targetLift0Gen`, one Tate degree up:
with the SAME degree-`q` lift `u = negDegSeamTargetLiftQGen` (section-free, built
from the outer `x`), the inhomogeneous differential `∂^q u` equals
`kernel.ι (normHom C) ∘ PP` where `PP` is the genuine `Phi`/`Psi` degree-`(q+1)`
cocycle built from the section-FREE canonical seam pullback
`negDegSeamPullbackCanon` (ROUTE (i); the arbitrary-section form was refuted
section-dependent at `q = 0, 1`, `ROUTE2-C2-PROBE-qgen.py`; the canonical form
PASSES the C2 gate section-freely, `tasks/sources/ROUTE2-CANON-PASS.py`).

DEGREE BRIDGE.  The naive-lift `u`-slot forces `y` at domain `Fin ((m+2)+q)`
(`Psi B ((m+2)+q) y`), while the DESCENT's `tateNegCupCochain … (m+1) (q+1)`
requires a `Psi`-arg at `Fin ((m+1)+(q+1))`.  For symbolic `q` these are NOT
defeq (the mismatch is `Nat.succ_add`, a THEOREM), so the `Psi`-arg is recast
onto the SAME underlying `y` via `finCongr` on the reversed inner index
(`(m+2)+q = (m+1)+(q+1)`, both `m+q+2`).  This exact form is pinned against
`lake build` here; the general-`q` DESCENT worker must keep it byte-identical
with the SNAKE assembly consumer.

Cite `PP-ROUTE-CANONICAL-DECISION.md`, `FACESUM-REFUTATION.md`, and the C2 gate
`profinite-cup-1-1-1-1-3-2-3-4-1-1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n≥2, deg q): CORRECTED
-- general-q descent (canon)
theorem kernelι_PP_eq_d_targetLiftQGen (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G] (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (q : ℕ) [NeZero q]
    (y : (Fin ((m + 2) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + q) y = 0) :
    (kernel.ι (normHom C)).hom ∘
        (Phi (CFT.Foundations.shiftDown C) (q + 1)
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
            (CFT.Foundations.negDegSeamPullbackCanon A m x hx :
              (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁)
            (Psi B ((m + 1) + (q + 1))
              (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i))))))
      = (groupCohomology.inhomogeneousCochains (ind C)).d q (q + 1)
          (negDegSeamTargetLiftQGen A B C φ m x hx q y hy) := by
  classical
  funext g
  -- **RHS reduction**: `∂^q u = Phi (ind C) (q+1) (homogD (ind C) q L)` via `d_def`
  -- + `Phi_homogD` (homogeneity of `L = negDegSeamNaiveLift … m q x (Psi …)` from
  -- `isHomogeneous_negDegSeamNaiveLift`).
  have hL : IsHomogeneous (ind C)
      (negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A)
        (Psi B ((m + 2) + q) y)) :=
    isHomogeneous_negDegSeamNaiveLift A B C φ m q x y
  have hRHS : (groupCohomology.inhomogeneousCochains (ind C)).d q (q + 1)
        (negDegSeamTargetLiftQGen A B C φ m x hx q y hy) g
      = Phi (ind C) (q + 1)
          (homogD (ind C) q
            (negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A)
              (Psi B ((m + 2) + q) y))) g := by
    have hlift : negDegSeamTargetLiftQGen A B C φ m x hx q y hy
        = Phi (ind C) q
            (negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A)
              (Psi B ((m + 2) + q) y)) := rfl
    have hdd : (groupCohomology.inhomogeneousCochains (ind C)).d q (q + 1)
        = inhomogeneousCochains.d (ind C) q :=
      groupCohomology.inhomogeneousCochains.d_def (ind C) q
    have hph : inhomogeneousCochains.d (ind C) q
          (Phi (ind C) q
            (negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A)
              (Psi B ((m + 2) + q) y)))
        = Phi (ind C) (q + 1)
            (homogD (ind C) q
              (negDegSeamNaiveLift A B C φ m q (x : (Fin (m + 2) → G) → A)
                (Psi B ((m + 2) + q) y))) :=
      (Phi_homogD (ind C) q _ hL).symm
    rw [hlift, hdd, hph]
  -- **LHS reduction**: unfold `kernel.ι ∘ PP` to the τ-summed canonical seam
  -- `W`-form via `PhiPsi_qgen_eq_Psi_append` + `shiftDownPairingLeft_kernelι_apply`
  -- + `negDegSeamPullbackCanon_spec`.
  have hLHS : (kernel.ι (normHom C)).hom
        (Phi (CFT.Foundations.shiftDown C) (q + 1)
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
            (CFT.Foundations.negDegSeamPullbackCanon A m x hx :
              (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁)
            (Psi B ((m + 1) + (q + 1))
              (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i))))) g)
      = fun t : G => ∑ τ : Fin (m + 1) → G,
          φ.hom
            ((CFT.Foundations.negDegSeamDiffCanon A m x τ) t
              ⊗ₜ[k] Psi B ((m + 1) + (q + 1))
                  (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                    y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i)))
                (@Fin.append (m + 1) (q + 2) G (fun i => τ i.rev) (Fin.partialProd g))) := by
    rw [show Phi (CFT.Foundations.shiftDown C) (q + 1)
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
            (CFT.Foundations.negDegSeamPullbackCanon A m x hx :
              (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁)
            (Psi B ((m + 1) + (q + 1))
              (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i))))) g
        = ∑ τ : Fin (m + 1) → G,
            (shiftDownPairingLeft A B C φ).hom
              ((CFT.Foundations.negDegSeamPullbackCanon A m x hx :
                  (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁) τ
                ⊗ₜ[k] Psi B ((m + 1) + (q + 1))
                    (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                      y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i)))
                  (@Fin.append (m + 1) (q + 2) G (fun i => τ i.rev) (Fin.partialProd g)))
      from congrFun (PhiPsi_qgen_eq_Psi_append (CFT.Foundations.shiftDown A) B
        (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
        (CFT.Foundations.negDegSeamPullbackCanon A m x hx :
          (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁)
        (Psi B ((m + 1) + (q + 1))
          (fun gg : Fin ((m + 1) + (q + 1)) → G =>
            y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i))))) g]
    funext t
    rw [map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [shiftDownPairingLeft_kernelι_apply]
    congr 2
    rw [show (kernel.ι (normHom A)).hom
          ((CFT.Foundations.negDegSeamPullbackCanon A m x hx :
              (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁) τ)
          = CFT.Foundations.negDegSeamDiffCanon A m x τ from
        CFT.Foundations.negDegSeamPullbackCanon_spec A m x hx τ]
  rw [Function.comp_apply, hLHS, hRHS]
  funext t
  exact (kernelι_PP_eq_d_targetLiftQGen_faceCollapse_core A B C φ m x hx q y hy g t).symm

/-- **General-`q` (`q ≥ 1`) PP snake crux** (SNAKE assembly; deliverable of
`profinite-cup-1-1-1-1-3-2-3-4-1`).  The general-degree analogue of
`tateδ_shiftDown_tateNegClass_cup_q0_snake` (`:8152`), one Tate degree family up
(`q ≥ 1`).  It packages the three snake ingredients for the `p ≤ -2` target seam:
the degree-`q` target lift `u = negDegSeamTargetLiftQGen` (the `Phi`/`Psi` naive
lift built from the outer `x`), the genuine degree-`(q+1)` `Phi`/`Psi` cocycle
`xB = PP` (section-FREE canonical seam `negDegSeamPullbackCanon`), and the class
equality (here `rfl`, since `xB` IS the reference cocycle).  The LIFT clause is
`normHom_negDegSeamTargetLiftQGen`; the DESCENT clause `kernel.ι(normHom C) ∘ xB
= ∂^q u` is `kernelι_PP_eq_d_targetLiftQGen`.

The `Psi`-arg degree bridge (`finCongr ((m+2)+q = (m+1)+(q+1))` on the SAME `y`)
is kept BYTE-IDENTICAL to `kernelι_PP_eq_d_targetLiftQGen`, as required by the
glue `profinite-cup-1-1-1-1-3-2-3-4`.  Cite `PP-ROUTE-CANONICAL-DECISION.md`,
`FACESUM-REFUTATION.md`, and the C2 gate `profinite-cup-1-1-1-1-3-2-3-4-1-1`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=0, n=m+2, deg q): PP snake crux
-- (gen q)
theorem tateδ_shiftDown_tateNegClass_cup_qgen_snake (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C) (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (q : ℕ) [NeZero q]
    (y : (Fin ((m + 2) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + q) y = 0)
    (hcoc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1)
        (Phi (CFT.Foundations.shiftDown C) (q + 1)
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
            (CFT.Foundations.negDegSeamPullbackCanon A m x hx :
              (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁)
            (Psi B ((m + 1) + (q + 1))
              (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega)
                  i)))))) = 0) :
    ∃ (u : (Fin q → G) → ind C)
      (xB : (Fin (q + 1) → G) → CFT.Foundations.shiftDown C)
      (hxBc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1) xB = 0),
      (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f q u
          = Phi C q
              (tateNegCupCochain A B C φ (m + 2) q (x : (Fin (m + 2) → G) → A)
                (Psi B ((m + 2) + q) y))
        ∧ (kernel.ι (normHom C)).hom ∘ xB
            = (groupCohomology.inhomogeneousCochains (ind C)).d q (q + 1) u
        ∧ tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1) xB hxBc
            = tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1)
                (Phi (CFT.Foundations.shiftDown C) (q + 1)
                  (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                    (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
                    (CFT.Foundations.negDegSeamPullbackCanon A m x hx :
                      (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁)
                    (Psi B ((m + 1) + (q + 1))
                      (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                        y (fun i => gg (finCongr
                          (show (m + 2) + q = (m + 1) + (q + 1) by omega) i))))))
                hcoc := by
  classical
  -- `u`: the general-`q` boundary target lift; `xB := PP`, the genuine `Phi`/`Psi`
  -- degree-`(q+1)` cocycle; `hxBc = hcoc`; class clause `rfl`.
  refine ⟨negDegSeamTargetLiftQGen A B C φ m x hx q y hy,
    Phi (CFT.Foundations.shiftDown C) (q + 1)
      (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
        (CFT.Foundations.negDegSeamPullbackCanon A m x hx :
          (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁)
        (Psi B ((m + 1) + (q + 1))
          (fun gg : Fin ((m + 1) + (q + 1)) → G =>
            y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i))))),
    hcoc, ?_, ?_, rfl⟩
  · -- LIFT identity (1): `normHom C ∘ u = Phi C q (tateNegCupCochain … (Psi …))`.
    exact normHom_negDegSeamTargetLiftQGen A B C φ m x hx q y hy
  · -- DESCENT identity (2): the general-`q` PP-form descent, section-FREE canonical.
    exact kernelι_PP_eq_d_targetLiftQGen A B C φ m x hx q y hy

/-- **Target-seam `TateCohomology.δ` identity for `tateNegCupCochain`, `p ≤ -2`, general `n`,
general target Tate degree `q ≥ 1`** (deliverable (c) of
`profinite-cup-1-1-1-1-3-2-3-4`; blueprint `cup:tate-explicit`, Prop. 2.14 case
`p ≤ -2`).  The general-`n`, general-`q` analogue of
`tateNegOneCupCochain_tateδ_target` (the `p = -1` template) and the one-degree-up
analogue of the `q = 0` boundary `tateδ_shiftDown_tateNegClass_cup_q0`
(`CFT/Cup/TateNegCupClass.lean`).

Through the target first-slot dimension-shift short exact sequence
`SC = shiftDownShortComplex C` (`0 → shiftDown C → Ind_G C →[ν] C → 0`), the Tate
connecting map `TateCohomology.δ hSC q : Ĥ^q(C) → Ĥ^{q+1}(shiftDown C)` sends the
`tateCocycleClass` of the source Phi/Psi ("PP") explicit cup cochain
`Phi C q (tateNegCupCochain A B C φ (m+2) q x (Psi B ((m+2)+q) y))` to the
`tateCocycleClass` of the `shiftDownPairingLeft`-pushed PP cup cochain built from
the section-FREE canonical seam-shifted first slot
`x' = negDegSeamPullbackCanon A m x hx` and the same second slot `y` (recast
across the degree bridge `(m+2)+q = (m+1)+(q+1)` via `finCongr`), with the
degree `eqToHom` bridge `((q+1:ℕ):ℤ) = (q:ℤ)+1`.

CORRECTED PP ROUTE (the original pure-`x` descent route is REFUTED — see
`tasks/sources/FACESUM-REFUTATION.md` and the `profinite-cup-seamdescent-redesign`
line): both sides carry the SAME section-dependent canonical first slot, so the
section-dependence that killed the pure-`x` pointwise descent cancels.

MACHINE-CHECKED REDUCTION.  The snake half (lift `u`, LIFT identity, DESCENT
`kernel.ι ∘ PP = ∂u`) is discharged by the general-`q` PP snake crux
`tateδ_shiftDown_tateNegClass_cup_qgen_snake` (deliverable of
`profinite-cup-1-1-1-1-3-2-3-4-1`), fed to the positive-seam connecting-map
template `tateδ_tateCocycleClass` (needs `[NeZero q]`), followed by the snake's
class equality that descends `xB` onto the genuine PP cochain.  The two class
cocycle witnesses `hcocycle` (source) and `hcoc` (target) are the same side-facts
the crux and template already require. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, general q ≥ 1): target seam
theorem tateNegCupCochain_tateδ_target (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C) (m : ℕ) [NeZero (m + 1)]
    (x : Rep.EquivariantValueFun A (Fin (m + 2) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
    (q : ℕ) [NeZero q]
    (y : (Fin ((m + 2) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((m + 2) + q) y = 0)
    (hcocycle : inhomogeneousCochains.d C q
        (Phi C q
          (tateNegCupCochain A B C φ (m + 2) q (x : (Fin (m + 2) → G) → A)
            (Psi B ((m + 2) + q) y))) = 0)
    (hcoc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1)
        (Phi (CFT.Foundations.shiftDown C) (q + 1)
          (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
            (CFT.Foundations.negDegSeamPullbackCanon A m x hx :
              (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁)
            (Psi B ((m + 1) + (q + 1))
              (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                y (fun i =>
                  gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i)))))) = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) (q : ℤ)).hom
        (tateCocycleClass C q
          (Phi C q
            (tateNegCupCochain A B C φ (m + 2) q (x : (Fin (m + 2) → G) → A)
              (Psi B ((m + 2) + q) y)))
          hcocycle)
      = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
          (show ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 by push_cast; ring))).hom
          (tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1)
            (Phi (CFT.Foundations.shiftDown C) (q + 1)
              (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                (shiftDownPairingLeft A B C φ) (m + 1) (q + 1)
                (CFT.Foundations.negDegSeamPullbackCanon A m x hx :
                  (Fin (m + 1) → G) → (shiftDownShortComplex A).X₁)
                (Psi B ((m + 1) + (q + 1))
                  (fun gg : Fin ((m + 1) + (q + 1)) → G =>
                    y (fun i => gg (finCongr (show (m + 2) + q = (m + 1) + (q + 1) by omega) i))))))
            hcoc) := by
  classical
  have hSC := shiftDownShortComplex_shortExact C
  have hdeg : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
  obtain ⟨u, xB, hxBc, hu, hxB, heq⟩ :=
    tateδ_shiftDown_tateNegClass_cup_qgen_snake A B C φ m x hx q y hy hcoc
  -- Positive-seam connecting-map template at Tate degree `q` (`C = SC.X₃`,
  -- `shiftDown C = SC.X₁` definitionally); the term is coerced to the `C` /
  -- `shiftDown C` forms by defeq so the subsequent `rw`s match syntactically.
  have htmpl : (TateCohomology.δ (shiftDownShortComplex_shortExact C) (q : ℤ)).hom
        (tateCocycleClass C q
          (Phi C q
            (tateNegCupCochain A B C φ (m + 2) q (x : (Fin (m + 2) → G) → A)
              (Psi B ((m + 2) + q) y)))
          hcocycle)
      = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C)) hdeg)).hom
          (tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1) xB hxBc) :=
    tateδ_tateCocycleClass hSC q
      (Phi C q
        (tateNegCupCochain A B C φ (m + 2) q (x : (Fin (m + 2) → G) → A)
          (Psi B ((m + 2) + q) y))) hcocycle u hu xB hxB hxBc
  -- Descend `xB` onto the genuine PP cochain via the snake's class equality `heq`.
  rw [htmpl, heq]

/-! ## The explicit Tate cup formula, `p ≤ -2` branch (relocated)

See the note near the top of this file: `tateCup_explicit_pNeg` is proved here, at
the end of the module, because its induction consumes the `shiftDown` transport
ingredients (`tateCup_shiftDown_delta_left_negSucc`, `tateδ_shiftDown_tateNegClass`,
`tateNegCupCochain_tateδ_target`) declared above. -/

omit [Finite G] in
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): cocycle recast helper.
-- Reindexing an inhomogeneous cochain along a length equality `h : a = b`
-- (via `finCongr`) preserves the cocycle condition; used to move the second
-- Tate cup slot from length `a` to length `b` in the induction step.
theorem inhomogeneousCochains_d_finCongr_recast (B : Rep k G) {a b : ℕ} (h : a = b)
    (y : (Fin a → G) → B) (hy : inhomogeneousCochains.d B a y = 0) :
    inhomogeneousCochains.d B b (fun gg => y (fun i => gg (finCongr h i))) = 0 := by
  subst h; simpa using hy

-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): second-slot length recast.
/-- Recast the second slot of a Tate cup along a length equality `h : a = b`:
the cup on the degree-`a` cocycle class of `y` equals (up to the degree
`eqToHom`) the cup on the degree-`b` class of the `finCongr`-reindexed `y'`.
Bridges the `tateCup_shiftDown_delta_left_negSucc` output length
`(((m+1)+1)+1)+q` to the induction-hypothesis / target-seam length
`((m+1)+1)+(q+1)`. -/
theorem tateCup_secondSlot_lenRecast (X B Z : Rep k G) (ψ : X ⊗ B ⟶ Z) (p : ℤ) {a b : ℕ}
    [NeZero a] [NeZero b] (h : a = b)
    (cls : tateCohomology X p) (y : (Fin a → G) → B)
    (hy : inhomogeneousCochains.d B a y = 0)
    (y' : (Fin b → G) → B) (hy' : inhomogeneousCochains.d B b y' = 0)
    (hyy : y' = fun gg => y (fun i => gg (finCongr h i))) :
    (tateCup X B Z ψ p (a : ℤ)).hom (cls ⊗ₜ[k] tateCocycleClass B a y hy)
      = (eqToHom (congrArg (tateCohomology Z)
          (show p + (b : ℤ) = p + (a : ℤ) by rw [h]))).hom
          ((tateCup X B Z ψ p (b : ℤ)).hom
            (cls ⊗ₜ[k] tateCocycleClass B b y' hy')) := by
  subst hyy
  subst h
  simp

-- Long proof (53 lines), the three questions: (1) necessary? Yes: the norm sum of the canonical
-- pull-back is computed through the expansion of `negDegSeamDiffCanon` (`expand`, `hcore`), a
-- reindexing (`hswap`) and injectivity of `f` (`hinj`). (2) lemma to extract? No closed step has a
-- second consumer. (3) suboptimal or circular? No.
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): norm-kernel witness
-- for the canonical seam pullback at n = 0.  The seam differential's `G`-sum vanishes
-- (`negDegSeamDiffCanon` is `ν`-closed and the two coface blocks cancel by `Fin.sum_comm`),
-- and injectivity of `SA.f = kernel.ι (ν)` transports this to the pullback value.
theorem negDegSeamPullbackCanon_zero_norm_sum (A : Rep k G) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x) :
    ∑ σ : G, (shiftDownShortComplex A).X₁.ρ σ
        ((CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
            (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G))) = 0 := by
  have hkey2 : ∀ h σ : G,
      CFT.Foundations.negDegSeamLiftCanon A 0 x (Fin.insertNth 0 h (fun _ => σ))
        = CFT.Foundations.negDegSeamLiftCanon A 0 x (Fin.insertNth 1 σ (fun _ => h)) := by
    intro h σ
    have l0 : (Fin.insertNth 0 h (fun _ => σ) : Fin 2 → G) = ![h, σ] := by
      rw [Fin.insertNth_zero']; funext i; fin_cases i <;> rfl
    have l1 : (Fin.insertNth 1 σ (fun _ => h) : Fin 2 → G) = ![h, σ] := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.insertNth_last']
      funext i; fin_cases i <;> rfl
    rw [l0, l1]
  have hswap :
      (∑ σ : G, ∑ h : G,
          CFT.Foundations.negDegSeamLiftCanon A 0 x (Fin.insertNth 0 h (fun _ => σ)))
        = (∑ σ : G, ∑ h : G,
            CFT.Foundations.negDegSeamLiftCanon A 0 x (Fin.insertNth 1 h (fun _ => σ))) := by
    have e1 :
        (∑ σ : G, ∑ h : G,
            CFT.Foundations.negDegSeamLiftCanon A 0 x (Fin.insertNth 0 h (fun _ => σ)))
          = (∑ σ : G, ∑ h : G,
              CFT.Foundations.negDegSeamLiftCanon A 0 x (Fin.insertNth 1 σ (fun _ => h))) :=
      Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun h _ => hkey2 h σ
    rw [e1, Finset.sum_comm]
  have expand : ∀ σ : G, CFT.Foundations.negDegSeamDiffCanon A 0 x (fun _ => σ)
      = (∑ h : G, CFT.Foundations.negDegSeamLiftCanon A 0 x (Fin.insertNth 0 h (fun _ => σ)))
        - (∑ h : G,
            CFT.Foundations.negDegSeamLiftCanon A 0 x (Fin.insertNth 1 h (fun _ => σ))) := by
    intro σ
    rw [CFT.Foundations.negDegSeamDiffCanon, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one, neg_one_smul]
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have hcore : ∑ σ : G, CFT.Foundations.negDegSeamDiffCanon A 0 x (fun _ => σ) = 0 := by
    simp_rw [expand]
    rw [Finset.sum_sub_distrib, hswap, sub_self]
  have hstep : ∀ σ : G,
      (shiftDownShortComplex A).f.hom ((shiftDownShortComplex A).X₁.ρ σ
          ((CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
              (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G))))
        = CFT.Foundations.negDegSeamDiffCanon A 0 x (fun _ => σ) := by
    intro σ
    rw [Rep.hom_comm_apply, CFT.Foundations.negDegSeamPullbackCanon_spec]
    change (CFT.Foundations.ind A).ρ σ
          (CFT.Foundations.negDegSeamDiffCanon A 0 x (fun _ => (1 : G)))
        = CFT.Foundations.negDegSeamDiffCanon A 0 x (fun _ => σ)
    rw [← CFT.Foundations.negDegSeamDiffCanon_equivariant]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  have hinj : Function.Injective (shiftDownShortComplex A).f.hom :=
    (Rep.mono_iff_injective _).1 (shiftDownShortComplex_shortExact A).mono_f
  apply hinj
  rw [map_sum, map_zero]
  simp_rw [hstep]
  exact hcore

-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): n = 0 x-block vanishing.
-- The `l`-sum has a single term whose dropped left index removes the `τ`-block, so the
-- summand is `τ`-independent; pulling the `τ`-sum through `φ` leaves `∑_τ x τ = ∑_h x(·↦h) = 0`
-- (norm-kernel `hxk`).  Replaces `tateNegCup_xBlock_vanish`, whose `insertNth_sum` needs
-- `[NeZero n]` and fails at n = 0.
theorem tateNegCup_xBlock_vanish_zero (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (0 + 1) → G))
    (hxk : ∑ h : G, (x : (Fin (0 + 1) → G) → A) (fun _ => h) = 0)
    (q : ℕ) (y : (Fin ((0 + 1) + (q + 1)) → G) → B) (g' : Fin (q + 2) → G) :
    (∑ τ : Fin (0 + 1) → G, φ.hom ((x : (Fin (0 + 1) → G) → A) τ ⊗ₜ[k]
        ∑ l : Fin (0 + 1), (-1 : k) ^ (l : ℕ) •
          y (fun j => Fin.append (fun a => τ a.rev) g'
            ((Fin.castAdd (q + 2) l).succAbove j)))) = 0 := by
  have hc0 : (Fin.castAdd (q + 2) (0 : Fin (0 + 1))) = (0 : Fin ((0 + 1) + (q + 2))) := by
    apply Fin.ext; simp
  set Y0 : B := y (fun j => g' (Fin.cast (by omega : (0 + 1) + (q + 1) = q + 2) j)) with hY0
  have hterm : ∀ τ : Fin (0 + 1) → G,
      (∑ l : Fin (0 + 1), (-1 : k) ^ (l : ℕ) •
          y (fun j => Fin.append (fun a => τ a.rev) g'
            ((Fin.castAdd (q + 2) l).succAbove j))) = Y0 := by
    intro τ
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rw [hc0, hY0]
    congr 1
    funext j
    rw [Fin.succAbove_zero]
    have hsucc : (j.succ : Fin ((0 + 1) + (q + 2)))
        = Fin.natAdd (0 + 1) (Fin.cast (by omega : (0 + 1) + (q + 1) = q + 2) j) := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_natAdd, Fin.val_cast]
      omega
    rw [hsucc, Fin.append_right]
  simp_rw [hterm]
  rw [← map_sum, ← TensorProduct.sum_tmul]
  have hsum0 : (∑ τ : Fin (0 + 1) → G, (x : (Fin (0 + 1) → G) → A) τ) = 0 := by
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [← hxk]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin (0 + 1)) G) _ _ (fun τ => ?_)
    refine congrArg (fun t => (x : (Fin (0 + 1) → G) → A) t) (funext (fun i => ?_))
    have hi : (Equiv.funUnique (Fin (0 + 1)) G) τ = τ i := by
      simp only [Equiv.funUnique_apply]; congr 1; exact Subsingleton.elim _ _
    rw [hi]
  rw [hsum0, TensorProduct.zero_tmul, map_zero]

-- Long proof (56 lines), the three questions: (1) necessary? Yes: the `q = 0` instance of the two
-- conjuncts of `tateNegCupCochain_isCocycle` (homogeneity, homogeneous cocycle), with the
-- degree-`0` second block. (2) lemma to extract? The general theorem needs `q + 1`; the `q = 0`
-- shape does not instantiate it, so the conjuncts are re-proved. (3) suboptimal or circular? No.
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): n = 0 homogeneous-cocycle
-- lemma, the `[NeZero n]`-free analogue of `tateNegCupCochain_isCocycle` at first index 1.
-- Homogeneity is generic; the cocycle conjunct reuses `homogD_appendGBlock_eq_neg` and
-- closes the residual `x`-block with `tateNegCup_xBlock_vanish_zero`.
theorem tateNegCupCochain_isCocycle_zero (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (0 + 1) → G))
    (hxk : ∑ h : G, (x : (Fin (0 + 1) → G) → A) (fun _ => h) = 0)
    (q : ℕ) (y : (Fin ((0 + 1) + (q + 1)) → G) → B)
    (hyh : CFT.Cup.IsHomogeneous B y)
    (hy : CFT.Cup.homogD B ((0 + 1) + q) y = 0) :
    CFT.Cup.IsHomogeneous C
        (tateNegCupCochain A B C φ (0 + 1) q (x : (Fin (0 + 1) → G) → A) y)
      ∧ CFT.Cup.homogD C q
        (tateNegCupCochain A B C φ (0 + 1) q (x : (Fin (0 + 1) → G) → A) y) = 0 := by
  refine ⟨?_, ?_⟩
  · intro t σ
    simp only [tateNegCupCochain_apply]
    let e : (Fin (0 + 1) → G) ≃ (Fin (0 + 1) → G) :=
      { toFun := fun τ i => t * τ i
        invFun := fun τ i => t⁻¹ * τ i
        left_inv := fun τ => by funext i; simp
        right_inv := fun τ => by funext i; simp }
    rw [map_sum, ← Equiv.sum_comp e
      (fun τ => φ.hom ((x : (Fin (0 + 1) → G) → A) τ ⊗ₜ[k]
        y (Fin.append (fun i => τ i.rev) (fun i => t * σ i))))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have hx2 : (x : (Fin (0 + 1) → G) → A) (e τ) = A.ρ t ((x : (Fin (0 + 1) → G) → A) τ) :=
      x.2 t τ
    set w : Fin (0 + 1 + (q + 1)) → G := Fin.append (fun i => τ i.rev) σ with hw
    have happ : (Fin.append (fun i => (e τ) i.rev) (fun i => t * σ i) :
          Fin (0 + 1 + (q + 1)) → G)
        = fun i => t * w i := by
      funext i
      rw [hw]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]; rfl
      · simp only [Fin.append_right]
    have hyw : y (fun i => t * w i) = B.ρ t (y w) := hyh t w
    change φ.hom ((x : (Fin (0 + 1) → G) → A) (e τ) ⊗ₜ[k]
          y (Fin.append (fun i => (e τ) i.rev) (fun i => t * σ i)))
        = C.ρ t (φ.hom ((x : (Fin (0 + 1) → G) → A) τ ⊗ₜ[k] y w))
    have htp : (A.ρ t ((x : (Fin (0 + 1) → G) → A) τ)) ⊗ₜ[k] (B.ρ t (y w))
        = (A ⊗ B).ρ t ((x : (Fin (0 + 1) → G) → A) τ ⊗ₜ[k] y w) := by
      rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
    rw [hx2, happ, hyw, htp, Rep.hom_comm_apply]
  · funext g'
    simp only [CFT.Cup.homogD, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      tateNegCupCochain_apply, CFT.Cup.append_succAbove_natAdd]
    have perτ : ∀ τ : Fin (0 + 1) → G,
        (∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) •
            φ.hom ((x : (Fin (0 + 1) → G) → A) τ ⊗ₜ[k]
              y (fun j => Fin.append (fun a => τ a.rev) g'
                ((Fin.natAdd (0 + 1) i).succAbove j))))
          = φ.hom ((x : (Fin (0 + 1) → G) → A) τ ⊗ₜ[k]
              ∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) •
                y (fun j => Fin.append (fun a => τ a.rev) g'
                  ((Fin.natAdd (0 + 1) i).succAbove j))) := by
      intro τ
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [TensorProduct.tmul_smul, map_smul]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl (fun τ (_ : τ ∈ Finset.univ) => (perτ τ).trans
      (congrArg (fun z => φ.hom ((x : (Fin (0 + 1) → G) → A) τ ⊗ₜ[k] z))
        (CFT.Cup.homogD_appendGBlock_eq_neg B 0 q y hy
          (Fin.append (fun a => τ a.rev) g'))))).trans ?_
    simp only [TensorProduct.tmul_neg, TensorProduct.tmul_smul, map_neg, map_smul]
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum,
      tateNegCup_xBlock_vanish_zero A B C φ x hxk q y g', smul_zero, neg_zero]

/-- **`n = 0` shiftDown push-pull cocycle witness** for the base-case bridge
(child obligation `profinite-cup-1-1-1-1-3-2-4-1-1-2`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p = -2`, base `n = 1`).

The `hcoc` hypothesis consumed by `tateNegCupCochain_tateδ_target` at `m = 0`: the
inhomogeneous `(q+1)`-cochain obtained by pushing the shiftDown push-pull cup
cochain (`Phi ∘ tateNegCupCochain` at first index `1`, on the canonical seam
pullback `negDegSeamPullbackCanon A 0 x hx`) is an inhomogeneous cocycle.

The general cocycle lemma `tateNegCupCochain_isCocycle` needs `[NeZero n]` at the
first index and FAILS at `n = 0`; per the route this witness must be derived
through the `j = 1` explicit-cochain collapse plus `tateNegOneCupCochain_isCocycle`
(or a fresh `n = 0` cocycle lemma). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): n = 0 shiftDown PP cocycle witness
theorem tateCup_explicit_pNeg_base_bridge_hcoc (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1)
      (CFT.Cup.Phi (CFT.Foundations.shiftDown C) (q + 1)
        (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
          (shiftDownPairingLeft A B C φ) (0 + 1) (q + 1)
          (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
            (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
          (CFT.Cup.Psi B ((0 + 1) + (q + 1))
            (fun gg : Fin ((0 + 1) + (q + 1)) → G =>
              y (fun i =>
                gg (finCongr (show (0 + 2) + q = (0 + 1) + (q + 1) by omega) i)))))) = 0 := by
  have hxk : ∑ h : G,
      ((CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
          (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => h)) = 0 := by
    refine Eq.trans ?_ (negDegSeamPullbackCanon_zero_norm_sum A x hx)
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have he := (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx).2 h
      (fun _ : Fin (0 + 1) => (1 : G))
    rw [show (h • (fun _ : Fin (0 + 1) => (1 : G)) : Fin (0 + 1) → G) = (fun _ => h) from by
      funext i; simp [Pi.smul_apply]] at he
    exact he
  set yr : (Fin ((0 + 1) + (q + 1)) → G) → B :=
    (fun gg : Fin ((0 + 1) + (q + 1)) → G =>
      y (fun i => gg (finCongr (show (0 + 2) + q = (0 + 1) + (q + 1) by omega) i))) with hyr
  have hyr0 : inhomogeneousCochains.d B ((0 + 1) + (q + 1)) yr = 0 :=
    inhomogeneousCochains_d_finCongr_recast B (show (1 + 1) + q = (0 + 1) + (q + 1) by omega) y hy
  have hhom := tateNegCupCochain_isCocycle_zero (CFT.Foundations.shiftDown A) B
    (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ)
    (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx) hxk (q + 1)
    (CFT.Cup.Psi B ((0 + 1) + (q + 1)) yr)
    (CFT.Cup.isHomogeneous_Psi B ((0 + 1) + (q + 1)) yr)
    (CFT.Cup.homogD_Psi_eq_zero B ((0 + 1) + (q + 1)) yr hyr0)
  exact d_Phi_eq_zero_of_isCocycle (CFT.Foundations.shiftDown C) (q + 1) hhom

-- Long proof (57 lines), the three questions: (1) necessary? Yes: the `j = 1` collapse reindexes
-- the `Fin 1`-sum (`Equiv.funUnique`) and identifies the appended tuple `H` with `Fin.cons t
-- (partialProd σ)` coordinatewise (`hHcons`, `hH0`, `hstep`). (2) lemma to extract? The index
-- identities are specific to this tuple. (3) suboptimal or circular? No.
/-- **(a) The `j = 1` explicit-cochain collapse** (child obligation
`profinite-cup-1-1-1-1-3-2-4-1-1-1-1-1`; blueprint `cup:tate-explicit`, Prop. 2.14,
case `p = -2`, base `n = 1`).

Pure `Fin`/`Psi`/`Phi` combinatorics: for the first index `j = 1` the
`Phi ∘ tateNegCupCochain` push–pull cup cochain collapses to a
`tateNegOneCupCochain`-shaped sum.  Unfolding `Phi C (q+1)` (evaluate at
`Fin.partialProd σ`) and `tateNegCupCochain … (0+1) (q+1)`, then reindexing the
sum over `τ : Fin 1 → G` by `τ 0 = t` (`Equiv.funUnique (Fin 1) G`; `Fin.rev` on
`Fin 1` is the identity), the `Psi B ((0+1)+(q+1))` term at
`Fin.append (fun _ => τ) (Fin.partialProd σ)` reads off its head `τ` as the
`B.ρ τ (…)` twist and its increments as the inhomogeneous argument, matching the
`tateNegOneCupCochain` summand `B.ρ t (y' (Fin.cons t⁻¹ σ))` with
`y' = fun gg => y (gg ∘ finCongr hL)`.  Mirrors `PhiPsi_q1_eq_Psi_append` /
`tateNegCupCochain_q0_eq_Psi_partialProd` (first block length `1` here rather than
`m+2`).  The `x`-factor is carried through as the opaque function `xC` (the
seam reconciliation of the first slot is the companion lemma (b)). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): j = 1 explicit-cochain collapse
theorem tateNegOneCupCochain_eq_Phi_tateNegCupCochain_j1
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (q : ℕ)
    (xC : (Fin (0 + 1) → G) → A)
    (y : (Fin ((1 + 1) + q) → G) → B) :
    CFT.Cup.Phi C (q + 1)
        (tateNegCupCochain A B C φ (0 + 1) (q + 1) xC
          (CFT.Cup.Psi B ((0 + 1) + (q + 1))
            (fun gg : Fin ((0 + 1) + (q + 1)) → G =>
              y (fun i => gg (finCongr (show (0 + 2) + q = (0 + 1) + (q + 1) by omega) i)))))
      = fun σ : Fin (q + 1) → G =>
          ∑ t : G, φ.hom (xC (fun _ => t) ⊗ₜ[k]
            B.ρ t (y (fun i =>
              (Fin.cons t⁻¹ σ : Fin (q + 2) → G)
                (finCongr (show (1 + 1) + q = q + 2 by omega) i)))) := by
  funext σ
  change tateNegCupCochain A B C φ (0 + 1) (q + 1) xC
      (CFT.Cup.Psi B ((0 + 1) + (q + 1)) _) (Fin.partialProd σ) = _
  rw [tateNegCupCochain_apply]
  -- Reindex the sum over `τ : Fin 1 → G` by its single value `t = τ 0`.
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) G) _ _ (fun τ => ?_)
  simp only [Equiv.funUnique_apply]
  set t := τ 0 with ht
  have hτ : τ = fun _ => t := by funext i; rw [Fin.fin_one_eq_zero i]
  rw [hτ]
  refine congrArg (fun z => φ.hom (xC (fun _ => t) ⊗ₜ[k] z)) ?_
  -- Rewrite the homogeneous cochain's argument `Fin.append (const t) (partialProd σ)`
  -- as `Fin.cons t (partialProd σ)` (up to the val-preserving `Fin.cast`).
  set H := Fin.append (fun i : Fin (0 + 1) => (fun _ : Fin 1 => t) i.rev)
      (Fin.partialProd σ) with hHdef
  have hHcons : H = Fin.cons t (Fin.partialProd σ) ∘ Fin.cast (Nat.add_comm 1 (q + 2)) := by
    rw [hHdef, Fin.append_left_eq_cons]
  simp only [CFT.Cup.Psi, LinearMap.coe_mk, AddHom.coe_mk]
  have hN : (0 + 1) + (q + 1) = q + 2 := by omega
  -- The head of the append is the `B.ρ t` twist.
  have hH0 : H 0 = t := by
    rw [hHcons]; simp
  -- The inhomogeneous increments telescope to `Fin.cons t⁻¹ σ`.
  have hstep : ∀ j : Fin ((0 + 1) + (q + 1)),
      (H j.castSucc)⁻¹ * H j.succ = (Fin.cons t⁻¹ σ : Fin (q + 2) → G) (finCongr hN j) := by
    intro j
    rw [hHcons]
    refine Fin.cases ?_ ?_ j
    · -- `j = 0`: increment is `t⁻¹ * 1 = t⁻¹`.
      have hz2 : (Fin.cast (Nat.add_comm 1 (q + 2))
            ((0 : Fin ((0 + 1) + (q + 1))).succ)) = Fin.succ (0 : Fin (q + 2)) := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_succ, Fin.val_zero]
      simp only [Function.comp_apply, Fin.castSucc_zero, Fin.cast_zero, Fin.cons_zero,
        hz2, Fin.cons_succ, Fin.partialProd_zero, finCongr_apply, Fin.cast_zero,
        mul_one]
    · -- `j = i.succ`: increment `(∏₀..ᵢ)⁻¹ * (∏₀..ᵢ₊₁) = σ i` (`Fin.partialProd_succ`).
      intro i
      set ii : Fin (q + 1) := Fin.castLE (by simp only [Nat.add_eq]; omega) i with hii
      have hc1 : (Fin.cast (Nat.add_comm 1 (q + 2)) i.succ.castSucc)
          = Fin.succ (Fin.castSucc ii) := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_succ, hii, Fin.val_castLE]
      have hc2 : (Fin.cast (Nat.add_comm 1 (q + 2)) i.succ.succ)
          = Fin.succ (Fin.succ ii) := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_succ, hii, Fin.val_castLE]
      have hc3 : (finCongr hN i.succ) = Fin.succ ii := by
        apply Fin.ext
        simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, hii, Fin.val_castLE]
      simp only [Function.comp_apply, hc1, hc2, hc3, Fin.cons_succ,
        Fin.partialProd_succ, inv_mul_cancel_left]
  rw [hH0]
  refine congrArg (fun z => (B.ρ t) z) (congrArg (fun z => y z) ?_)
  funext i
  rw [hstep]
  congr 1

-- Long proof (64 lines), the three questions: (1) necessary? Yes: general-`q` twin of
-- `normHom_negDegSeamTargetLift0_descentObstruction` (commute `normHom` past the differential,
-- cocycle property of the cup). (2) lemma to extract? See the twin. (3) suboptimal or circular? No.
/-- **Norm-vanishing of the section-side `(q+1)`-degree descent obstruction, `n = 1`**
(blueprint `cup:tate-explicit`, Prop. 2.14, case `p = -2`, base `n = 1`;
`foundations:dim-shift`).  General-`q` analogue of the proven base-case
`normHom_negDegSeamTargetLift0_descentObstruction` (`:4792`).

The section-side descent obstruction
`kernel.ι (normHom C) ∘ a − ∂^q (negDegSeamTargetLiftQGen …)` (with `a` the
section-based `tateNegOneCupCochain` cup cochain) is norm-vanishing: its first
term lies in `ker(normHom C)` (`normHom ∘ kernel.ι = 0`, `kernel.condition`), and
its second is `normHom C (∂^q nlift) = ∂^q (normHom C ∘ nlift) = ∂^q (Phi C q
(tateNegCupCochain …))`, whose differential vanishes because the source `q`-cochain
is a cocycle (`tateNegCupCochain_isCocycle` + `Phi_homogD`).  This is the genuine
machine-checked content that lets the obstruction be pulled back pointwise along
the mono `kernel.ι (normHom C)` into `shiftDown C` (`negSeam_exact`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): section descent obstruction is
-- norm-vanishing
theorem normHom_negDegSeamTargetLiftQGen_section_descentObstruction
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    ∀ g : Fin (q + 1) → G,
      (normHom C).hom
        ((kernel.ι (normHom C)).hom
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                (shiftDownPairingLeft A B C φ) (q + 1)
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx
                      : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g)
          - (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
              (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g)
        = 0 := by
  classical
  have hhom := tateNegCupCochain_isCocycle A B C φ 1 x hx q
    (CFT.Cup.Psi B ((1 + 1) + q) y)
    (CFT.Cup.isHomogeneous_Psi B ((1 + 1) + q) y)
    (CFT.Cup.homogD_Psi_eq_zero B ((1 + 1) + q) y hy)
  have hcocycle : (groupCohomology.inhomogeneousCochains C).d q (q + 1)
      (CFT.Cup.Phi C q
        (tateNegCupCochain A B C φ (1 + 1) q (x : (Fin (1 + 1) → G) → A)
          (CFT.Cup.Psi B ((1 + 1) + q) y))) = 0 := by
    have h := CFT.Cup.Phi_homogD C q _ hhom.1
    rw [hhom.2, map_zero] at h
    rw [groupCohomology.inhomogeneousCochains.d_def]
    exact h.symm
  have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C) :
      groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C) ⟶
        groupCohomology.inhomogeneousCochains C).comm q (q + 1)
  have hcong := ConcreteCategory.congr_hom hcomm
    (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy)
  simp only [CategoryTheory.comp_apply] at hcong
  intro g
  rw [map_sub]
  have h1 : (normHom C).hom
      ((kernel.ι (normHom C)).hom
        (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) (q + 1)
            ((CFT.Foundations.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) 0 x hx
                  : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
            (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g))
          = 0 := by
    have hcomp : (normHom C).hom
        ((kernel.ι (normHom C)).hom
          (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) (q + 1)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g))
        = (kernel.ι (normHom C) ≫ normHom C).hom
          (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) (q + 1)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g) := rfl
    rw [hcomp, kernel.condition]
    rfl
  have h2 : (normHom C).hom
      ((groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
        (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g) = 0 := by
    have hstep : (normHom C).hom
        ((groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
          (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g)
        = ((groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f (q + 1)
            ((groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
              (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy))) g := by
      rw [groupCohomology.cochainsMap_id_f_apply]; rfl
    rw [hstep, ← hcong, normHom_negDegSeamTargetLiftQGen]
    change (groupCohomology.inhomogeneousCochains C).d q (q + 1)
        (CFT.Cup.Phi C q
          (tateNegCupCochain A B C φ (1 + 1) q (x : (Fin (1 + 1) → G) → A)
            (CFT.Cup.Psi B ((1 + 1) + q) y))) g = 0
    rw [hcocycle]; rfl
  rw [h1, h2, sub_zero]

open CategoryTheory.Limits in
omit [Finite G] in
/-- **A cocycle whose cohomology class vanishes is a coboundary** (general reusable
handle, degree `m+1`).  If `z` is an `(m+1)`-cocycle of `M` whose class
`π (cocyclesMk z hz) = 0` in `Hᵐ⁺¹(G, M)`, then `z = ∂ᵐ e` for some `m`-cochain
`e`.  This reads off exactness of `Xᵐ --toCycles--> Zᵐ⁺¹ --π--> Hᵐ⁺¹`: the homology
`Hᵐ⁺¹` is the cokernel of `toCycles` (`HomologicalComplex.homologyIsCokernel`), so the
short complex is exact (`ShortComplex.exact_of_g_is_cokernel`), and the `ModuleCat`
element-wise criterion (`ShortComplex.moduleCat_exact_iff`) extracts the primitive.
The general-degree analogue of the zero-*group* version
`cocycle_isCoboundary_of_isZero_H1`, needed for the Tate-Hᵍ crux where only the
*class* of `normHom C ∘ P` (not the whole cohomology group) vanishes. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): zero-class cocycle is a coboundary
theorem cocycle_isCoboundary_of_class_eq_zero (M : Rep k G) (m : ℕ)
    (z : (Fin (m + 1) → G) → M)
    (hz : inhomogeneousCochains.d M (m + 1) z = 0)
    (hcls : (groupCohomology.π M (m + 1)).hom
        (groupCohomology.cocyclesMk (A := M) (n := m + 1) z hz) = 0) :
    ∃ e : (Fin m → G) → M,
      (groupCohomology.inhomogeneousCochains M).d m (m + 1) e = z := by
  classical
  set K := groupCohomology.inhomogeneousCochains M with hK
  have hprev : (ComplexShape.up ℕ).prev (m + 1) = m :=
    (ComplexShape.up ℕ).prev_eq' (by simp)
  set S : ShortComplex (ModuleCat k) :=
    ShortComplex.mk (K.toCycles m (m + 1)) (K.homologyπ (m + 1))
      (K.toCycles_comp_homologyπ m (m + 1)) with hS
  have hExact : S.Exact :=
    S.exact_of_g_is_cokernel (K.homologyIsCokernel m (m + 1) hprev)
  have hg0 : S.g (groupCohomology.cocyclesMk (A := M) (n := m + 1) z hz) = 0 := hcls
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S).1 hExact
    (groupCohomology.cocyclesMk (A := M) (n := m + 1) z hz) hg0
  refine ⟨a, ?_⟩
  have hfeq : (K.toCycles m (m + 1)).hom a
      = groupCohomology.cocyclesMk (A := M) (n := m + 1) z hz := ha
  have hi := congrArg (fun c => (K.iCycles (m + 1)).hom c) hfeq
  rw [← ModuleCat.comp_apply, K.toCycles_i] at hi
  rw [show (K.iCycles (m + 1)).hom (groupCohomology.cocyclesMk (A := M) (n := m + 1) z hz)
      = groupCohomology.iCocycles M (m + 1)
          (groupCohomology.cocyclesMk (A := M) (n := m + 1) z hz) from rfl,
    groupCohomology.iCocycles_mk] at hi
  exact hi

open CategoryTheory.Limits in
/-- **The norm cochain `normHom C ∘ (negDegSeamTargetLiftQGen …)` is a `q`-cocycle of `C`**
(support for the general-`q` seam δ_C-cancellation; general-degree analogue of
`seamDescentH0Cochain_isCocycle`, `:5143`).  Via `normHom_negDegSeamTargetLiftQGen`
the norm image of the naive target lift is `Phi C q (tateNegCupCochain …)`, which is
a cocycle by `tateNegCupCochain_isCocycle` + `Phi_homogD`.  Crucially this is proved
INDEPENDENTLY of the seam primitive `w'`/`P`, so the common `Ĥ^q(C)` class
`α = [normHom C ∘ negDegSeamTargetLiftQGen]` is a genuine third object (not built from
`cup`/`w'`), which is what makes the two δ_C-image halves independent. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): norm cochain of naive target lift is
-- a q-cocycle
theorem normHomTargetLiftQGen_isCocycle (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    inhomogeneousCochains.d C q
      (fun σ => (normHom C).hom
        (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy σ)) = 0 := by
  have hcoc := tateNegCupCochain_isCocycle A B C φ 1 x hx q
    (CFT.Cup.Psi B ((1 + 1) + q) y)
    (CFT.Cup.isHomogeneous_Psi B ((1 + 1) + q) y)
    (CFT.Cup.homogD_Psi_eq_zero B ((1 + 1) + q) y hy)
  have hPhicoc : inhomogeneousCochains.d C q
      (CFT.Cup.Phi C q
        (tateNegCupCochain A B C φ (1 + 1) q (x : (Fin (1 + 1) → G) → A)
          (CFT.Cup.Psi B ((1 + 1) + q) y))) = 0 := by
    have h := CFT.Cup.Phi_homogD C q _ hcoc.1
    rw [hcoc.2, map_zero] at h
    exact h.symm
  have he : (fun σ => (normHom C).hom
        (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy σ))
      = CFT.Cup.Phi C q
          (tateNegCupCochain A B C φ (1 + 1) q (x : (Fin (1 + 1) → G) → A)
            (CFT.Cup.Psi B ((1 + 1) + q) y)) := by
    have h := normHom_negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy
    rw [groupCohomology.cochainsMap_id_f_apply] at h
    exact h
  rw [he]; exact hPhicoc

open CategoryTheory.Limits in
/-- **The general-`q` seam cup cochain is a `(q+1)`-cocycle of `shiftDown C`**
(general-degree analogue of `seamDescentCupCochain_isCocycle`, `:5078`).  The base
`r = negDegSeamPullback … (fun _ => 1)` has zero norm class
(`negDegSeamPullback_zero_mem_kerN`), so `tateNegOneCupCochain_isCocycle` applies. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): general-q seam cup cocycle
theorem seamCupCochainQGen_isCocycle (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1)
      (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) (q + 1)
        ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
            : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
        (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i)))) = 0 := by
  have hyr : inhomogeneousCochains.d B (q + 2)
      (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) = 0 :=
    inhomogeneousCochains_d_finCongr_recast B (show (1 + 1) + q = q + 2 by omega) y hy
  exact tateNegOneCupCochain_isCocycle (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
    (shiftDownPairingLeft A B C φ) _
    (CFT.Foundations.negDegSeamPullback_zero_mem_kerN (shiftDownShortComplex_shortExact A) x hx)
    q _ hyr

open CFT.Foundations CategoryTheory.Limits in
/-- **General-degree (`q ≥ 1`) homology→`tateCocycleClass` bridge** (step 3 of
`tateCup_pNeg_source_qgen`, proved inline; general-`q` analogue
of the degree-`0`-specific
`tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_eq_tateH0ToTateZero`).

For a `Hom`-complex degree-`q` cycle `z` whose underlying cochain `iCycles q z`
equals `(diagonalHomEquiv k G q C).symm v` for an inhomogeneous `q`-cocycle `v`
(hypothesis `hcorr`), the degree-`q` comparison bridge inverse carries the
homology class of `z` to the Tate class `tateCocycleClass C q v hcoc`.

At `q ≥ 1` this is simpler than the `q = 0` case: invert
`tateCohomologyIsoLinearYonedaHomology_hom_tateCocycleClassGen` (which gives
`homologyπ (tateCocycleClassHomCochainCycleGen C q v hcoc)`) and observe that `z`
and `tateCocycleClassHomCochainCycleGen C q v hcoc` have the same underlying
cochain (`tateCocycleClassHomCochainCycleGen_iCycles`), hence are the same cycle
by `iCycles` mono. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii) / cup:tate-explicit (Prop. 2.14) — deg-q C-model bridge
theorem tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_eq_tateCocycleClass
    (C : Rep k G) (q : ℕ) [NeZero q]
    (z : (homCochainComplex C).cycles (q : ℤ))
    (v : (Fin q → G) → C)
    (hcoc : inhomogeneousCochains.d C q v = 0)
    (hcorr : ((homCochainComplex C).iCycles (q : ℤ)).hom z
        = (Rep.diagonalHomEquiv k G q C).symm v) :
    (tateCohomologyIsoLinearYonedaHomology C (q : ℤ)).inv.hom
        (((homCochainComplex C).homologyπ (q : ℤ)).hom z)
      = tateCocycleClass C q v hcoc := by
  have hzeq : ((homCochainComplex C).iCycles (q : ℤ)).hom z
      = ((homCochainComplex C).iCycles (q : ℤ)).hom
          (tateCocycleClassHomCochainCycleGen C q v hcoc) := by
    rw [hcorr, tateCocycleClassHomCochainCycleGen_iCycles]
  have hz : z = tateCocycleClassHomCochainCycleGen C q v hcoc :=
    (ModuleCat.mono_iff_injective ((homCochainComplex C).iCycles (q : ℤ))).1 inferInstance hzeq
  rw [hz, ← tateCohomologyIsoLinearYonedaHomology_hom_tateCocycleClassGen C q v hcoc,
    ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

-- Long proof (80 lines), the three questions: (1) necessary? Yes: the source cup is computed in the
-- Yoneda model (`tateCohomologyIsoLinearYonedaHomology` on both factors), which needs three
-- degree-cast helpers (`hbridge`, `hicyc`, `hXcast`) for the `Int.negSucc 1 + (2 + q) = q`
-- identification. (2) lemma to extract? The cast helpers are generic over `homCochainComplex C` but
-- used only here. (3) suboptimal or circular? No: it does not route through the section→canon
-- bridge.
open CFT.Foundations CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency.types false in
/-- **General-`q` (`n = 1`) source Tate cup formula, Phi-form RHS** (non-circular
source-route twin of `tateCup_explicit_pNeg_base`; child
`profinite-cup-qgen-bridge-refute-1-1-1-1-1-1-1-1-1-1-1-1`).

Same statement as `tateCup_explicit_pNeg_base` but to be proved by the purely
SOURCE-side route (`tateCup_homologyπ_tmul` + the general-`q` `iCycles` cup identity
+ the general-`q` homology→`tateCocycleClass` bridge), mirroring the now-complete
crux-free `q = 0` template `tateCup_explicit_pNeg_q0` one Tate degree up.  It is
placed UPSTREAM of `seamDescentSourceCupQGen_explicit` and must NOT route through
`tateCup_explicit_pNeg_base`/`_base_bridge` or the section→canon coboundary chain,
so it is non-circular with `seamCupClassQGen_eq_deltaC`, which consumes it. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): source cup = Phi class (source
-- route)
theorem tateCup_pNeg_source_qgen (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    (tateCup (k := k) (G := G) A B C φ (-2)
        ((((1 + 1) + q : ℕ)) : ℤ)).hom
        (tateNegClass A 1 x hx ⊗ₜ[k]
          tateCocycleClass B ((1 + 1) + q) y hy) =
      have hhom : CFT.Cup.IsHomogeneous C
            (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
              (CFT.Cup.Psi B ((0 + 1 + 1) + q) y)) ∧
          CFT.Cup.homogD C q
            (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
              (CFT.Cup.Psi B ((0 + 1 + 1) + q) y)) = 0 :=
        tateNegCupCochain_isCocycle A B C φ 1 x hx q
          (CFT.Cup.Psi B ((0 + 1 + 1) + q) y)
          (CFT.Cup.isHomogeneous_Psi B ((0 + 1 + 1) + q) y)
          (CFT.Cup.homogD_Psi_eq_zero B ((0 + 1 + 1) + q) y hy)
      have hcocycle : inhomogeneousCochains.d C q
          (CFT.Cup.Phi C q
            (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
              (CFT.Cup.Psi B ((0 + 1 + 1) + q) y))) = 0 := by
        exact d_Phi_eq_zero_of_isCocycle C q hhom
      (eqToHom (congrArg (tateCohomology C)
          (by push_cast; ring :
            ((q : ℕ) : ℤ) = (-2) + ((((1 + 1) + q : ℕ)) : ℤ)))).hom
        (tateCocycleClass C q
          (CFT.Cup.Phi C q
            (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
              (CFT.Cup.Psi B ((0 + 1 + 1) + q) y)))
          hcocycle) := by
  -- Mirror of the crux-free `q = 0` template `tateCup_explicit_pNeg_q0`, one Tate
  -- degree up (target degree `q` instead of `0`), using `-2 = Int.negSucc 1`.
  -- First normalise the source degree `-2` to `Int.negSucc 1` (defeq) so the
  -- chain-representative lemmas apply syntactically.
  change (tateCup (k := k) (G := G) A B C φ (Int.negSucc 1)
      ((((1 + 1) + q : ℕ)) : ℤ)).hom
      (tateNegClass A 1 x hx ⊗ₜ[k]
        tateCocycleClass B ((1 + 1) + q) y hy) = _
  have hdeg : Int.negSucc 1 + (((1 + 1) + q : ℕ) : ℤ) = (q : ℤ) := by
    push_cast [Int.negSucc_eq]; ring
  have hd0 : ((q : ℕ) : ℤ) = Int.negSucc 1 + (((1 + 1) + q : ℕ) : ℤ) := by
    push_cast [Int.negSucc_eq]; ring
  have hu := tateCohomologyIsoLinearYonedaHomology_hom_tateNegClass A 1 x hx
  have hv := tateCohomologyIsoLinearYonedaHomology_hom_tateCocycleClassGen B ((1 + 1) + q) y hy
  rw [tateCup_homologyπ_tmul (diagApprox k G) φ (Int.negSucc 1) (((1 + 1) + q : ℕ) : ℤ)
      (tateNegClassHomCochainCycle A 1 x hx)
      (tateCocycleClassHomCochainCycleGen B ((1 + 1) + q) y hy)
      (tateNegClass A 1 x hx)
      (tateCocycleClass B ((1 + 1) + q) y hy) hu hv]
  -- degree-transport helpers (subst on fresh degree variables), base degree `q`.
  have hbridge : ∀ {d : ℤ} (hd : ((q : ℕ) : ℤ) = d) (c : (homCochainComplex C).cycles d),
      (tateCohomologyIsoLinearYonedaHomology C d).inv.hom
          (((homCochainComplex C).homologyπ d).hom c)
        = (eqToHom (congrArg (tateCohomology C) hd)).hom
            ((tateCohomologyIsoLinearYonedaHomology C (q : ℤ)).inv.hom
              (((homCochainComplex C).homologyπ (q : ℤ)).hom
                ((eqToHom (congrArg (fun e => (homCochainComplex C).cycles e) hd.symm)).hom
                  c))) := by
    intro d hd c
    subst hd
    simp
  have hicyc : ∀ {d : ℤ} (hd : ((q : ℕ) : ℤ) = d) (c : (homCochainComplex C).cycles d),
      ((homCochainComplex C).iCycles (q : ℤ)).hom
          ((eqToHom (congrArg (fun e => (homCochainComplex C).cycles e) hd.symm)).hom c)
        = (eqToHom (congrArg (fun e => (homCochainComplex C).X e) hd.symm)).hom
            (((homCochainComplex C).iCycles d).hom c) := by
    intro d hd c
    subst hd
    simp
  have hXcast : ∀ {a b : ℤ} (h : a = b) (u : (homCochainComplex C).X a),
      (eqToHom (congrArg (fun e => (homCochainComplex C).X e) h)).hom u
        = eqToHom (congrArg (fun e => (completeStandardComplex k G).X e) h.symm) ≫ u := by
    intro a b h u; subst h; simp
  set cc : (homCochainComplex C).cycles (Int.negSucc 1 + (((1 + 1) + q : ℕ) : ℤ)) :=
    (cyclesCup (diagApprox k G) φ (Int.negSucc 1) (((1 + 1) + q : ℕ) : ℤ)).hom
      (tateNegClassHomCochainCycle A 1 x hx ⊗ₜ[k]
        tateCocycleClassHomCochainCycleGen B ((1 + 1) + q) y hy) with hcc_def
  set w : (Fin (q + 1) → G) → C :=
    tateNegCupCochain A B C φ (1 + 1) q (x : (Fin (1 + 1) → G) → A)
      (Psi B ((1 + 1) + q) y) with hw_def
  have hhom := tateNegCupCochain_isCocycle A B C φ 1 x hx q (Psi B ((1 + 1) + q) y)
    (isHomogeneous_Psi B ((1 + 1) + q) y) (homogD_Psi_eq_zero B ((1 + 1) + q) y hy)
  have hcoc : inhomogeneousCochains.d C q (Phi C q w) = 0 := by
    have h := Phi_homogD C q _ hhom.1
    rw [hhom.2, map_zero] at h; exact h.symm
  have h3a : ((homCochainComplex C).iCycles (Int.negSucc 1 + (((1 + 1) + q : ℕ) : ℤ))).hom cc
      = eqToHom (congrArg (fun e => (completeStandardComplex k G).X e) hdeg)
          ≫ (Rep.diagonalHomEquiv k G q C).symm (Phi C q w) :=
    iCycles_cyclesCup_tateNeg_qgen A B C φ 1 x hx q y hy hdeg
  rw [hbridge hd0]
  have hcorr : ((homCochainComplex C).iCycles (q : ℤ)).hom
        ((eqToHom (congrArg (fun e => (homCochainComplex C).cycles e) hd0.symm)).hom cc)
      = (Rep.diagonalHomEquiv k G q C).symm (Phi C q w) := by
    rw [hicyc hd0 cc, hXcast hd0.symm _, h3a]
    simp
  rw [tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_eq_tateCocycleClass C q _ (Phi C q w)
    hcoc hcorr]
  -- The residual goal differs only by the defeq `0 + 1 + 1 = 1 + 1` in the cochain
  -- indices and by proof-irrelevant cocycle/degree witnesses.

open CFT.Foundations CategoryTheory.Limits in
/-- **General-degree (`q ≥ 1`, `n = 1`) source Tate cup formula = α** (child
`profinite-cup-qgen-bridge-refute-1-1-1-1-1-1-1-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `i + N = q`, `n = 1`).

General-`q` analogue of the reviewer-accepted base-frame `seamDescentSourceCup_explicit`
(whose deferred content is the crux-free source cup formula `tateCup_explicit_pNeg_q0`
at `q = 0`), one Tate degree up.  The source Tate cup `tateCup A B C φ (-2) ((1+1)+q)`
on `tateNegClass A 1 x hx ⊗ tateCocycleClass B ((1+1)+q) y hy` equals (up to the degree
bridge `(q:ℤ) = -2 + ((1+1)+q)`) the degree-`q` common class
`α = [normHom C ∘ negDegSeamTargetLiftQGen …]` (`normHomTargetLiftQGen_isCocycle`).

This is a purely SOURCE-side identity (no `shiftDown` seam, no section-correction crux
tower): it is CRUX-FREE and NON-CIRCULAR with the cup-δ transport lemma
`seamCupClassQGen_eq_deltaC` and its parent `seamCocycleClass_eq_zero…`, which CONSUME
it (not vice versa).  Deferred to the child: mirror the crux-free `q = 0` source cup
formula `tateCup_explicit_pNeg_q0` (its `Phi C q (tateNegCupCochain …)` RHS reconciles
with the `normHom` form here via `normHom_negDegSeamTargetLiftQGen`) — NOT
`tateCup_explicit_pNeg_base` (which is both forward-referenced and, via the
section-correction chain, transitively circular with this lemma). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, boundary i+N=q, n=1): source cup = α
theorem seamDescentSourceCupQGen_explicit (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    (tateCup (k := k) (G := G) A B C φ (-2) ((((1 + 1) + q : ℕ)) : ℤ)).hom
        (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B ((1 + 1) + q) y hy)
      = (eqToHom (congrArg (tateCohomology C)
          (show ((q : ℕ) : ℤ) = -2 + ((((1 + 1) + q : ℕ)) : ℤ) by push_cast; ring))).hom
          (tateCocycleClass C q
            (fun σ => (normHom C).hom
              (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy σ))
            (normHomTargetLiftQGen_isCocycle A B C φ x hx q y hy)) := by
  -- Reconcile the two representatives of the common class α: the upstream
  -- source-route twin gives the `Phi C q (tateNegCupCochain …)` form (Phi form);
  -- `normHom_negDegSeamTargetLiftQGen` identifies it with the `normHom`-form
  -- representative used here (LIFT identity), so the two Tate classes agree
  -- (`tateCocycleClass_congr_of_eq`).  The degree `eqToHom`s coincide by proof
  -- irrelevance.
  rw [tateCup_pNeg_source_qgen A B C φ x hx q y hy]
  -- The two degree `eqToHom`s coincide by proof irrelevance; reduce to the two
  -- underlying cochains being equal.
  exact congrArg _ (tateCocycleClass_congr_of_eq C q _ _ _ _ (by
    funext σ
    have h := congrFun (normHom_negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) σ
    rw [groupCohomology.cochainsMap_id_f_apply] at h
    exact h.symm))

-- Long proof (102 lines), the three questions: (1) necessary? Mostly: three inputs (F1
-- `seamDescentSourceCupQGen_explicit`, F2 `tateCup_shiftDown_delta_left_pNeg1_qgen`, F3 the shifted
-- `p = -1` cup after the second-slot recast `(1 + 1) + q = q + 2`) glued by `TateCohomology.δ`
-- naturality past the degree `eqToHom` (`hnat`); the length is the statement of F3 and the cast
-- bookkeeping. (2) lemma to extract? Attempted: `hnat` is the generic `tateδ_hom_eqToHom` on `C`
-- instead of `(shiftDownShortComplex C).X₃`, which `rw` cannot match without unfolding
-- `shiftDownShortComplex`; F3 is a single use of `tateCup_explicit_pNegOne_q_ge_two` with a recast
-- whose statement must be spelled out. The substantive steps are lemmas; intrinsic length,
-- justified here. (3) suboptimal or circular? Not circular: it deliberately avoids the
-- section→canon bridge.
open CFT.Foundations CategoryTheory.Limits in
/-- **`[cup] = δ_C[α]` in `Ĥ^{q+1}(shiftDown C)`, general degree `q ≥ 1`** (crux child
`profinite-cup-qgen-bridge-refute-1-1-1-1-1-1-1-1-1-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p = -2`, base `n = 1`).

General-degree (`q ≥ 1`) analogue of the reviewer-accepted base-frame cup half
`seamDescentCupClass_eq_deltaC` (`:14378`), one Tate degree up.  The seam cup-cochain
class `[cup]` is the norm-SES connecting-map image of the INDEPENDENT common class
`α = [normHom C ∘ negDegSeamTargetLiftQGen]` (`normHomTargetLiftQGen_isCocycle`).
This is one of the two genuinely independent halves of the δ_C-cancellation: it
carries the cup-δ transport content (using that `r`'s degree-`(-1)` class is a
boundary — `tateNegOneCupCochain_tateδ_target`, `tateδ_shiftDown_tateNegClass_boundary`).
It is NOT `[cup] = [cup - w']`; it relates `[cup]` to `δ_C` of an independently-defined
`α`.  Deferred proof (the honest cup-δ transport): mirror the base's crux-free
F1/F2/F3 route (source cup formula / boundary `delta_left` transport / shifted
`p = -1` explicit cup) at general `q`; do NOT route through the section→canon bridge
(circular at `q ≥ 1`, see task notes / QGEN-SECTION-BRIDGE-REFUTATION.md). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): [cup] = δ_C[α] at general degree q
theorem seamCupClassQGen_eq_deltaC (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) (q : ℤ)).hom
        (tateCocycleClass C q
          (fun σ => (normHom C).hom
            (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy σ))
          (normHomTargetLiftQGen_isCocycle A B C φ x hx q y hy))
      = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
          (by push_cast; ring : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1))).hom
          (tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1)
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) (q + 1)
              ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
                  : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))))
            (seamCupCochainQGen_isCocycle A B C φ x hx q y hy)) := by
  classical
  -- CRUX-FREE F1/F2/F3 assembly (mirror the base-frame `seamDescentCupClass_eq_deltaC`,
  -- one Tate degree up): F1 source cup = α (crux-free, deferred child), F2 boundary
  -- `delta_left` transport, F3 shifted `p = -1` explicit shiftDown cup, glued by
  -- `TateCohomology.δ` naturality past the degree `eqToHom`.  Does NOT route through the
  -- section→canon bridge (circular at q ≥ 1).
  have hSC := shiftDownShortComplex_shortExact C
  -- Naturality of `TateCohomology.δ` under the degree `eqToHom` (it slides past the source
  -- degree bridge, producing the target degree bridge).
  have hnat : ∀ (p1 p2 : ℤ) (h : p1 = p2) (t : tateCohomology C p1),
      (TateCohomology.δ hSC p2).hom
          ((eqToHom (congrArg (tateCohomology C) h)).hom t)
        = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
            (by rw [h] : p1 + 1 = p2 + 1))).hom
            ((TateCohomology.δ hSC p1).hom t) := by
    intro p1 p2 h t; subst h; simp only [eqToHom_refl, ModuleCat.id_apply]
  -- F1 (crux-free, deferred): source cup = degree-bridge · α.
  have hF1 := seamDescentSourceCupQGen_explicit A B C φ x hx q y hy
  -- F2: A-slot `delta_left` transport (boundary seam).
  have hF2 := tateCup_shiftDown_delta_left_pNeg1_qgen A B C φ x hx q y hy
  -- Second-slot length recast `(1+1)+q → q+2` for the shiftDown `(-1)`-cup.
  have hL : (1 + 1) + q = q + 2 := by omega
  have hy' : inhomogeneousCochains.d B (q + 2)
      (fun gg => y (fun i => gg (finCongr hL i))) = 0 :=
    inhomogeneousCochains_d_finCongr_recast B hL y hy
  -- F3: shifted `p = -1` explicit shiftDown cup at general `q` (the LHS half of the
  -- base bridge — second-slot recast then `tateCup_explicit_pNegOne_q_ge_two`; NO
  -- section→canon coboundary).
  have hF3 : (tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) B
        (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) (-2 + 1)
        ((((1 + 1) + q : ℕ)) : ℤ)).hom
        (tateNegOneClass (CFT.Foundations.shiftDown A)
            ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
                (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
            (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
              (shiftDownShortComplex_shortExact A) x hx)
          ⊗ₜ[k] tateCocycleClass B ((1 + 1) + q) y hy)
      = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
          (show ((q + 1 : ℕ) : ℤ) = (-2 + 1) + ((((1 + 1) + q : ℕ)) : ℤ) by
            push_cast; ring))).hom
          (tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1)
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) (q + 1)
              ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
                  : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))))
            (seamCupCochainQGen_isCocycle A B C φ x hx q y hy)) := by
    rw [tateCup_secondSlot_lenRecast (CFT.Foundations.shiftDown A) B
          (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) (-2 + 1) hL _ y hy
          (fun gg => y (fun i => gg (finCongr hL i))) hy' rfl]
    -- `tateCup_explicit_pNegOne_q_ge_two` is stated at `-1`; accept it at the defeq
    -- degree `-2 + 1` via a term-mode ascription (`exact`), sidestepping a dependent
    -- `rw` on the degree (which trips the motive).
    have hqge : (tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) B
          (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) (-2 + 1)
          (((q + 2 : ℕ)) : ℤ)).hom
          (tateNegOneClass (CFT.Foundations.shiftDown A)
              ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
                (shiftDownShortComplex_shortExact A) x hx)
            ⊗ₜ[k] tateCocycleClass B (q + 2)
              (fun gg => y (fun i => gg (finCongr hL i))) hy')
        = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
            (show ((q + 1 : ℕ) : ℤ) = (-2 + 1) + (((q + 2 : ℕ)) : ℤ) by push_cast; ring))).hom
            (tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1)
              (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                (shiftDownPairingLeft A B C φ) (q + 1)
                ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                (fun gg => y (fun i => gg (finCongr hL i))))
              (tateNegOneCupCochain_isCocycle (CFT.Foundations.shiftDown A) B
                (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ)
                ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
                  (shiftDownShortComplex_shortExact A) x hx)
                q (fun gg => y (fun i => gg (finCongr hL i))) hy')) :=
      tateCup_explicit_pNegOne_q_ge_two (CFT.Foundations.shiftDown A) B
        (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ)
        ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
            : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
        (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
          (shiftDownShortComplex_shortExact A) x hx)
        q (fun gg => y (fun i => gg (finCongr hL i))) hy'
    rw [hqge, ← ModuleCat.comp_apply, eqToHom_trans]
  -- Assemble.  Slide `TateCohomology.δ` past F1's degree bridge (`hnat`), collapse into F2, then
  -- F3.
  rw [hF1] at hF2
  rw [hnat ((q : ℕ) : ℤ) (-2 + ((((1 + 1) + q : ℕ)) : ℤ)) (by push_cast; ring)] at hF2
  rw [hF3] at hF2
  -- `hF2 : eqToHom(e2) · eqToHom(eA) · (TateCohomology.δ q α) = eqToHom(e3) · [cup]`.
  -- Cancel the shared (iso) degree `eqToHom` from the left to land on the goal.
  have hgoal := congrArg
    (fun z => (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
      (show (-2 + 1) + ((((1 + 1) + q : ℕ)) : ℤ) = ((q : ℕ) : ℤ) + 1 by push_cast; ring))).hom z)
    hF2
  simp only [← ModuleCat.comp_apply, Category.assoc, eqToHom_trans, eqToHom_refl,
    ModuleCat.id_apply] at hgoal
  rw [← hgoal]
  simp only [← ModuleCat.comp_apply, eqToHom_refl,
    Category.comp_id]

-- `hP`: part of the `port-source` statement (rule 5), not used by the proof.
-- Long proof (69 lines), the three questions: (1) necessary? Yes: the class of `w'` vanishes
-- because `cup - w'` descends from `∂L₀` (`hxd`), so its class is `δ` of the class of `normHom ∘
-- L₀`, which vanishes (`hz0`, `hDiff`). (2) lemma to extract? The named `set`s (`r`, `yr`, `cup`,
-- `L0`) are abbreviations of this statement's data; no closed step has a second consumer. (3)
-- suboptimal or circular? No.
set_option linter.unusedVariables false in
open CategoryTheory.Limits in
/-- **The seam primitive `w'` has zero class in `Ĥ^{q+1}(shiftDown C)`** (crux
child `profinite-cup-qgen-bridge-refute-1-1-1-1-1-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p = -2`, base `n = 1`; `foundations:dim-shift`).

The genuinely deep remaining Tate content: the base
`r = negDegSeamPullback … (fun _ => 1)` has ZERO NORM CLASS
(`negDegSeamPullback_zero_mem_kerN`), which — traced through `hw'` (the seam cup
cochain identity, base `r` on both sides) — forces the `(q+1)`-cocycle `w'` to
have zero cohomology class in `Ĥ^{q+1}(shiftDown C)`.  This is the general-degree
(`q ≥ 1`) analogue of the base-frame seam vanishing owned by
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3` (the `[w'] = 0` residual of
the shared frame-independent core `exists_normImage_of_shiftDown_seamClass_zero`),
one Tate degree up. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): seam primitive has zero class in
-- Ĥ^{q+1}(shiftDown C)
theorem seamCocycleClass_eq_zero_negDegSeamTargetLiftQGen
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0)
    (w' : (Fin (q + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                    (shiftDownPairingLeft A B C φ) (q + 1)
                    ((CFT.Foundations.negDegSeamPullback
                        (shiftDownShortComplex_shortExact A) 0 x hx
                          : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                    (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g)
              - (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
                  (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g)
    (P : (Fin q → G) → CFT.Foundations.ind C)
    (hP : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) P
        = fun g => (kernel.ι (normHom C)).hom (w' g))
    (hxc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1) w' = 0) :
    tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1) w' hxc = 0 := by
  classical
  -- MACHINE-CHECKED REDUCTION.  The base-frame two-δ_C split, one Tate degree up:
  -- both `[cup]` and `[cup - w']` are the norm-SES connecting-map image of the SAME
  -- INDEPENDENT class `α = [normHom C ∘ negDegSeamTargetLiftQGen]`, hence coincide, so
  -- `[w'] = [cup] - [cup - w'] = 0`.  The DIFF half (`[cup - w'] = δ_C[α]`) is proved
  -- here via `tateδ_tateCocycleClass` (the descent `ι(cup - w') = ∂(TLQGen)` is exactly
  -- `hw'`); the CUP half (`[cup] = δ_C[α]`) is the honest cup-δ transport residual
  -- `seamCupClassQGen_eq_deltaC` (crux child).  Non-circular: nothing here routes
  -- through `P`/`normHomP_class_eq_zero`.
  set r : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁ :=
    (CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
      (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) with hrdef
  set yr : (Fin (q + 2) → G) → B :=
    (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) with hyrdef
  set cup : (Fin (q + 1) → G) → CFT.Foundations.shiftDown C :=
    tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
      (shiftDownPairingLeft A B C φ) (q + 1) (r (fun _ => 1)) yr with hcupdef
  set L0 : (Fin q → G) → CFT.Foundations.ind C :=
    negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy with hL0def
  -- Cocycle facts.
  have hcupc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1) cup = 0 :=
    seamCupCochainQGen_isCocycle A B C φ x hx q y hy
  have hd'c : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1)
      (fun g => cup g - w' g) = 0 := by
    have hcup' : (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1)).hom cup = 0 :=
      hcupc
    have hw'c' : (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1)).hom w' = 0 := hxc
    change (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1)).hom (cup - w') = 0
    rw [map_sub, hcup', hw'c', sub_zero]
  -- Descent: `ι ∘ (cup - w') = ∂(L0)` (exactly `hw'`).
  have hxd : (kernel.ι (normHom C)).hom ∘ (fun g => cup g - w' g)
      = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) L0 := by
    funext g
    have hg := congrFun hw' g
    have hms : (kernel.ι (normHom C)).hom (cup g - w' g)
        = (kernel.ι (normHom C)).hom (cup g) - (kernel.ι (normHom C)).hom (w' g) :=
      map_sub _ _ _
    change (kernel.ι (normHom C)).hom (cup g - w' g)
        = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) L0 g
    rw [hms, hg]; abel
  -- The independent common class `α = [normHom C ∘ L0]` (`q`-cocycle).
  have hu : (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f q L0
      = fun σ => (normHom C).hom (L0 σ) := by
    rw [groupCohomology.cochainsMap_id_f_apply]; rfl
  have hz0 : inhomogeneousCochains.d C q (fun σ => (normHom C).hom (L0 σ)) = 0 :=
    normHomTargetLiftQGen_isCocycle A B C φ x hx q y hy
  -- DIFF half: `δ_C[α] = eqToHom · [cup - w']`.  Force the target type to spell `shiftDown C`
  -- (defeq to `(shiftDownShortComplex C).X₁`) so the degree `eqToHom` matches the child's.
  have hDiff : (TateCohomology.δ (shiftDownShortComplex_shortExact C) (q : ℤ)).hom
        (tateCocycleClass C q (fun σ => (normHom C).hom (L0 σ)) hz0)
      = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
          (by push_cast; ring : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1))).hom
          (tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1) (fun g => cup g - w' g) hd'c) :=
    tateδ_tateCocycleClass (shiftDownShortComplex_shortExact C) q
      (fun σ => (normHom C).hom (L0 σ)) hz0 L0 hu (fun g => cup g - w' g) hxd hd'c
  -- CUP half (crux child): `δ_C[α] = eqToHom · [cup]` (same degree `eqToHom`).
  have hChild := seamCupClassQGen_eq_deltaC A B C φ x hx q y hy
  -- Cancel the shared `δ_C[α]` and the (iso) degree `eqToHom` to get `[cup] = [cup - w']`.
  have hcls : tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1) cup hcupc
      = tateCocycleClass (CFT.Foundations.shiftDown C) (q + 1) (fun g => cup g - w' g) hd'c := by
    -- Cancel the shared (iso) degree `eqToHom` in term mode (universes pinned by `hcomb`),
    -- by applying its inverse and collapsing `eqToHom ≫ eqToHom` (`tateδ_tateCocycleClass` tail).
    have h2 := congrArg
      (fun z => (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
        (by push_cast; ring : (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ)))).hom z)
      (hChild.symm.trans hDiff)
    simpa only [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply] using h2
  exact tateCocycleClass_eq_zero_of_diff (CFT.Foundations.shiftDown C) (q + 1) cup w'
    hcupc hxc hd'c hcls

-- Long proof (74 lines), the three questions: (1) necessary? Yes: the class of `normHom ∘ P` is
-- compared with the seam class through `tateδ_tateCocycleClass` and the bijectivity of
-- `TateCohomology.δ` on the Ind-acyclic sequence (`hmid`, `hmono'`, `hepi'`). (2) lemma to extract?
-- The bijectivity is `isIso_tateδ_of_acyclic_middle` unfolded into mono and epi; a lemma would only
-- rename it. (3) suboptimal or circular? No.
open CategoryTheory.Limits in
/-- **The class of the norm cochain `normHom C ∘ P` vanishes in `Hᵍ(C)`** (crux
child `profinite-cup-qgen-bridge-refute-1-1-1-1-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p = -2`, base `n = 1`).  The genuinely deep
Tate-`Hᵍ` norm-class content isolated after the cocycle property (step 1, the
`hz` hypothesis proved inline by the caller) and the class→coboundary conversion
(`cocycle_isCoboundary_of_class_eq_zero`) are discharged: the base
`r = negDegSeamPullback … (fun _ => 1)` has ZERO NORM CLASS
(`negDegSeamPullback_zero_mem_kerN`), which — traced through `hw'` and the Tate LES
of the norm SES `0 → shiftDown C →ᵢ ind C →N C → 0` (`ind C` induced, so the
connecting map `δ : Hᵍ(C) → Hᵍ⁺¹(shiftDown C)` is iso) — forces the cohomology
class of `normHom C ∘ P` to vanish. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): class of norm cochain of seam
-- primitive vanishes
theorem normHomP_class_eq_zero_negDegSeamTargetLiftQGen
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0)
    (w' : (Fin (q + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                    (shiftDownPairingLeft A B C φ) (q + 1)
                    ((CFT.Foundations.negDegSeamPullback
                        (shiftDownShortComplex_shortExact A) 0 x hx
                          : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                    (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g)
              - (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
                  (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g)
    (P : (Fin q → G) → CFT.Foundations.ind C)
    (hP : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) P
        = fun g => (kernel.ι (normHom C)).hom (w' g))
    (hz : inhomogeneousCochains.d C q (fun σ => (normHom C).hom (P σ)) = 0) :
    (groupCohomology.π C q).hom
        (groupCohomology.cocyclesMk (A := C) (n := q)
          (fun σ => (normHom C).hom (P σ)) hz) = 0 := by
  classical
  -- MACHINE-CHECKED REDUCTION.  The `Hᵍ(C)` class of `normHom C ∘ P` vanishes iff its
  -- image under the norm-SES connecting map does; that connecting map is an ISO
  -- (middle `ind C` Tate-acyclic), and it sends `[normHom C ∘ P]` to the seam class
  -- of `w'` (via `tateδ_tateCocycleClass`, since `∂P = ι ∘ w'`).  The seam class
  -- vanishing is the genuine residual (`seamCocycleClass_eq_zero_…`).
  -- Step 0: `w'` is a `(q+1)`-cocycle of `shiftDown C` (`ι ∘ ∂w' = ∂∂P = 0`, `ι` mono).
  have hfinj : Function.Injective (kernel.ι (normHom C)).hom :=
    (Rep.mono_iff_injective _).1 inferInstance
  have hxc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1) w' = 0 := by
    have hdc := CFT.Foundations.d_comp_cochain (kernel.ι (normHom C)) (n := q + 1) w'
    have hiw : (kernel.ι (normHom C)).hom ∘ w'
        = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) P := by
      funext g; exact (congrFun hP g).symm
    rw [hiw] at hdc
    have hdd : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d (q + 1) (q + 1 + 1)
          ((groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) P) = 0 := by
      have := congr($((groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d_comp_d
        q (q + 1) (q + 1 + 1)) P)
      simpa [ModuleCat.comp_apply] using this
    rw [hdd] at hdc
    have hcomp := hdc.symm
    have hzero : (groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d
        (q + 1) (q + 1 + 1) w' = 0 := by
      funext σ
      have hσ : (kernel.ι (normHom C)).hom
          (((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d
            (q + 1) (q + 1 + 1) w') σ)
          = (kernel.ι (normHom C)).hom 0 := by
        rw [map_zero]; exact congr_fun hcomp σ
      exact hfinj hσ
    rw [← groupCohomology.inhomogeneousCochains.d_def]
    exact hzero
  -- Reduce the ordinary-cohomology goal to the Tate class vanishing.
  suffices hcls : tateCocycleClass C q (fun σ => (normHom C).hom (P σ)) hz = 0 by
    have key : (groupCohomology.π C q).hom
          (groupCohomology.cocyclesMk (A := C) (n := q) (fun σ => (normHom C).hom (P σ)) hz)
        = (CFT.Foundations.tateCohomologyIsoGroupCohomology C q).hom.hom
            (tateCocycleClass C q (fun σ => (normHom C).hom (P σ)) hz) := by
      unfold tateCocycleClass
      rw [ModuleCat.hom_inv_apply]
    rw [key, hcls, map_zero]
  -- Connecting-map data: lift `u = P`, witness `x = w'`.
  have hu : (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f q P
      = fun σ => (normHom C).hom (P σ) := by
    rw [groupCohomology.cochainsMap_id_f_apply]; rfl
  have hxrepr : (kernel.ι (normHom C)).hom ∘ w'
      = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) P := by
    funext g; exact (congrFun hP g).symm
  have hδcls := tateδ_tateCocycleClass (shiftDownShortComplex_shortExact C) q
    (fun σ => (normHom C).hom (P σ)) hz P hu w' hxrepr hxc
  -- The seam class of `w'` vanishes (genuine residual, crux child).
  have hseam :=
    seamCocycleClass_eq_zero_negDegSeamTargetLiftQGen A B C φ x hx q y hy w' hw' P hP hxc
  -- Kill the `w'` class inside `hδcls`, then peel the degree `eqToHom`.
  rw [show (tateCocycleClass (shiftDownShortComplex C).X₁ (q + 1) w' hxc) = 0 from hseam,
    map_zero] at hδcls
  -- The connecting map is an iso: middle `ind C` is Tate-acyclic in every degree.
  have hmid : ∀ j : ℤ, IsZero (tateCohomology (CFT.Foundations.ind C) j) :=
    fun j => CFT.Foundations.isZero_tateCohomology_of_isInduced (CFT.Foundations.isInduced_ind C) j
  have hmono' : Mono (TateCohomology.δ (shiftDownShortComplex_shortExact C) (q : ℤ)) :=
    (TateCohomology.exact₃ (shiftDownShortComplex_shortExact C) (q : ℤ)).mono_g
      ((hmid (q : ℤ)).eq_zero_of_src _)
  have hepi' : Epi (TateCohomology.δ (shiftDownShortComplex_shortExact C) (q : ℤ)) :=
    (TateCohomology.exact₁ (shiftDownShortComplex_shortExact C) (q : ℤ)).epi_f
      ((hmid ((q : ℤ) + 1)).eq_zero_of_tgt _)
  have hiso : IsIso (TateCohomology.δ (shiftDownShortComplex_shortExact C) (q : ℤ)) :=
    @isIso_of_mono_of_epi (ModuleCat k) _ _ _ _
      (TateCohomology.δ (shiftDownShortComplex_shortExact C) (q : ℤ)) hmono' hepi'
  have hinjδ : Function.Injective
      (TateCohomology.δ (shiftDownShortComplex_shortExact C) (q : ℤ)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  -- `δ [normHom C ∘ P] = 0` and `δ` injective ⇒ `[normHom C ∘ P] = 0`.
  exact hinjδ (hδcls.trans (map_zero _).symm)

/-- **Tate-`H^q` norm class of the section-side seam primitive is a coboundary in `C`, `n = 1`**
(crux child `profinite-cup-qgen-bridge-refute-1-1-1-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p = -2`, base `n = 1`; `foundations:dim-shift`).

General-`q` (`q ≥ 1`) analogue of the base-case Tate-H⁰ crux
`exists_normImage_eq_negDegSeamTargetLift0` (`:5107`), one Tate degree up.  Given a
degree-`q` `ind C` primitive `P` of the norm-vanishing descent-obstruction
`(q+1)`-cocycle `D g := ι(w' g)` (`∂^q P = D`), the norm cochain `normHom C ∘ P` is a
`q`-cocycle in `C` (because `normHom ∘ kernel.ι = 0`, `kernel.condition`); the base
`r = negDegSeamPullback … (fun _ => 1)` has ZERO NORM CLASS
(`negDegSeamPullback_zero_mem_kerN`), which — traced through `hw'` and the norm SES
`0 → shiftDown C →ᵢ ind C →N C → 0` (`ind C` induced, so the Tate-LES connecting map
`δ : H^q(C) → H^{q+1}(shiftDown C)` is iso) — forces the class of `normHom C ∘ P` to
vanish in `H^q(C)`.  Equivalently `normHom C ∘ P = ∂^{q-1} e` for a `(q-1)`-cochain `e`
in `C`.  The surrounding correction lemma
`exists_ind_normCorrection_negDegSeamTargetLiftQGen` then lifts `e` through the
surjection `normHom C` and boundaries it back up to the required correction cochain
`c`; this lemma isolates the genuine remaining Tate-`H^q` norm-class content.  (Unlike
the degree-0 base case — where the coboundary condition is `q ∈ N·C` — at `q ≥ 1` the
coboundary is a genuine `∂`-image.) -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): Tate-H^q norm class of seam
-- primitive is a coboundary
theorem exists_normImage_eq_negDegSeamTargetLiftQGen
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0)
    (w' : (Fin (q + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                    (shiftDownPairingLeft A B C φ) (q + 1)
                    ((CFT.Foundations.negDegSeamPullback
                        (shiftDownShortComplex_shortExact A) 0 x hx
                          : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                    (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g)
              - (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
                  (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g)
    (P : (Fin q → G) → CFT.Foundations.ind C)
    (hP : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    ∃ e : (Fin (q - 1) → G) → C,
      (groupCohomology.inhomogeneousCochains C).d (q - 1) q e
        = fun σ : Fin q → G => (normHom C).hom (P σ) := by
  classical
  -- MACHINE-CHECKED REDUCTION.  Step 1 (`normHom C ∘ P` is a `q`-cocycle) and the
  -- generic class→coboundary conversion (`cocycle_isCoboundary_of_class_eq_zero`)
  -- are discharged here; the genuine remaining Tate-`H^q` content is isolated in the
  -- child `normHomP_class_eq_zero_negDegSeamTargetLiftQGen` (the class vanishes).
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  -- Step 1: `σ ↦ normHom C (P σ)` is an `(m+1)`-cocycle in `C`
  -- (`∂ (normHom C ∘ P) = normHom C ∘ ∂ P = normHom C ∘ (ι ∘ w') = 0` since
  --  `ι = kernel.ι (normHom C)` and `normHom C ∘ ι = 0` by `kernel.condition`).
  have hz : inhomogeneousCochains.d C (m + 1) (fun σ => (normHom C).hom (P σ)) = 0 := by
    have hnat := CFT.Foundations.d_comp_cochain (normHom C) (n := m + 1) P
    have hgoal : (groupCohomology.inhomogeneousCochains C).d (m + 1) (m + 1 + 1)
        ((normHom C).hom ∘ P) = 0 := by
      rw [hnat, hP]
      funext g
      have hcomp : (normHom C).hom ((kernel.ι (normHom C)).hom (w' g))
          = (kernel.ι (normHom C) ≫ normHom C).hom (w' g) := rfl
      change (normHom C).hom ((kernel.ι (normHom C)).hom (w' g))
          = (0 : (Fin (m + 1 + 1) → G) → C) g
      rw [hcomp, kernel.condition]
      rfl
    rw [groupCohomology.inhomogeneousCochains.d_def] at hgoal
    exact hgoal
  -- Step 2 (crux child): the cohomology class of `normHom C ∘ P` vanishes.
  have hcls := normHomP_class_eq_zero_negDegSeamTargetLiftQGen A B C φ x hx (m + 1)
    y hy w' hw' P hP hz
  -- Generic conversion: zero-class cocycle is a `∂`-coboundary.
  obtain ⟨e, he⟩ := cocycle_isCoboundary_of_class_eq_zero C m
    (fun σ => (normHom C).hom (P σ)) hz hcls
  exact ⟨e, he⟩

/-- **Tate-`H^q` norm-class correction of the section-side seam primitive, `n = 1`**
(crux child `profinite-cup-qgen-bridge-refute-1-1-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p = -2`, base `n = 1`; `foundations:dim-shift`).

General-`q` (`q ≥ 1`) analogue of the base-case norm-class chain
(`exists_ind_invariant_normHom_eq_negDegSeamTargetLift0` →
`exists_normImage_eq_negDegSeamTargetLift0`).  Given a degree-`q` `ind C` primitive
`P` of the norm-vanishing descent-obstruction `(q+1)`-cocycle `D g := ι(w' g)`
(`∂^q P = D`), the norm cochain `normHom C ∘ P` is a `q`-cocycle in `C` (because
`normHom ∘ kernel.ι = 0`); the base `r = negDegSeamPullback … (fun _ => 1)` has ZERO
NORM CLASS (`negDegSeamPullback_zero_mem_kerN`), which — traced through `hw'` and
the norm SES `0 → shiftDown C →ᵢ ind C →N C → 0` (`ind C` induced, so its LES
connecting map `δ : H^q(C) → H^{q+1}(shiftDown C)` is iso) — forces the class of
`normHom C ∘ P` to vanish in `H^q(C)`.  Equivalently there is a correction cochain
`c : (Fin q → G) → ind C` that is a `∂`-cocycle (`∂^q c = 0`) and matches `P`'s
norm pointwise (`normHom C (c σ) = normHom C (P σ)`): write `normHom C ∘ P =
∂^{q-1} e` in `C`, lift `e` through the surjection `normHom C`, and set
`c := ∂^{q-1}(lift)`.  (Unlike the degree-0 base case — where the correction is a
*constant invariant* cochain whose `∂^0` vanishes by invariance — at `q ≥ 1` the
correction is a genuine `∂`-boundary, so the constant-cochain differential argument
does not apply.)  This isolates the genuine remaining Tate-`H^q` content; the
surrounding `_descent` glue then corrects `P` by `c` and pulls the norm-vanishing
primitive back through the mono `kernel.ι (normHom C)`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): Tate-H^q norm correction of seam
-- primitive
theorem exists_ind_normCorrection_negDegSeamTargetLiftQGen
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0)
    (w' : (Fin (q + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                    (shiftDownPairingLeft A B C φ) (q + 1)
                    ((CFT.Foundations.negDegSeamPullback
                        (shiftDownShortComplex_shortExact A) 0 x hx
                          : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                    (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g)
              - (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
                  (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g)
    (P : (Fin q → G) → CFT.Foundations.ind C)
    (hP : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    ∃ c : (Fin q → G) → CFT.Foundations.ind C,
      (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) c = 0
        ∧ ∀ σ : Fin q → G, (normHom C).hom (c σ) = (normHom C).hom (P σ) := by
  classical
  -- MACHINE-CHECKED REDUCTION (packaging glue, mirroring the base-case
  -- `exists_ind_invariant_normHom_eq_negDegSeamTargetLift0`): consume the crux child
  -- `exists_normImage_eq_negDegSeamTargetLiftQGen` (the norm cochain `normHom C ∘ P` is
  -- a coboundary `∂^{q-1} e` in `C`), lift `e` through the surjection `normHom C`, and
  -- boundary it back up to the required correction cochain `c := ∂^{q-1}(lift)`.
  -- Replace `q` by its predecessor form so all differential indices are literal.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  -- Crux child: `normHom C ∘ P = ∂^m e` in `C`.
  obtain ⟨e, he⟩ :=
    exists_normImage_eq_negDegSeamTargetLiftQGen A B C φ x hx (m + 1) y hy w' hw' P hP
  -- `he : ∂^m e = fun σ => normHom C (P σ)` (index `(m+1) - 1` reduces to `m`).
  have he' : (groupCohomology.inhomogeneousCochains C).d m (m + 1) e
      = fun σ : Fin (m + 1) → G => (normHom C).hom (P σ) := he
  -- `normHom C` is the epi of the norm SES, hence pointwise surjective.
  have hsurj : Function.Surjective (normHom C).hom :=
    (Rep.epi_iff_surjective _).1 (shiftDownShortComplex_shortExact C).epi_g
  -- Lift `e` through the surjection to an `ind C`-cochain `e'`.
  obtain ⟨e', he'lift⟩ := hsurj.comp_left (α := Fin m → G) e
  beta_reduce at he'lift
  -- Correction cochain `c := ∂^m e'`.
  refine ⟨(groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d m (m + 1) e', ?_, ?_⟩
  · -- `∂^{m+1} c = ∂^{m+1} ∂^m e' = 0`.
    have := congr($((groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d_comp_d
      m (m + 1) (m + 1 + 1)) e')
    simpa [ModuleCat.comp_apply] using this
  · -- `normHom C (c σ) = ∂^m(normHom C ∘ e') σ = ∂^m e σ = normHom C (P σ)`.
    intro σ
    have hnat := CFT.Foundations.d_comp_cochain (normHom C) (n := m) e'
    -- `∂^m (normHom ∘ e') = normHom ∘ ∂^m e'`; substitute `normHom ∘ e' = e`.
    rw [he'lift] at hnat
    have hval := congrFun hnat σ
    -- `hval : (∂^m e) σ = normHom C ((∂^m e') σ)`.
    rw [he'] at hval
    simpa [Function.comp] using hval.symm

-- Long proof (47 lines), the three questions: (1) necessary? Yes: correct the `ind C` primitive `P`
-- by a norm-image `c` (`P' = P - c`) so that it is norm-vanishing, pull it back pointwise along
-- `kernel.ι`, and check the differential. (2) lemma to extract? Twin of
-- `exists_negDegSeamTargetLift0_shiftDownPrimitive_descent` in degree `q`; the degree shapes differ
-- (`0` vs `q`). (3) suboptimal or circular? No.
/-- **Tate-`H^q` norm-class descent of the section-side seam primitive from an `ind C`
primitive, `n = 1`** (child `profinite-cup-qgen-bridge-refute-1-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p = -2`, base `n = 1`; `foundations:dim-shift`).

General-`q` analogue of the proven-pattern base-case
`exists_negDegSeamTargetLift0_shiftDownPrimitive_descent` (`:5020`).  Given a
degree-`q` `ind C` primitive `P` of the norm-vanishing descent-obstruction
`(q+1)`-cocycle `D g := ι(w' g)` (`∂^q P = D`, which the acyclicity of `ind C`
supplies in the caller `exists_negDegSeamTargetLiftQGen_section_shiftDownPrimitive`),
this descends `P` to a `shiftDown C` primitive `p'` of `w'`.  Isolates the genuine
remaining Tate-`H^q` *norm-class* content: `P` must be corrected by an invariant
norm-class lift forced by the base `r = negDegSeamPullback … (fun _ => 1)` having ZERO
NORM CLASS (`negDegSeamPullback_zero_mem_kerN`), then pulled back through the mono
`kernel.ι (normHom C)` (`negSeam_exact`).  Mirror the q=0 sub-lemma chain
(`exists_ind_invariant_normHom_eq_negDegSeamTargetLift0` →
`exists_normImage_eq_negDegSeamTargetLift0`) one Tate degree up. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): Tate-H^q norm-descent of seam
-- primitive
theorem exists_negDegSeamTargetLiftQGen_section_shiftDownPrimitive_descent
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0)
    (w' : (Fin (q + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                    (shiftDownPairingLeft A B C φ) (q + 1)
                    ((CFT.Foundations.negDegSeamPullback
                        (shiftDownShortComplex_shortExact A) 0 x hx
                          : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                    (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g)
              - (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
                  (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g)
    (P : (Fin q → G) → CFT.Foundations.ind C)
    (hP : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    ∃ p' : (Fin q → G) → CFT.Foundations.shiftDown C,
      (groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d q (q + 1) p'
        = w' := by
  classical
  set ιC := kernel.ι (normHom C) with hιdef
  -- Crux child (Tate-`H^q` norm class): a `∂`-cocycle correction `c` matching `P`'s norm.
  obtain ⟨c, hcd, hcnorm⟩ :=
    exists_ind_normCorrection_negDegSeamTargetLiftQGen A B C φ x hx q y hy w' hw' P hP
  -- Corrected primitive `P' := P - c` (norm-vanishing, same `∂^q` as `P`).
  set P' : (Fin q → G) → CFT.Foundations.ind C := fun σ => P σ - c σ with hP'def
  have hsplit : P' = P - c := by funext σ; simp [hP'def, Pi.sub_apply]
  -- `∂^q P' = ∂^q P - ∂^q c = ∂^q P = fun g => ι(w' g)`.
  have hdP' : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) P'
      = fun g => (ιC).hom (w' g) := by
    rw [hsplit, map_sub, hP, hcd, sub_zero]
  -- `normHom (P' σ) = normHom (P σ) - normHom (c σ) = 0` pointwise.
  have hnorm' : ∀ σ : Fin q → G, (normHom C).hom (P' σ) = 0 := by
    intro σ
    simp only [hP'def, map_sub, hcnorm σ, sub_self]
  -- Pull each `P' σ` back through the mono `ι` into `shiftDown C`.
  have hS := shiftDownShortComplex_shortExact C
  have hpre : ∀ σ : Fin q → G, ∃ pσ : CFT.Foundations.shiftDown C,
      (ιC).hom pσ = P' σ := fun σ => negSeam_exact hS (hnorm' σ)
  choose p hp using hpre
  refine ⟨p, ?_⟩
  -- `(cochainsMap ι).f q p = P'`.
  have hf0 : (groupCohomology.cochainsMap (MonoidHom.id G) ιC).f q p = P' := by
    funext σ; exact hp σ
  -- Naturality square for `cochainsMap ι`.
  have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) ιC :
      groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C) ⟶
        groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).comm q (q + 1)
  have h := ConcreteCategory.congr_hom hcomm p
  simp only [CategoryTheory.comp_apply] at h
  have h' : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
        ((groupCohomology.cochainsMap (MonoidHom.id G) ιC).f q p)
      = (groupCohomology.cochainsMap (MonoidHom.id G) ιC).f (q + 1)
          ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d q (q + 1) p) := h
  rw [hf0, hdP'] at h'
  have key : (groupCohomology.cochainsMap (MonoidHom.id G) ιC).f (q + 1)
      ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d q (q + 1) p)
      = fun g => (ιC).hom (w' g) := h'.symm
  -- `ι` is injective ⇒ `∂^q p = w'`.
  have hinj : Function.Injective (ιC).hom :=
    (Rep.mono_iff_injective ιC).1 inferInstance
  funext g
  have hcf : (ιC).hom
        ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d q (q + 1) p g)
      = (ιC).hom (w' g) := congrFun key g
  exact hinj hcf

-- Long proof (70 lines), the three questions: (1) necessary? Yes: the descent cochain `D` is an
-- `ind C` cocycle (`hcupcocy`, `hDcocy`), hence a coboundary by acyclicity of `ind C` (`hZ`), and
-- the primitive descends (`…_descent`). (2) lemma to extract? Degree-`q` twin of
-- `exists_negDegSeamTargetLift0_shiftDownPrimitive`. (3) suboptimal or circular? No.
/-- **shiftDown-C degree-`q` primitive of the section-side descent obstruction, `n = 1`**
(child obligation `profinite-cup-qgen-bridge-refute-1-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p = -2`, base `n = 1`; `foundations:dim-shift`).

General-`q` analogue of the proven base-case
`exists_negDegSeamTargetLift0_shiftDownPrimitive` (`:5071`).  The norm-vanishing
descent obstruction (`normHom_negDegSeamTargetLiftQGen_section_descentObstruction`)
pulls back pointwise along the mono `kernel.ι (normHom C)` (`negSeam_exact`) to a
`(q+1)`-cochain `w'` in `shiftDown C`; this lemma asserts `w'` is the `∂^q`
coboundary of a degree-`q` `shiftDown C` cochain `p'`.

This is the SINGLE remaining genuine content of the section-side descent — the
Tate-`H^q` norm-class descent, strictly smaller than the parent correction: the
norm-vanishing of the obstruction and the `kernel.ι`-mono pushforward assembly
(`c := ι ∘ p'`) are already machine-checked in
`exists_negDegSeamTargetLiftQGen_section_correction`.  Proof route (mirroring the
base case `:5071`): the obstruction `D g := ι(w' g)` is a genuine `(q+1)`-cocycle
in `ind C` (via `tateNegOneCupCochain_isCocycle` for the shiftDown cup cochain of
the base `r` and `negDegSeamPullback_zero_mem_kerN` for its norm class); since
`ind C` is induced (`isZero_groupCohomology_of_isInduced`), acyclicity supplies an
`ind C` primitive `P` with `∂^q P = D`; the remaining Tate-`H^q` norm-class descent
of `P` to `shiftDown C` is the general-`q` analogue of
`exists_negDegSeamTargetLift0_shiftDownPrimitive_descent`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): shiftDown primitive (deg q)
theorem exists_negDegSeamTargetLiftQGen_section_shiftDownPrimitive
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0)
    (w' : (Fin (q + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                    (shiftDownPairingLeft A B C φ) (q + 1)
                    ((CFT.Foundations.negDegSeamPullback
                        (shiftDownShortComplex_shortExact A) 0 x hx
                          : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                    (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g)
              - (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
                  (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g) :
    ∃ p' : (Fin q → G) → CFT.Foundations.shiftDown C,
      (groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d q (q + 1) p'
        = w' := by
  classical
  -- The base seam element `r` and the shiftDown cup `(q+1)`-cochain it generates
  -- from the `finCongr`-reindexed cocycle `y`.
  set r : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁ :=
    (CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
      (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) with hrdef
  set yr : (Fin (q + 2) → G) → B :=
    (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) with hyrdef
  set cup : (Fin (q + 1) → G) → CFT.Foundations.shiftDown C :=
    tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
      (shiftDownPairingLeft A B C φ) (q + 1) (r (fun _ => 1)) yr with hcupdef
  set L0 : (Fin q → G) → CFT.Foundations.ind C :=
    negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy with hL0def
  set ιC := kernel.ι (normHom C) with hιdef
  -- `D = (fun g => ι(cup g)) - ∂^q L₀` as `ind C` cochains.
  have hDeq : (fun g => (ιC).hom (w' g))
      = (fun g => (ιC).hom (cup g))
        - (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) L0 := by
    rw [hw']
    funext g
    simp only [Pi.sub_apply]
  -- `yr` is a `(q+2)`-cocycle (the `finCongr` reindex preserves the cocycle condition).
  have hyr : inhomogeneousCochains.d B (q + 2) yr = 0 :=
    inhomogeneousCochains_d_finCongr_recast B (show (1 + 1) + q = q + 2 by omega) y hy
  -- Step 1: the shiftDown cup cochain is a `(q+1)`-cocycle, so `∂^(q+1) D = 0`.
  have hcupcocy : (groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d
      (q + 1) (q + 2) cup = 0 := by
    have h := tateNegOneCupCochain_isCocycle (CFT.Foundations.shiftDown A) B
      (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) (r (fun _ => 1))
      (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
        (shiftDownShortComplex_shortExact A) x hx) q yr hyr
    rw [hcupdef, groupCohomology.inhomogeneousCochains.d_def (CFT.Foundations.shiftDown C) (q + 1)]
    exact h
  have hDcocy : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d (q + 1) (q + 2)
      (fun g => (ιC).hom (w' g)) = 0 := by
    rw [hDeq, map_sub]
    -- `∂∂L₀ = 0`.
    have hdd : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d (q + 1) (q + 2)
        ((groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) L0) = 0 := by
      have h := ConcreteCategory.congr_hom
        (HomologicalComplex.d_comp_d
          (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)) q (q + 1) (q + 2)) L0
      simpa [CategoryTheory.comp_apply] using h
    -- `∂(fun g => ι(cup g)) = ι(∂cup) = 0` via the `cochainsMap ι` comm square.
    have hcomm := ConcreteCategory.congr_hom
      ((groupCohomology.cochainsMap (MonoidHom.id G) ιC :
          groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C) ⟶
            groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).comm (q + 1) (q + 2)) cup
    simp only [CategoryTheory.comp_apply] at hcomm
    have hKF : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d (q + 1) (q + 2)
        (fun g => (ιC).hom (cup g)) = 0 := by
      have e : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d (q + 1) (q + 2)
            (fun g => (ιC).hom (cup g))
          = (groupCohomology.cochainsMap (MonoidHom.id G) ιC).f (q + 2)
              ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d
                (q + 1) (q + 2) cup) :=
        hcomm
      rw [e, hcupcocy]
      exact map_zero _
    rw [hKF, hdd, sub_zero]
  -- Step 2: acyclicity of `ind C` gives a degree-`q` primitive `P` of `D`.
  have hZ : CategoryTheory.Limits.IsZero
      (groupCohomology (CFT.Foundations.ind C) (q + 1)) :=
    CFT.Foundations.isZero_groupCohomology_of_isInduced
      (CFT.Foundations.isInduced_ind C) q
  obtain ⟨P, hP⟩ := cocycle_isCoboundary_of_isZero_H (CFT.Foundations.ind C) q hZ
    (fun g => (ιC).hom (w' g)) hDcocy
  -- Step 3: descend `P` to `shiftDown C` (the remaining Tate-`H^q` norm-class content).
  exact exists_negDegSeamTargetLiftQGen_section_shiftDownPrimitive_descent
    A B C φ x hx q y hy w' hw' P hP

/-- **Norm-vanishing acyclicity correction for the section-side `(q+1)`-degree cup
target lift, `n = 1`** (deliverable of `profinite-cup-qgen-bridge-refute-1-1-1`;
blueprint `cup:tate-explicit`, Prop. 2.14, case `p = -2`, base `n = 1`;
`foundations:dim-shift`).

PROVEN here (general-`q` analogue of the proven-pattern base-case
`exists_negDegSeamTargetLift0_correction`, `:5179`): the correction is `c := ι ∘ p'`
where `p'` is the `shiftDown C` degree-`q` primitive of the norm-vanishing
obstruction supplied by `exists_negDegSeamTargetLiftQGen_section_shiftDownPrimitive`
(the only remaining sorry, child `refute-1-1-1-1`).  Norm-vanishing of `c` is
`normHom ∘ kernel.ι = 0` (`kernel.condition`); the descent identity `∂^q c =
obstruction` follows from the `cochainsMap (kernel.ι) `comm square and
`∂^q p' = w'`.  Consumed by
`tateNegOneCupCochain_negDegSeamPullback_ind_targetLift_descent`.

General-`q` analogue of the proven-pattern base-case correction
`exists_negDegSeamTargetLift0_correction` (`:5179`).  The naive `Ind_G C` target
lift `negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy` (the `Phi`/`Psi` naive lift
built from the outer `x`) has the CORRECT `normHom C` LIFT
(`normHom_negDegSeamTargetLiftQGen`) but the WRONG differential: the section-side
descent obstruction
`kernel.ι (normHom C) ∘ a − ∂^q (negDegSeamTargetLiftQGen …)` (with `a` the
section-based `tateNegOneCupCochain` cup cochain) is genuinely section-dependent
(the pointwise section = canonical identity is C2-REFUTED; see
`tasks/sources/QGEN-SECTION-BRIDGE-REFUTATION.md`).  That obstruction IS
norm-vanishing — its first term lies in `ker(normHom C)` (`normHom ∘ kernel.ι = 0`)
and its second is `∂^q (normHom C ∘ nlift) = ∂^q (Phi C q (tateNegCupCochain …))`,
whose differential vanishes because the source `q`-cochain is a cocycle — hence a
NORM-VANISHING `Ind_G C` primitive `c` with
`∂^q c = kernel.ι ∘ a − ∂^q nlift` exists by Tate-acyclicity of `ind C` plus the
`shiftDownShortComplex_shortExact C` exactness (`negSeam_exact`), exactly as one
Tate level down.  Combining `c` with the (LIFT-correct) naive lift yields the
corrected section target lift consumed by
`tateNegOneCupCochain_negDegSeamPullback_ind_targetLift_descent`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): section (q+1) target-lift correction
theorem exists_negDegSeamTargetLiftQGen_section_correction
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    ∃ c : (Fin q → G) → CFT.Foundations.ind C,
      (∀ σ : Fin q → G, (normHom C).hom (c σ) = 0) ∧
      (∀ g : Fin (q + 1) → G,
        (kernel.ι (normHom C)).hom
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                (shiftDownPairingLeft A B C φ) (q + 1)
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx
                      : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g)
          - (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
              (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy) g
        = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) c g) := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  have hnorm := normHom_negDegSeamTargetLiftQGen_section_descentObstruction A B C φ x hx q y hy
  -- Pull the norm-vanishing obstruction back pointwise through the mono `kernel.ι`.
  choose w' hw'pt using (fun g => negSeam_exact hS (hnorm g))
  -- The genuine remaining content: `w'` is a `∂^q` coboundary in `shiftDown C`.
  obtain ⟨p', hp'⟩ :=
    exists_negDegSeamTargetLiftQGen_section_shiftDownPrimitive A B C φ x hx q y hy w'
      (funext hw'pt)
  refine ⟨fun σ => (kernel.ι (normHom C)).hom (p' σ), ?_, ?_⟩
  · -- Norm-vanishing: `normHom ∘ kernel.ι = 0`.
    intro σ
    have hcomp : (normHom C).hom ((kernel.ι (normHom C)).hom (p' σ))
        = (kernel.ι (normHom C) ≫ normHom C).hom (p' σ) := rfl
    rw [hcomp, kernel.condition]
    rfl
  · -- Descent: `∂^q (ι ∘ p') = ι ∘ (∂^q p') = ι ∘ w' = obstruction`.
    intro g
    have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).comm q (q + 1)
    have h := ConcreteCategory.congr_hom hcomm p'
    simp only [CategoryTheory.comp_apply] at h
    have hstep : (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
          (fun σ => (kernel.ι (normHom C)).hom (p' σ))
        = fun g' => (kernel.ι (normHom C)).hom (w' g') := by
      calc (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
            (fun σ => (kernel.ι (normHom C)).hom (p' σ))
          = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
              ((groupCohomology.cochainsMap (MonoidHom.id G)
                (kernel.ι (normHom C))).f q p') := rfl
        _ = (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (q + 1)
              ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d q (q + 1)
                p') := h
        _ = (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (q + 1) w' := by
              rw [hp']
        _ = fun g' => (kernel.ι (normHom C)).hom (w' g') := rfl
    rw [hstep]
    exact (hw'pt g).symm

/-- **Section-side `Ind_G C` target-lift descent for the `n = 1` `(q+1)`-degree cup**
(child obligation `profinite-cup-qgen-bridge-refute-1-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p = -2`, base `n = 1`; `foundations:dim-shift`).

The section-based `(q+1)`-cochain `a = tateNegOneCupCochain … (negDegSeamPullback …
(fun _ => 1)) …` (valued in `shiftDown C = ker(normHom C)`), pushed into `Ind_G C`
along the mono `kernel.ι (normHom C)`, is the `Ind_G C` coboundary `∂^q u` of a
degree-`q` cochain `u` that lifts the SAME source `q`-cochain along `normHom C` as
the canonical target lift `negDegSeamTargetLiftQGen` does — i.e. `normHom C ∘ u =
normHom C ∘ negDegSeamTargetLiftQGen …`.  Existence is guaranteed by
`Ind_G`-acyclicity (the pushed cocycle is a boundary) plus the shared source-class
control (both the section-dependent and section-free representatives push to the
SAME source Tate class); the section-dependent `negDegSeamW`/acyclicity descent
(`kernelι_negDegSeamCupCochain_eq_d_targetLift0`, `negSeamTargetLift0`) supplies the
explicit `u`.  Consumed by
`tateNegOneCupCochain_negDegSeamPullback_sub_canon_isCoboundary` via a `kernel.ι`-mono
coboundary reduction. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): section-side ind target-lift descent
theorem tateNegOneCupCochain_negDegSeamPullback_ind_targetLift_descent
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    ∃ u : (Fin q → G) → CFT.Foundations.ind C,
      (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f q u
          = (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f q
              (negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy)
        ∧ (kernel.ι (normHom C)).hom ∘
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                (shiftDownPairingLeft A B C φ) (q + 1)
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx
                      : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
                (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))))
          = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1) u := by
  classical
  -- MACHINE-CHECKED LOSSY REDUCTION (general-`q` analogue of the proven-pattern
  -- base-case assembly `exists_negDegSeamTargetLift0`): `u := nlift + c`, where the
  -- naive lift `negDegSeamTargetLiftQGen` supplies the (correct) `normHom` LIFT and
  -- `c` is the NORM-VANISHING acyclicity correction fixing the descent.  The
  -- remaining genuine content (the Tate-H^q correction) is
  -- `exists_negDegSeamTargetLiftQGen_section_correction`.
  obtain ⟨c, hc0, hcd⟩ :=
    exists_negDegSeamTargetLiftQGen_section_correction A B C φ x hx q y hy
  refine ⟨negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy + c, ?_, ?_⟩
  · -- LIFT (a): `normHom` is additive; the correction is norm-vanishing.
    rw [map_add]
    have hc : (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f q c = 0 := by
      funext σ; exact hc0 σ
    rw [hc, add_zero]
  · -- DESCENT (b): `∂(nlift + c) = ∂ nlift + ∂ c`, and `∂ c = kernel.ι ∘ a − ∂ nlift`.
    funext g
    rw [Function.comp_apply, map_add, Pi.add_apply, ← hcd g]
    abel

-- Long proof (74 lines), the three questions: (1) necessary? Yes: the two lifts `u` (section) and
-- `ub` (canonical) have the same norm, so `u - ub` pulls back to a `shiftDown C` cochain `w`, and
-- the coboundary identity is checked through the mono `cochainsMap (kernel.ι)` (`hmono`, `hw0`,
-- `hRHS`, `hLHS`). (2) lemma to extract? The same mono argument occurs in its `q0` twin and in
-- `exists_shiftDown_coboundary_snakeDescent_sub_cup`; a shared lemma "two lifts with equal norm
-- differ by a pulled-back coboundary" is filed as follow-up work (task notes) because the three
-- consumers phrase the degree as `0 + 1`, `1` and `q + 1`. (3) suboptimal or circular? No.
/-- **Section→canonical class-reconciliation coboundary at degree `q + 1`**
(deliverable of `profinite-cup-qgen-bridge-refute-1`, discharged by
`profinite-cup-qgen-bridge-refute-1-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p = -2`, base `n = 1`; `foundations:dim-shift`).

CORRECTED replacement of the C2-REFUTED canonical-matching chain
(`tateNegOneCupCochain_negDegSeamPullback_residual_pairing_vanish`,
`…_sub_canon_pairing_vanish`, `…_eq_canon_sum`; see
`tasks/sources/QGEN-SECTION-BRIDGE-REFUTATION.md`,
`tasks/sources/qgen-section-bridge-c2-probe.py`).  The section-based `(q+1)`-cochain
`tateNegOneCupCochain (shiftDown A) … (negDegSeamPullback … (fun _=>1)) …` and the
section-FREE canonical PP cochain
`Phi (shiftDown C) (q+1) (tateNegCupCochain … (negDegSeamPullbackCanon A 0 x hx) …)`
are **NOT equal as cochains**: the `negSeamSection` (`Classical.choose`) dependence
survives pointwise in the ind-coordinate and the section-free side cannot match it
(the aggregate residual is nonzero on every C2 seed 0–7).

They are, however, **cohomologous**: their difference is a coboundary in
`shiftDown C`, exhibited by the section-DEPENDENT `negDegSeamW`/acyclicity descent
architecture (`kernelι_negDegSeamCupCochain_eq_d_targetLift0`, `negSeamTargetLift0`,
mirroring the proven `p = -1` case and the completed base-descent repair) — the
`W` is kept on both sides so the identity holds.  This existence is exactly what the
class-level bridge `tateCup_explicit_pNeg_base_bridge` consumes (via
`tateCocycleClass_eq_of_coboundary`).  The class equality is blueprint-faithful
(Prop. 2.14, case `p ≤ -2`, holds — only the over-decomposed cochain identity was
false), so this existence is TRUE. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): section→canon class coboundary
theorem tateNegOneCupCochain_negDegSeamPullback_sub_canon_isCoboundary
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    ∃ w : (Fin q → G) → (CFT.Foundations.shiftDown C),
      (fun g =>
          tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) (q + 1)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g
        - CFT.Cup.Phi (CFT.Foundations.shiftDown C) (q + 1)
            (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) (0 + 1) (q + 1)
              (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
                (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
              (CFT.Cup.Psi B ((0 + 1) + (q + 1))
                (fun gg : Fin ((0 + 1) + (q + 1)) → G =>
                  y (fun i =>
                    gg (finCongr (show (0 + 2) + q = (0 + 1) + (q + 1) by omega) i))))) g)
      = inhomogeneousCochains.d (CFT.Foundations.shiftDown C) q w := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  -- **Section side** (ind-`C` target lift with descent + `normHom`-agreement).
  obtain ⟨u, hu_norm, hu_desc⟩ :=
    tateNegOneCupCochain_negDegSeamPullback_ind_targetLift_descent A B C φ x hx q y hy
  -- **Canonical side** (section-FREE `Phi`/`Psi` descent onto the same-shape lift).
  have hb := kernelι_PP_eq_d_targetLiftQGen A B C φ 0 x hx q y hy
  set ub := negDegSeamTargetLiftQGen A B C φ 0 x hx q y hy with hubdef
  -- Both ind lifts agree along `normHom C`, so `u g - ub g ∈ ker(normHom C)`.
  have hnormeq : (normHom C).hom ∘ u = (normHom C).hom ∘ ub := by
    have h := hu_norm
    rw [groupCohomology.cochainsMap_id_f_apply, groupCohomology.cochainsMap_id_f_apply] at h
    exact h
  have hnorm : ∀ g : Fin q → G, (shiftDownShortComplex C).g.hom (u g - ub g) = 0 := by
    intro g
    change (normHom C).hom (u g - ub g) = 0
    rw [map_sub]
    have hpt := congrFun hnormeq g
    simp only [Function.comp_apply] at hpt
    rw [hpt, sub_self]
  -- Pointwise `ker(normHom C)`-witness `w` of the difference of the two lifts.
  choose w hwpt using (fun g => negSeam_exact hS (hnorm g))
  refine ⟨w, ?_⟩
  rw [← groupCohomology.inhomogeneousCochains.d_def (CFT.Foundations.shiftDown C) q]
  -- `kernel.ι (normHom C)` is a mono on cochains; reduce the coboundary equality there.
  have hmono : Function.Injective
      ⇑(ConcreteCategory.hom ((groupCohomology.cochainsMap (MonoidHom.id G)
        (kernel.ι (normHom C))).f (q + 1))) :=
    (ModuleCat.mono_iff_injective _).1
      (groupCohomology.cochainsMap_id_f_map_mono (kernel.ι (normHom C)) (q + 1))
  have hw0 : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f q w
      = fun g => u g - ub g := by
    rw [groupCohomology.cochainsMap_id_f_apply]; funext g; exact hwpt g
  -- RHS: `cochainsMap` commutes with `∂`.
  have hRHS : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (q + 1)
        ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d q (q + 1) w)
      = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
          ((groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f q w) := by
    have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).comm q (q + 1)
    have h := ConcreteCategory.congr_hom hcomm w
    simp only [CategoryTheory.comp_apply] at h
    exact h.symm
  -- LHS: the folded difference maps to `∂(u - ub)` via the two descent identities.
  have hLHS : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (q + 1)
        (fun g =>
          tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) (q + 1)
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx
                    : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (fun gg => y (fun i => gg (finCongr (show (1 + 1) + q = q + 2 by omega) i))) g
            - CFT.Cup.Phi (CFT.Foundations.shiftDown C) (q + 1)
                (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
                  (shiftDownPairingLeft A B C φ) (0 + 1) (q + 1)
                  (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
                    (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
                  (CFT.Cup.Psi B ((0 + 1) + (q + 1))
                    (fun gg : Fin ((0 + 1) + (q + 1)) → G =>
                      y (fun i =>
                        gg (finCongr (show (0 + 2) + q = (0 + 1) + (q + 1) by omega) i))))) g)
      = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d q (q + 1)
          (fun g => u g - ub g) := by
    rw [groupCohomology.cochainsMap_id_f_apply]
    funext g
    have hsub : (fun g : Fin q → G => u g - ub g) = u - ub := rfl
    simp only [Function.comp_apply]
    refine (map_sub (kernel.ι (normHom C)).hom _ _).trans ?_
    rw [hsub, map_sub, Pi.sub_apply]
    congr 1
    · exact congrFun hu_desc g
    · exact congrFun hb g
  exact hmono (by rw [hLHS, hRHS, hw0])


-- Long proof (70 lines), the three questions: (1) necessary? Yes: the target seam identity
-- `tateNegCupCochain_tateδ_target`, the second-slot recast `(1 + 1) + q = q + 2`, and the
-- coboundary `w` closing the class equality (`tateCocycleClass_eq_of_coboundary`). (2) lemma to
-- extract? Each step is a lemma; the remainder is the recast statement. (3) suboptimal or circular?
-- No.
/-- **Residual shiftDown/target bridge for the `n = 1` (source degree `-2`) base
case of `tateCup_explicit_pNeg`** (child obligation
`profinite-cup-1-1-1-1-3-2-4-1-1`; blueprint `cup:tate-explicit`, Prop. 2.14,
case `p ≤ -2`, base `n = 1`).

After the mechanical connecting-map cancellation and first-slot dimension shift
(`tateCup_explicit_pNeg_base` below), the base case reduces to this pure
shiftDown/target identity: the shiftDown `(-1)`-cup on `tateNegOneClass (shiftDown
A)` (the `ker N_G` model at Tate degree `-1`, since the first slot lands there —
`tateNegClass` is unavailable as it needs `[NeZero 0]`) equals the target `TateCohomology.δ`
of the source PP cup class, up to the degree `eqToHom`.  Discharging it requires
(a) the `j = 1` explicit-cochain collapse `tateNegOneCupCochain ↔ Phi(tateNegCupCochain
1 (q+1))` and (b) the `n = 0` section-vs-canon seam reconciliation
(`negDegSeamPullback` vs `negDegSeamPullbackCanon`), then the target-seam
`tateNegCupCochain_tateδ_target` (which needs the `n = 0` shiftDown PP cocycle
witness `hcoc`).  See `profinite-cup-1-1-1-1-3-2-4-1` notes. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, n = 1): residual shiftDown/target bridge
theorem tateCup_explicit_pNeg_base_bridge (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0)
    (hcocycle : inhomogeneousCochains.d C q
        (CFT.Cup.Phi C q
          (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
            (CFT.Cup.Psi B ((0 + 1 + 1) + q) y))) = 0) :
    (tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) (-1) ((((1 + 1) + q : ℕ)) : ℤ)).hom
        (tateNegOneClass (CFT.Foundations.shiftDown A)
            ((CFT.Foundations.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) 0 x hx
                  : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
            (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
              (shiftDownShortComplex_shortExact A) x hx)
          ⊗ₜ[k] tateCocycleClass B ((1 + 1) + q) y hy)
      = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
          (show ((q : ℤ) + 1) = (-1) + ((((1 + 1) + q : ℕ)) : ℤ) by
            push_cast; ring))).hom
          ((TateCohomology.δ (shiftDownShortComplex_shortExact C) ((q : ℕ) : ℤ)).hom
            (tateCocycleClass C q
              (CFT.Cup.Phi C q
                (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
                  (CFT.Cup.Psi B ((0 + 1 + 1) + q) y)))
              hcocycle)) := by
  -- (RHS) target-seam: descend the source PP class along `TateCohomology.δ` to the shiftDown
  -- PP class at degree `q + 1` (needs the `n = 0` shiftDown PP cocycle witness
  -- `hcoc`, child `profinite-cup-1-1-1-1-3-2-4-1-1-2`).
  have hcoc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (q + 1)
      (CFT.Cup.Phi (CFT.Foundations.shiftDown C) (q + 1)
        (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
          (shiftDownPairingLeft A B C φ) (0 + 1) (q + 1)
          (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
            (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
          (CFT.Cup.Psi B ((0 + 1) + (q + 1))
            (fun gg : Fin ((0 + 1) + (q + 1)) → G =>
              y (fun i =>
                gg (finCongr (show (0 + 2) + q = (0 + 1) + (q + 1) by omega) i)))))) = 0 :=
    tateCup_explicit_pNeg_base_bridge_hcoc A B C φ x hx q y hy
  have hseam := tateNegCupCochain_tateδ_target A B C φ 0 x hx q y hy hcocycle hcoc
  rw [hseam]
  -- (LHS) reshape the second slot `(1+1)+q → q+2` and expand the shiftDown
  -- `(-1)`-cup via `tateCup_explicit_pNegOne_q_ge_two` (`m := q`).
  have hL : (1 + 1) + q = q + 2 := by omega
  have hy' : inhomogeneousCochains.d B (q + 2)
      (fun gg => y (fun i => gg (finCongr hL i))) = 0 :=
    inhomogeneousCochains_d_finCongr_recast B hL y hy
  rw [tateCup_secondSlot_lenRecast (shiftDown A) B (shiftDown C)
        (shiftDownPairingLeft A B C φ) (-1 : ℤ) hL _ y hy
        (fun gg => y (fun i => gg (finCongr hL i))) hy' rfl]
  rw [tateCup_explicit_pNegOne_q_ge_two (shiftDown A) B (shiftDown C)
        (shiftDownPairingLeft A B C φ)
        ((CFT.Foundations.negDegSeamPullback
            (shiftDownShortComplex_shortExact A) 0 x hx
              : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
        (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
          (shiftDownShortComplex_shortExact A) x hx)
        q (fun gg => y (fun i => gg (finCongr hL i))) hy']
  -- Residual: the two `(q+1)`-cochain class terms are COHOMOLOGOUS, NOT equal as
  -- cochains.  The former route matched the section-based `tateNegOneCupCochain`
  -- (on `negDegSeamPullback`) against the section-FREE canonical `Phi ∘
  -- tateNegCupCochain` (on `negDegSeamPullbackCanon`) as a cochain identity — that
  -- is C2-REFUTED (tasks/sources/QGEN-SECTION-BRIDGE-REFUTATION.md; the deleted
  -- `tateNegOneCupCochain_negDegSeamPullback_{residual,sub_canon}_pairing_vanish`,
  -- `…_eq_canon_sum`).  Correct route: the two cocycles differ by a coboundary in
  -- `shiftDown C` (section-dependent `negDegSeamW`/acyclicity descent, keeping the
  -- `W` on both sides), so their `tateCocycleClass`es coincide via
  -- `tateCocycleClass_eq_of_coboundary`.  Coboundary existence: child
  -- `profinite-cup-qgen-bridge-refute-1-1`.
  obtain ⟨w, hw⟩ :=
    tateNegOneCupCochain_negDegSeamPullback_sub_canon_isCoboundary A B C φ x hx q y hy
  have hcls := tateCocycleClass_eq_of_coboundary (CFT.Foundations.shiftDown C) q
    (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
      (shiftDownPairingLeft A B C φ) (q + 1)
      ((CFT.Foundations.negDegSeamPullback
          (shiftDownShortComplex_shortExact A) 0 x hx
            : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
      (fun gg => y (fun i => gg (finCongr hL i))))
    (CFT.Cup.Phi (CFT.Foundations.shiftDown C) (q + 1)
      (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) (0 + 1) (q + 1)
        (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
          (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
        (CFT.Cup.Psi B ((0 + 1) + (q + 1))
          (fun gg : Fin ((0 + 1) + (q + 1)) → G =>
            y (fun i =>
              gg (finCongr (show (0 + 2) + q = (0 + 1) + (q + 1) by omega) i))))))
    (tateNegOneCupCochain_isCocycle (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
      (shiftDownPairingLeft A B C φ) _
      (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
        (shiftDownShortComplex_shortExact A) x hx) q _ hy')
    hcoc w hw
  rw [← hcls]
  simp only [tateCocycleClass, ← ConcreteCategory.comp_apply, Category.assoc,
    eqToHom_trans]

/-- **Base case (`n = 1`, source degree `-2`) of `tateCup_explicit_pNeg`**
(child obligation `profinite-cup-1-1-1-1-3-2-4-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p ≤ -2`, base `n = 1`).

The `m = 0` instance of `tateCup_explicit_pNeg_aux`, extracted as a top-level
theorem (mirroring `tateCup_negOne_transport`) so the heavy connecting-map
cancellation does not blow the default heartbeats when done inline in the aux
`zero` branch.

Machine-checked reduction: the first-slot dimension shift
(`tateCup_shiftDown_delta_left_pNeg1_qgen`) lands on `tateNegOneClass (shiftDown
A)` (degree `-1`), and the target connecting map (`TateCohomology.δ`, an iso by Ind-acyclicity
of the middle, `isIso_tateδ_of_acyclic_middle`) together with the degree `eqToHom`
are cancelled by injectivity, mirroring `tateCup_negOne_transport`.  The residual
pure shiftDown/target identity is `tateCup_explicit_pNeg_base_bridge`
(`profinite-cup-1-1-1-1-3-2-4-1-1`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -2, base n = 1)
theorem tateCup_explicit_pNeg_base (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (q : ℕ) [NeZero q] (y : (Fin ((1 + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + q) y = 0) :
    (tateCup (k := k) (G := G) A B C φ (-2)
        ((((1 + 1) + q : ℕ)) : ℤ)).hom
        (tateNegClass A 1 x hx ⊗ₜ[k]
          tateCocycleClass B ((1 + 1) + q) y hy) =
      have hhom : CFT.Cup.IsHomogeneous C
            (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
              (CFT.Cup.Psi B ((0 + 1 + 1) + q) y)) ∧
          CFT.Cup.homogD C q
            (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
              (CFT.Cup.Psi B ((0 + 1 + 1) + q) y)) = 0 :=
        tateNegCupCochain_isCocycle A B C φ 1 x hx q
          (CFT.Cup.Psi B ((0 + 1 + 1) + q) y)
          (CFT.Cup.isHomogeneous_Psi B ((0 + 1 + 1) + q) y)
          (CFT.Cup.homogD_Psi_eq_zero B ((0 + 1 + 1) + q) y hy)
      have hcocycle : inhomogeneousCochains.d C q
          (CFT.Cup.Phi C q
            (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
              (CFT.Cup.Psi B ((0 + 1 + 1) + q) y))) = 0 := by
        exact d_Phi_eq_zero_of_isCocycle C q hhom
      (eqToHom (congrArg (tateCohomology C)
          (by push_cast; ring :
            ((q : ℕ) : ℤ) = (-2) + ((((1 + 1) + q : ℕ)) : ℤ)))).hom
        (tateCocycleClass C q
          (CFT.Cup.Phi C q
            (tateNegCupCochain A B C φ (0 + 1 + 1) q (x : (Fin (1 + 1) → G) → A)
              (CFT.Cup.Psi B ((0 + 1 + 1) + q) y)))
          hcocycle) := by
  -- Naturality of `TateCohomology.δ` past the degree `eqToHom` (copied from
  -- `tateCup_negOne_transport`).
  have tδeq : ∀ (p1 p2 : ℤ) (h : p1 = p2) (t : tateCohomology C p1),
      (TateCohomology.δ (shiftDownShortComplex_shortExact C) p2).hom
          ((eqToHom (congrArg (tateCohomology C) h)).hom t)
        = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
            (by rw [h] : p1 + 1 = p2 + 1))).hom
            ((TateCohomology.δ (shiftDownShortComplex_shortExact C) p1).hom t) := by
    intro p1 p2 h t; subst h; simp only [eqToHom_refl, ModuleCat.id_apply]
  -- Cancel the target connecting map (iso by Ind-acyclic middle) and degree `eqToHom`.
  have := isIso_tateδ_of_acyclic_middle (shiftDownShortComplex_shortExact C)
    (fun n => isZero_tateCohomology_ind_full C n) (-2 + ((((1 + 1) + q : ℕ)) : ℤ))
  apply (ModuleCat.mono_iff_injective
    (TateCohomology.δ (shiftDownShortComplex_shortExact C)
      (-2 + ((((1 + 1) + q : ℕ)) : ℤ)))).1 inferInstance
  apply (ModuleCat.mono_iff_injective
    (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
      (show ((-2 + ((((1 + 1) + q : ℕ)) : ℤ)) + 1)
          = ((-2 + 1) + ((((1 + 1) + q : ℕ)) : ℤ)) by ring)))).1 inferInstance
  -- LHS: first-slot dimension shift onto `tateNegOneClass (shiftDown A)`.
  -- RHS: slide the degree `eqToHom` past `TateCohomology.δ`, collapse the two `eqToHom`s.
  rw [tateCup_shiftDown_delta_left_pNeg1_qgen A B C φ x hx q y hy,
    tδeq ((q : ℕ) : ℤ) (-2 + ((((1 + 1) + q : ℕ)) : ℤ)) (by push_cast; ring),
    ← ModuleCat.comp_apply, eqToHom_trans]
  -- Residual pure shiftDown/target identity.
  exact tateCup_explicit_pNeg_base_bridge A B C φ x hx q y hy _

-- Long proof (107 lines), the three questions: (1) necessary? Mostly: Nat induction on the source
-- degree; the base is `tateCup_explicit_pNeg_base`, the step reduces by
-- `tateCup_shiftDown_delta_left_negSucc`, recasts the second slot (`tateCup_secondSlot_lenRecast`),
-- applies `ih` on the shiftDown first slot and descends along `tateNegCupCochain_tateδ_target`;
-- most of the length is the statements of the two cocycle witnesses and the degree normalisation
-- `Int.negSucc (m+1+1) + 1 = Int.negSucc (m+1)`. (2) lemma to extract? Done in this pass for the
-- repeated cocycle check (`d_Phi_eq_zero_of_isCocycle`, 113 → 107 lines); `tδeq` cannot use
-- `tateδ_hom_eqToHom` (object `C` vs `X₃`). Intrinsic length, justified here. (3) suboptimal or
-- circular? No: `ih` is used once, at the shiftDown modules.
/-- **Induction driver for the `p ≤ -2` explicit Tate cup formula.**

The generalized (over `A B C φ x q y`) statement of `tateCup_explicit_pNeg` at
source degree `Int.negSucc (m + 1)`, phrased so that `m` can be inducted on with
the induction hypothesis `ih` available at `Int.negSucc m` for the `shiftDown`
data.  The two branches are the genuinely distinct obligations of the induction:

* base `m = 0` (source degree `-2`, `n = 1`): the transition into the `p = -1`
  layer, which cannot use `tateCup_shiftDown_delta_left_negSucc` (its `[NeZero n]`
  fails at `n = 0`) and instead lands on `tateNegOneClass (shiftDown A)`
  (`profinite-cup-1-1-1-1-3-2-4-1`);
* step `m + 1` (source degree `Int.negSucc (m + 2) ≤ -3`): the general shiftDown
  transport step combining `tateCup_shiftDown_delta_left_negSucc` (first-slot
  reduction), `ih` at `Int.negSucc (m + 1)` on the seam-pulled first slot,
  `tateNegClass_negDegSeamPullbackCanon_eq` (reconcile the arbitrary-section and
  canonical seam pullbacks), and `tateNegCupCochain_tateδ_target` (target seam),
  cancelling the connecting-map isomorphism (`isIso_tateδ_of_acyclic_middle` on
  the Ind-acyclic middle) and the degree `eqToHom`
  (`profinite-cup-1-1-1-1-3-2-4-2`).

The induction skeleton (this theorem's tactic block) is machine-checked; the two
branches are the two child obligations. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2): induction driver
theorem tateCup_explicit_pNeg_aux :
    ∀ (m : ℕ) (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
      (x : Rep.EquivariantValueFun A (Fin ((m + 1) + 1) → G))
      (hx : CFT.Foundations.IsCompleteResolutionCocycle A (m + 1) x)
      (q : ℕ) [NeZero q] (y : (Fin (((m + 1) + 1) + q) → G) → B)
      (hy : inhomogeneousCochains.d B (((m + 1) + 1) + q) y = 0),
    (tateCup (k := k) (G := G) A B C φ (Int.negSucc (m + 1))
        ((((m + 1) + 1) + q : ℕ) : ℤ)).hom
        (tateNegClass A (m + 1) x hx ⊗ₜ[k]
          tateCocycleClass B (((m + 1) + 1) + q) y hy) =
      have hhom : CFT.Cup.IsHomogeneous C
            (tateNegCupCochain A B C φ ((m + 1) + 1) q (x : (Fin ((m + 1) + 1) → G) → A)
              (CFT.Cup.Psi B (((m + 1) + 1) + q) y)) ∧
          CFT.Cup.homogD C q
            (tateNegCupCochain A B C φ ((m + 1) + 1) q (x : (Fin ((m + 1) + 1) → G) → A)
              (CFT.Cup.Psi B (((m + 1) + 1) + q) y)) = 0 :=
        tateNegCupCochain_isCocycle A B C φ (m + 1) x hx q
          (CFT.Cup.Psi B (((m + 1) + 1) + q) y)
          (CFT.Cup.isHomogeneous_Psi B (((m + 1) + 1) + q) y)
          (CFT.Cup.homogD_Psi_eq_zero B (((m + 1) + 1) + q) y hy)
      have hcocycle : inhomogeneousCochains.d C q
          (CFT.Cup.Phi C q
            (tateNegCupCochain A B C φ ((m + 1) + 1) q (x : (Fin ((m + 1) + 1) → G) → A)
              (CFT.Cup.Psi B (((m + 1) + 1) + q) y))) = 0 := by
        exact d_Phi_eq_zero_of_isCocycle C q hhom
      (eqToHom (congrArg (tateCohomology C)
          (by push_cast [Int.negSucc_eq]; ring :
            ((q : ℕ) : ℤ)
              = Int.negSucc (m + 1) + ((((m + 1) + 1) + q : ℕ) : ℤ)))).hom
        (tateCocycleClass C q
          (CFT.Cup.Phi C q
            (tateNegCupCochain A B C φ ((m + 1) + 1) q (x : (Fin ((m + 1) + 1) → G) → A)
              (CFT.Cup.Psi B (((m + 1) + 1) + q) y)))
          hcocycle) := by
  intro m
  induction m with
  | zero =>
      intro A B C φ hDE x hx q hq y hy
      have := hDE; have := hq
      -- Base case `m = 0`, i.e. source degree `Int.negSucc 1 = -2` (`n = 1`),
      -- extracted as `tateCup_explicit_pNeg_base` (heartbeat-heavy connecting-map
      -- cancellation done there, not inline).
      exact @tateCup_explicit_pNeg_base k G _ _ _ A B C hDE φ x hx q hq y hy
  | succ m ih =>
      -- Inductive step `m ↦ m + 1`: reduce source degree `Int.negSucc (m + 2)` to
      -- `Int.negSucc (m + 1)` via `tateCup_shiftDown_delta_left_negSucc`, apply
      -- `ih` on the seam-pulled `shiftDown` first slot, and descend along
      -- `tateNegCupCochain_tateδ_target`, cancelling the connecting-map iso.
      intro A B C φ hDE x hx q hq y hy
      have hSC := shiftDownShortComplex_shortExact C
      have tδeq : ∀ (p1 p2 : ℤ) (h : p1 = p2) (t : tateCohomology C p1),
          (TateCohomology.δ hSC p2).hom
              ((eqToHom (congrArg (tateCohomology C) h)).hom t)
            = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
                (by rw [h] : p1 + 1 = p2 + 1))).hom
                ((TateCohomology.δ hSC p1).hom t) := by
        intro p1 p2 h t; subst h; simp only [eqToHom_refl, ModuleCat.id_apply]
      have hd := tateCup_shiftDown_delta_left_negSucc A B C φ (m + 1) x hx
        ((((m + 1) + 1) + 1) + q) y hy
      have : IsIso (TateCohomology.δ hSC
          (Int.negSucc (m + 1 + 1) + ((((m + 1) + 1) + 1 + q : ℕ) : ℤ))) :=
        isIso_tateδ_of_acyclic_middle hSC
          (fun n => isZero_tateCohomology_ind_full C n)
          (Int.negSucc (m + 1 + 1) + ((((m + 1) + 1) + 1 + q : ℕ) : ℤ))
      apply (ModuleCat.mono_iff_injective
        (TateCohomology.δ hSC
          (Int.negSucc (m + 1 + 1) + ((((m + 1) + 1) + 1 + q : ℕ) : ℤ)))).1 inferInstance
      apply (ModuleCat.mono_iff_injective
        (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
          (show (Int.negSucc (m + 1 + 1) + ((((m + 1) + 1) + 1 + q : ℕ) : ℤ)) + 1
              = (Int.negSucc (m + 1 + 1) + 1) + ((((m + 1) + 1) + 1 + q : ℕ) : ℤ) by ring)))).1
        inferInstance
      rw [hd]
      rw [← tateNegClass_negDegSeamPullbackCanon_eq A (m + 1) x hx]
      have hLeq : m + 1 + 1 + 1 + q = m + 1 + 1 + (q + 1) := by omega
      have hy' : inhomogeneousCochains.d B (m + 1 + 1 + (q + 1))
          (fun gg => y (fun i => gg (finCongr hLeq i))) = 0 :=
        inhomogeneousCochains_d_finCongr_recast B hLeq y hy
      rw [tateCup_secondSlot_lenRecast (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (Int.negSucc (m + 1 + 1) + 1) hLeq
            (tateNegClass (shiftDown A) (m + 1)
              (negDegSeamPullbackCanon A (m + 1) x hx)
              (negDegSeamPullbackCanon_isCocycle A (m + 1) x hx))
            y hy (fun gg => y (fun i => gg (finCongr hLeq i))) hy' rfl]
      -- Normalise the shiftDown source degree `Int.negSucc (m+1+1) + 1` to the
      -- definitionally equal `Int.negSucc (m+1)` so `ih` matches syntactically.
      rw [show (tateCup (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
              (Int.negSucc (m + 1 + 1) + 1) ((m + 1 + 1 + (q + 1) : ℕ) : ℤ)).hom
            (tateNegClass (shiftDown A) (m + 1) (negDegSeamPullbackCanon A (m + 1) x hx)
                (negDegSeamPullbackCanon_isCocycle A (m + 1) x hx) ⊗ₜ[k]
              tateCocycleClass B (m + 1 + 1 + (q + 1))
                (fun gg => y (fun i => gg (finCongr hLeq i))) hy')
          = (tateCup (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
              (Int.negSucc (m + 1)) ((m + 1 + 1 + (q + 1) : ℕ) : ℤ)).hom
            (tateNegClass (shiftDown A) (m + 1) (negDegSeamPullbackCanon A (m + 1) x hx)
                (negDegSeamPullbackCanon_isCocycle A (m + 1) x hx) ⊗ₜ[k]
              tateCocycleClass B (m + 1 + 1 + (q + 1))
                (fun gg => y (fun i => gg (finCongr hLeq i))) hy') from rfl]
      rw [ih (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
            (negDegSeamPullbackCanon A (m + 1) x hx)
            (negDegSeamPullbackCanon_isCocycle A (m + 1) x hx)
            (q + 1) (fun gg => y (fun i => gg (finCongr hLeq i))) hy']
      have hcocycle : inhomogeneousCochains.d C q
          (Phi C q (tateNegCupCochain A B C φ (m + 1 + 1 + 1) q
            (x : (Fin (m + 1 + 1 + 1) → G) → A) (Psi B (m + 1 + 1 + 1 + q) y))) = 0 := by
        have hhom := tateNegCupCochain_isCocycle A B C φ (m + 1 + 1) x hx q
          (Psi B (m + 1 + 1 + 1 + q) y) (isHomogeneous_Psi B (m + 1 + 1 + 1 + q) y)
          (homogD_Psi_eq_zero B (m + 1 + 1 + 1 + q) y hy)
        exact d_Phi_eq_zero_of_isCocycle C q hhom
      have hcoc : inhomogeneousCochains.d (shiftDown C) (q + 1)
          (Phi (shiftDown C) (q + 1)
            (tateNegCupCochain (shiftDown A) B (shiftDown C)
              (shiftDownPairingLeft A B C φ) (m + 1 + 1) (q + 1)
              (negDegSeamPullbackCanon A (m + 1) x hx :
                (Fin (m + 1 + 1) → G) → (shiftDownShortComplex A).X₁)
              (Psi B (m + 1 + 1 + (q + 1))
                (fun gg => y (fun i => gg (finCongr hLeq i)))))) = 0 := by
        have hhom := tateNegCupCochain_isCocycle (shiftDown A) B (shiftDown C)
          (shiftDownPairingLeft A B C φ) (m + 1)
          (negDegSeamPullbackCanon A (m + 1) x hx)
          (negDegSeamPullbackCanon_isCocycle A (m + 1) x hx) (q + 1)
          (Psi B (m + 1 + 1 + (q + 1)) (fun gg => y (fun i => gg (finCongr hLeq i))))
          (isHomogeneous_Psi B (m + 1 + 1 + (q + 1)) _)
          (homogD_Psi_eq_zero B (m + 1 + 1 + (q + 1)) _ hy')
        exact d_Phi_eq_zero_of_isCocycle (shiftDown C) (q + 1) hhom
      have hseam := tateNegCupCochain_tateδ_target A B C φ (m + 1) x hx q y hy hcocycle hcoc
      rw [tδeq (q : ℤ) (Int.negSucc (m + 1 + 1) + ((m + 1 + 1 + 1 + q : ℕ) : ℤ))
            (by push_cast [Int.negSucc_eq]; ring), hseam]
      dsimp only
      rw [← ModuleCat.comp_apply, eqToHom_trans]
      simp only [eqToHom_trans, ← ConcreteCategory.comp_apply]

/-- **Explicit Tate cup formula, `p ≤ -2` branch** (blueprint `cup:tate-explicit`).

The `i ≤ -2` analogue of `tateCup_explicit_pNegOne_q_ge_two`. Writing the source
degree as `i = Int.negSucc n = -(n+1)` with `n ≥ 1` (`NeZero n`), so `j = -i = n+1 ≥ 2`,
and letting the second-slot cohomological degree be the inhomogeneous cocycle
tuple length `N = (n+1) + (q+1)` (so `q ≥ 0` and the target degree `i + N = q+1 ≥ 1`
is ordinary): for a pairing `φ : A ⊗ B ⟶ C`, a complete-resolution cochain
`x` (given by its `G`-equivariant value function on the free `ℤ[G]`-basis tuples
`Fin (n+1) → G`) satisfying the genuine complete-resolution cocycle condition
`hx : IsCompleteResolutionCocycle A n x` and hence representing
`x̄ ∈ Ĥⁱ(G, A)` (via `tateNegClass`, blueprint `foundations:tate-def`), and an
inhomogeneous `N`-cocycle `y ∈ Zᴺ(G, B)` representing `ȳ ∈ Ĥᴺ(G, B)` (via
`tateCocycleClass`), the Tate cup `tateCup A B C φ i N` applied to `x̄ ⊗ ȳ` equals
the Tate class in `Ĥ^{q+1}(G, C)` of the explicit inhomogeneous `(q+1)`-cochain
`tateNegCupCochain A B C φ (n+1) q x y`,
```
(x ∪ y)(σ₀,…,σ_q) = Σ_{τ₁,…,τ_j ∈ G} φ.hom (x(τ₁,…,τ_j) ⊗ y(τ_j,…,τ₁,σ₀,…,σ_q)).
```

As in the `p = -1` scaffolds the cocycle-ness of the explicit cochain is *part of
the assertion* (`hcocycle`, discharged in `profinite-cup-1-1-1-1-3`) rather than
an added premise. The degree bridge `((q+1 : ℕ) : ℤ) = Int.negSucc n + ((N : ℕ) : ℤ)`
is absorbed by `eqToHom`.

Proved by induction on `n` through `tateCup_explicit_pNeg_aux`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2)
theorem tateCup_explicit_pNeg (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x)
    (q : ℕ) [NeZero q] (y : (Fin ((n + 1) + q) → G) → B)
    (hy : inhomogeneousCochains.d B ((n + 1) + q) y = 0) :
    (tateCup (k := k) (G := G) A B C φ (Int.negSucc n)
        (((n + 1) + q : ℕ) : ℤ)).hom
        (tateNegClass A n x hx ⊗ₜ[k]
          tateCocycleClass B ((n + 1) + q) y hy) =
      have hhom : CFT.Cup.IsHomogeneous C
            (tateNegCupCochain A B C φ (n + 1) q (x : (Fin (n + 1) → G) → A)
              (CFT.Cup.Psi B ((n + 1) + q) y)) ∧
          CFT.Cup.homogD C q
            (tateNegCupCochain A B C φ (n + 1) q (x : (Fin (n + 1) → G) → A)
              (CFT.Cup.Psi B ((n + 1) + q) y)) = 0 :=
        tateNegCupCochain_isCocycle A B C φ n x hx q (CFT.Cup.Psi B ((n + 1) + q) y)
          (CFT.Cup.isHomogeneous_Psi B ((n + 1) + q) y)
          (CFT.Cup.homogD_Psi_eq_zero B ((n + 1) + q) y hy)
      have hcocycle : inhomogeneousCochains.d C q
          (CFT.Cup.Phi C q
            (tateNegCupCochain A B C φ (n + 1) q (x : (Fin (n + 1) → G) → A)
              (CFT.Cup.Psi B ((n + 1) + q) y))) = 0 := by
        exact d_Phi_eq_zero_of_isCocycle C q hhom
      (eqToHom (congrArg (tateCohomology C)
          (by push_cast [Int.negSucc_eq]; ring :
            ((q : ℕ) : ℤ) = Int.negSucc n + (((n + 1) + q : ℕ) : ℤ)))).hom
        (tateCocycleClass C q
          (CFT.Cup.Phi C q
            (tateNegCupCochain A B C φ (n + 1) q (x : (Fin (n + 1) → G) → A)
              (CFT.Cup.Psi B ((n + 1) + q) y)))
          hcocycle) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact tateCup_explicit_pNeg_aux m A B C φ x hx q y hy


-- Long proof (69 lines), the three questions: (1) necessary? Yes: the `q = 0` source cup in the
-- Yoneda model, with the same three degree-cast helpers as `tateCup_pNeg_source_qgen` (`hbridge`,
-- `hicyc`, `hXcast`). (2) lemma to extract? The cast helpers are shared in spirit with
-- `tateCup_pNeg_source_qgen` but depend on the degree (`0` vs `q`) through their statements; a
-- common version over `d : ℕ` is possible and is listed as follow-up work in the task notes. (3)
-- suboptimal or circular? No.
open CFT.Foundations CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Explicit Tate cup formula, `p ≤ -2` branch, `q = 0` (target Tate degree 0)
boundary** (blueprint `cup:tate-explicit`, Prop. 2.14).  Relocated upstream here
(from `CFT/Cup/TateNegCupClass.lean`) so the base-case helper
`seamDescentSourceCup_explicit` can cite it without an import inversion; its proof
remains deferred to `profinite-cup-1-1-1-1-3-1-3-4-1-2-1`.

The `i + N = 0` boundary of `tateCup_explicit_pNeg`, i.e. the case excluded there
by the `[NeZero q]` hypothesis.  Writing `i = Int.negSucc n = -(n+1)` with `n ≥ 1`
(`NeZero n`, so `j = -i = n+1 ≥ 2`) and taking the second-slot cocycle length
`N = (n+1) + 0 = n+1`, the target degree is `i + N = 0`.  This is the `p ≤ -2`
analogue of the `p = -1`, `q = 1` boundary (`tateCup_explicit_pNegOne_q1`): the
output lands in `Ĥ⁰(G, C)`, so its class is built with the degree-`0`
norm-quotient tying map `CFT.Foundations.tateH0ToTateZero` (i.e. the degree-`0`
Tate class constructor `tateH0Class`) instead of `tateCocycleClass C 0`, which is
unavailable for `q = 0` (`[NeZero q]`).

Everything else matches `tateCup_explicit_pNeg` at `q = 0`: `x` is a
complete-resolution cocycle (`hx`) representing `x̄ ∈ Ĥⁱ(G, A)` via `tateNegClass`,
`y ∈ Zᴺ(G, B)` (`hy`) represents `ȳ ∈ Ĥᴺ(G, B)` via `tateCocycleClass` (here
`N = n+1 ≥ 2`, so `[NeZero N]` holds and this class is well-formed), and the
cocycle-ness of the explicit cochain `tateNegCupCochain … (n+1) 0 x (Psi …)` is
*part of the assertion* (`hcocycle`, from `tateNegCupCochain_isCocycle`, which does
not need `[NeZero q]`).  The degree bridge `((0 : ℕ) : ℤ) = Int.negSucc n + (N : ℤ)`
is absorbed by `eqToHom`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0)
theorem tateCup_explicit_pNeg_q0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A n x)
    (y : (Fin ((n + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((n + 1) + 0) y = 0) :
    (tateCup (k := k) (G := G) A B C φ (Int.negSucc n)
        (((n + 1) + 0 : ℕ) : ℤ)).hom
        (tateNegClass A n x hx ⊗ₜ[k]
          tateCocycleClass B ((n + 1) + 0) y hy) =
      have hhom : CFT.Cup.IsHomogeneous C
            (tateNegCupCochain A B C φ (n + 1) 0 (x : (Fin (n + 1) → G) → A)
              (CFT.Cup.Psi B ((n + 1) + 0) y)) ∧
          CFT.Cup.homogD C 0
            (tateNegCupCochain A B C φ (n + 1) 0 (x : (Fin (n + 1) → G) → A)
              (CFT.Cup.Psi B ((n + 1) + 0) y)) = 0 :=
        tateNegCupCochain_isCocycle A B C φ n x hx 0 (CFT.Cup.Psi B ((n + 1) + 0) y)
          (CFT.Cup.isHomogeneous_Psi B ((n + 1) + 0) y)
          (CFT.Cup.homogD_Psi_eq_zero B ((n + 1) + 0) y hy)
      have hcocycle : inhomogeneousCochains.d C 0
          (CFT.Cup.Phi C 0
            (tateNegCupCochain A B C φ (n + 1) 0 (x : (Fin (n + 1) → G) → A)
              (CFT.Cup.Psi B ((n + 1) + 0) y))) = 0 := by
        exact d_Phi_eq_zero_of_isCocycle C 0 hhom
      (eqToHom (congrArg (tateCohomology C)
          (by push_cast [Int.negSucc_eq]; ring :
            ((0 : ℕ) : ℤ) = Int.negSucc n + (((n + 1) + 0 : ℕ) : ℤ)))).hom
        ((CFT.Foundations.tateH0ToTateZero C).hom
          ((groupCohomology.π C 0).hom
            (groupCohomology.cocyclesMk
              (CFT.Cup.Phi C 0
                (tateNegCupCochain A B C φ (n + 1) 0 (x : (Fin (n + 1) → G) → A)
                  (CFT.Cup.Psi B ((n + 1) + 0) y)))
              hcocycle))) := by
  have hdeg : Int.negSucc n + (((n + 1) + 0 : ℕ) : ℤ) = 0 := by
    push_cast [Int.negSucc_eq]; ring
  have hd0 : ((0 : ℕ) : ℤ) = Int.negSucc n + (((n + 1) + 0 : ℕ) : ℤ) := by
    push_cast [Int.negSucc_eq]; ring
  have hu := tateCohomologyIsoLinearYonedaHomology_hom_tateNegClass A n x hx
  have hv := tateCohomologyIsoLinearYonedaHomology_hom_tateCocycleClassGen B ((n + 1) + 0) y hy
  rw [tateCup_homologyπ_tmul (diagApprox k G) φ (Int.negSucc n) (((n + 1) + 0 : ℕ) : ℤ)
      (tateNegClassHomCochainCycle A n x hx)
      (tateCocycleClassHomCochainCycleGen B ((n + 1) + 0) y hy)
      (tateNegClass A n x hx)
      (tateCocycleClass B ((n + 1) + 0) y hy) hu hv]
  -- degree-transport helpers (subst on fresh degree variables)
  have hbridge : ∀ {d : ℤ} (hd : ((0 : ℕ) : ℤ) = d) (c : (homCochainComplex C).cycles d),
      (tateCohomologyIsoLinearYonedaHomology C d).inv.hom
          (((homCochainComplex C).homologyπ d).hom c)
        = (eqToHom (congrArg (tateCohomology C) hd)).hom
            ((tateCohomologyIsoLinearYonedaHomology C 0).inv.hom
              (((homCochainComplex C).homologyπ 0).hom
                ((eqToHom (congrArg (fun e => (homCochainComplex C).cycles e) hd.symm)).hom
                  c))) := by
    intro d hd c
    subst hd
    simp
  have hicyc : ∀ {d : ℤ} (hd : ((0 : ℕ) : ℤ) = d) (c : (homCochainComplex C).cycles d),
      ((homCochainComplex C).iCycles 0).hom
          ((eqToHom (congrArg (fun e => (homCochainComplex C).cycles e) hd.symm)).hom c)
        = (eqToHom (congrArg (fun e => (homCochainComplex C).X e) hd.symm)).hom
            (((homCochainComplex C).iCycles d).hom c) := by
    intro d hd c
    subst hd
    simp
  have hXcast : ∀ {a b : ℤ} (h : a = b) (u : (homCochainComplex C).X a),
      (eqToHom (congrArg (fun e => (homCochainComplex C).X e) h)).hom u
        = eqToHom (congrArg (fun e => (completeStandardComplex k G).X e) h.symm) ≫ u := by
    intro a b h u; subst h; simp
  set cc : (homCochainComplex C).cycles (Int.negSucc n + (((n + 1) + 0 : ℕ) : ℤ)) :=
    (cyclesCup (diagApprox k G) φ (Int.negSucc n) (((n + 1) + 0 : ℕ) : ℤ)).hom
      (tateNegClassHomCochainCycle A n x hx ⊗ₜ[k]
        tateCocycleClassHomCochainCycleGen B ((n + 1) + 0) y hy) with hcc_def
  set w : (Fin (0 + 1) → G) → C :=
    tateNegCupCochain A B C φ (n + 1) 0 (x : (Fin (n + 1) → G) → A) (Psi B ((n + 1) + 0) y)
    with hw_def
  have hhom := tateNegCupCochain_isCocycle A B C φ n x hx 0 (Psi B ((n + 1) + 0) y)
    (isHomogeneous_Psi B ((n + 1) + 0) y) (homogD_Psi_eq_zero B ((n + 1) + 0) y hy)
  have hcoc : inhomogeneousCochains.d C 0 (Phi C 0 w) = 0 := by
    have h := Phi_homogD C 0 _ hhom.1
    rw [hhom.2, map_zero] at h; exact h.symm
  have h3a : ((homCochainComplex C).iCycles (Int.negSucc n + (((n + 1) + 0 : ℕ) : ℤ))).hom cc
      = eqToHom (congrArg (fun e => (completeStandardComplex k G).X e) hdeg)
          ≫ (Rep.diagonalHomEquiv k G 0 C).symm (Phi C 0 w) :=
    iCycles_cyclesCup_tateNeg_q0 A B C φ n x hx y hy hdeg
  rw [hbridge hd0]
  have hcorr : ((homCochainComplex C).iCycles 0).hom
        ((eqToHom (congrArg (fun e => (homCochainComplex C).cycles e) hd0.symm)).hom cc)
      = (Rep.diagonalHomEquiv k G 0 C).symm (Phi C 0 w) := by
    rw [hicyc hd0 cc, hXcast hd0.symm _, h3a]
    simp
  rw [tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_eq_tateH0ToTateZero C _ w hcoc hcorr]

open CFT.Foundations CategoryTheory.Limits in
/-- **Base-case (`n = 1`, `q = 0`) source Tate cup formula** (child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3-1-1-2-1`).  The `n = 1`
instance of the explicit `p ≤ -2`, `q = 0` boundary source Tate cup formula
`tateCup_explicit_pNeg_q0` (blueprint `cup:tate-explicit`, Prop. 2.14): the source
Tate cup `tateCup A B C φ (-2) 2` on `tateNegClass A 1 x hx ⊗ tateCocycleClass B 2 y hy`
is (up to the degree bridge `((0 : ℕ) : ℤ) = Int.negSucc 1 + ((1+1+0 : ℕ) : ℤ)`)
the degree-`0` Tate class `α = seamDescentH0Class` of `C`.

This is a purely SOURCE-side identity (no `shiftDown` seam, no crux tower); it is
CRUX-FREE.  It duplicates the `n = 1` instance of the downstream
`tateCup_explicit_pNeg_q0` (in `CFT/Cup/TateNegCupClass.lean`, which imports this
file and so cannot be cited here) solely to keep `seamDescentCupClass_eq_deltaC`
crux-free without an import inversion.  Its proof is deferred to the child task,
which may either relocate/generalise `tateCup_explicit_pNeg_q0` upstream or supply
the `n = 1` boundary argument directly. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): source cup = α
theorem seamDescentSourceCup_explicit (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    (tateCup (k := k) (G := G) A B C φ (Int.negSucc 1) (((1 + 1) + 0 : ℕ) : ℤ)).hom
        (tateNegClass A 1 x hx ⊗ₜ[k] tateCocycleClass B ((1 + 1) + 0) y hy)
      = (eqToHom (congrArg (tateCohomology C)
          (show ((0 : ℕ) : ℤ) = Int.negSucc 1 + (((1 + 1) + 0 : ℕ) : ℤ) by
            decide))).hom
          (seamDescentH0Class A B C φ x hx y hy) := by
  -- The `n = 1` instance of the relocated general lemma `tateCup_explicit_pNeg_q0`.
  -- `seamDescentH0Class` unfolds (by `def`) to exactly the general lemma's RHS
  -- inner term at `n = 1`, and the degree bridges agree by proof irrelevance, so
  -- the general statement discharges this one verbatim.
  simpa only [seamDescentH0Class] using
    tateCup_explicit_pNeg_q0 A B C φ 1 x hx y hy

open CFT.Foundations CategoryTheory.Limits in
/-- **`[cup] = δ_C[α]` in `Ĥ¹(shiftDown C)`** (crux child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3-1-1`).  The seam cup-cochain
class is the norm-SES connecting-map image of the common class `α`
(`seamDescentH0Class`).  This is one of the two independent halves of the
δ_C-cancellation: it carries the cup-δ transport content, using that `r`'s
degree-`(-1)` class is a boundary (`tateNegOneCupCochain_tateδ_target`,
`tateδ_shiftDown_tateNegClass_boundary`).  It is NOT `[cup] = [cup - w']` — it
relates `[cup]` to `δ_C` of an independently-defined `α`.

CRUX-FREE ROUTE (child `…-3-1-1-2`, breaking the `crux → [w']=0 → … → crux`
cycle): reproved WITHOUT `seamDescentCupClass_snake` (whose class clause routes
through the corrected `negDegSeamTargetLift0` tower = the crux).  Instead this
composes three crux-free identities: (F1) the source Tate cup formula
`seamDescentSourceCup_explicit` (`SRC = δ-bridge · α`); (F2) the boundary
first-slot `delta_left` transport `tateCup_shiftDown_delta_left_pNeg1_q0`
(via `tateδ_shiftDown_tateNegClass_boundary`), which turns `δ_C(SRC)` into the
shifted `Ĥ¹` cup; and (F3) the shifted `p = -1` explicit cup expansion
`tateCup_shiftDown_tateNegOneClass_q0_explicit` (via
`tateNegOneCupCochain_tateδ_target`), which identifies that shifted cup with
`[cup]`.  `TateCohomology.δ` naturality (`hnat`) slides the degree `eqToHom` past the
connecting map. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): [cup] = δ_C[α]
theorem seamDescentCupClass_eq_deltaC (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    tateCocycleClass (CFT.Foundations.shiftDown C) 1
        (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
          (shiftDownPairingLeft A B C φ) 1
          ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
              (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y)
        (seamDescentCupCochain_isCocycle A B C φ x hx y hy)
      = (TateCohomology.δ (shiftDownShortComplex_shortExact C) 0).hom
          (seamDescentH0Class A B C φ x hx y hy) := by
  classical
  -- CRUX-FREE assembly (see docstring): F1 source cup = α, F2 boundary delta_left
  -- transport, F3 shifted p = -1 explicit cup, glued by `TateCohomology.δ` naturality.
  have hSC := shiftDownShortComplex_shortExact C
  -- Naturality of `TateCohomology.δ` under the degree `eqToHom` (it slides past the source
  -- degree bridge, producing the target degree bridge).
  have hnat : ∀ (p1 p2 : ℤ) (h : p1 = p2) (t : tateCohomology C p1),
      (TateCohomology.δ hSC p2).hom
          ((eqToHom (congrArg (tateCohomology C) h)).hom t)
        = (eqToHom (congrArg (tateCohomology (CFT.Foundations.shiftDown C))
            (by rw [h] : p1 + 1 = p2 + 1))).hom
            ((TateCohomology.δ hSC p1).hom t) := by
    intro p1 p2 h t; subst h; simp only [eqToHom_refl, ModuleCat.id_apply]
  have hF1 := seamDescentSourceCup_explicit A B C φ x hx y hy
  have hF2 := tateCup_shiftDown_delta_left_pNeg1_q0 A B C φ x hx y hy
  have hF3 := tateCup_shiftDown_tateNegOneClass_q0_explicit A B C φ x hx y hy
  -- Rewrite `SRC = δ-bridge · α` inside the transport, slide `TateCohomology.δ` past the
  -- bridge, and land on `[cup]` via the shifted explicit cup.
  rw [hF1] at hF2
  rw [hnat ((0 : ℕ) : ℤ) (Int.negSucc 1 + ((1 + 1 + 0 : ℕ) : ℤ))
    (by push_cast [Int.negSucc_eq])] at hF2
  exact (hF2.trans hF3).symm

-- Long proof (53 lines), the three questions: (1) necessary? Yes: `cup - w'` descends from the lift
-- (`hxB`), and `tateδ_tateH0Class` identifies its class with `δ_C[α]`. (2) lemma to extract? No:
-- one application of the snake lemma for `Ĥ⁰`. (3) suboptimal or circular? No.
open CFT.Foundations CategoryTheory.Limits in
/-- **`[cup - w'] = δ_C[α]` in `Ĥ¹(shiftDown C)`** (crux child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3-1-2`).  The seam
difference-cochain class is the norm-SES connecting-map image of the SAME common
class `α` (`seamDescentH0Class`).  This is the other independent half of the
δ_C-cancellation: `d' = cup - w'` descends the coboundary
`∂(negDegSeamNaiveTargetLift0)` whose `normHom C ·` value is exactly `q0`
(`normHom_negDegSeamNaiveTargetLift0`), so its class is the snake-lemma image of
`α`.  It is NOT `[cup] = [cup - w']` — it relates `[cup - w']` to `δ_C[α]`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): [cup - w'] =
-- δ_C[α]
theorem seamDescentDiffClass_eq_deltaC (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y g)
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j))) :
    tateCocycleClass (CFT.Foundations.shiftDown C) 1
          (fun g =>
            tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) 1
              ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y g
            - w' g)
          (seamDescentDiffCochain_isCocycle A B C φ x hx y hy w' hw')
      = (TateCohomology.δ (shiftDownShortComplex_shortExact C) 0).hom
          (seamDescentH0Class A B C φ x hx y hy) := by
  -- The Tate connecting map `δ_C = TateCohomology.δ (shiftDownShortComplex_shortExact C) 0` at the
  -- degree-`0` seam has the snake-lemma cochain description `tateδ_tateH0Class`:
  -- with the `0`-cocycle `y' = q0 = Phi C 0 (tateNegCupCochain …)`, a lift `u = naiveLift`
  -- of `q0` along `g = normHom C` (`normHom_negDegSeamNaiveTargetLift0`), and a snake
  -- descent `xB` with `(kernel.ι (normHom C)) ∘ xB = ∂u`, one has `δ_C[α] = [xB]`.
  -- The seam difference cochain `d' = cup - w'` IS such a snake descent: `hw'` gives
  -- `ι(cup g − w' g) = ∂(naiveLift) g`, so `[cup - w'] = δ_C[α]`.
  have hS := shiftDownShortComplex_shortExact C
  -- Snake-descent identity `(kernel.ι (normHom C)) ∘ (cup − w') = ∂(naiveLift)` (stated in
  -- `kernel.ι`/`ind C` form, definitionally `(shiftDownShortComplex C).f`/`.X₂`).
  have hxB : (kernel.ι (normHom C)).hom
        ∘ (fun g =>
            tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) 1
              ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y g
            - w' g)
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
          (negDegSeamNaiveTargetLift0 A B C φ x hx y hy) := by
    funext g
    change (kernel.ι (normHom C)).hom
          (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) 1
            ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
                (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y g - w' g)
        = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
            (negDegSeamNaiveTargetLift0 A B C φ x hx y hy) g
    have hms : (kernel.ι (normHom C)).hom
          (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
            (shiftDownPairingLeft A B C φ) 1
            ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
                (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y g - w' g)
        = (kernel.ι (normHom C)).hom
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) 1
              ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y g)
          - (kernel.ι (normHom C)).hom (w' g) := map_sub _ _ _
    rw [hms, congrFun hw' g, sub_sub_cancel]
    -- residual `Fin (0 + 1)` reindexing `(fun j => g (Fin.natAdd 0 j)) = g`, as in
    -- the `hreidx` step of `seamDescentCocycle_isCocycle`.
    congr 1
  -- Snake-lemma cochain formula for `TateCohomology.δ 0` on the norm-quotient class of `q0`.
  refine (tateδ_tateH0Class hS
    (CFT.Cup.Phi C 0
      (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
        (CFT.Cup.Psi B ((1 + 1) + 0) y)))
    (seamDescentH0Cochain_isCocycle A B C φ x hx y hy)
    (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
    (normHom_negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
    _
    hxB
    (seamDescentDiffCochain_isCocycle A B C φ x hx y hy w' hw')).symm

open CFT.Foundations CategoryTheory.Limits in
/-- **`[cup] = [cup - w']` in `Ĥ¹(shiftDown C)`** (crux child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3-1`).  This is the
δ_C-cancellation heart of `seamDescentCocycle_tateClass_zero`: writing `w' = cup - d'`
with `d' = cup - w'` (both `shiftDown C` 1-cocycles), the vanishing `[w'] = 0`
reduces by cochain-class additivity (`tateCocycleClass_sub`) to `[cup] = [d']`.  Per
the recorded route (task notes B/C), both `[cup]` and `[d']` are the image under the
norm-SES connecting map `δ_C : Ĥ⁰(C) → Ĥ¹(shiftDown C)` of the SAME `Ĥ⁰(C)` class
`α = [normHom C · negDegSeamNaiveTargetLift0]`: `[cup] = δ_C[α]` via cup-δ transport
using that `r`'s deg-(-1) class is a boundary (`tateNegOneCupCochain_tateδ_target`,
`tateδ_shiftDown_tateNegClass_boundary`), and `[d'] = δ_C[α]` because `d'` descends
the coboundary `∂(negDegSeamNaiveTargetLift0)` whose norm value is `α`; hence they
cancel.  (Not routed through `[q]=0` — that would be circular with the parent crux.) -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): [cup] = [cup -
-- w'] via δ_C-cancellation
theorem seamDescentCupClass_eq_seamDiffClass (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y g)
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j))) :
    tateCocycleClass (CFT.Foundations.shiftDown C) 1
        (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
          (shiftDownPairingLeft A B C φ) 1
          ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
              (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y)
        (seamDescentCupCochain_isCocycle A B C φ x hx y hy)
      = tateCocycleClass (CFT.Foundations.shiftDown C) 1
          (fun g =>
            tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) 1
              ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y g
            - w' g)
          (seamDescentDiffCochain_isCocycle A B C φ x hx y hy w' hw') :=
  -- Machine-checked closing glue: both classes are `δ_C[α]` for the SAME independently
  -- defined `α = seamDescentH0Class`, so `[cup] = δ_C[α] = [cup - w']`.  The two
  -- `δ_C`-image identities are the genuinely independent halves (children `…-3-1-1`,
  -- `…-3-1-2`); neither is this equality in disguise.
  (seamDescentCupClass_eq_deltaC A B C φ x hx y hy).trans
    (seamDescentDiffClass_eq_deltaC A B C φ x hx y hy w' hw').symm

open CFT.Foundations CategoryTheory.Limits in
/-- **Degree-1 Tate class of the base-case seam descent cocycle `w'` vanishes**
(crux child `profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3`).

The class `[w'] = 0` in `Ĥ¹(shiftDown C) = tateCohomology (shiftDown C) 1`, where
`w'` is the seam descent cochain of `hw'` (a 1-cocycle by
`seamDescentCocycle_isCocycle`).  This is driven by the base
`r = negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx (fun _ => 1)`
having zero norm class (`negDegSeamPullback_zero_mem_kerN`): its degree-`(-1)`
Tate class is the image of `x`'s degree-`(-2)` class under the connecting map
(`tateδ_tateNegClass_boundary`), and this vanishing is traced through the seam
cup-cochain identity `hw'` — the `∂(negDegSeamNaiveTargetLift0 …)` term is an
`ind C`-coboundary and the `tateNegOneCupCochain … r y` term is cohomologous to a
cup product of `r`'s vanishing class.  Consumed by the Tate-H⁰ crux
`exists_normImage_eq_negDegSeamTargetLift0`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): [w'] = 0 in
-- Ĥ¹(shiftDown C)
theorem seamDescentCocycle_tateClass_zero (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y g)
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j))) :
    tateCocycleClass (CFT.Foundations.shiftDown C) 1 w'
        (seamDescentCocycle_isCocycle A B C φ x hx y hy w' hw') = 0 :=
  -- `[w'] = [cup] - [cup - w'] = 0`: the two cup/difference cocycle classes coincide by
  -- the δ_C-cancellation crux `seamDescentCupClass_eq_seamDiffClass`; the additivity
  -- glue is `tateCocycleClass_eq_zero_of_diff`.
  tateCocycleClass_eq_zero_of_diff (CFT.Foundations.shiftDown C) 1
    (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
      (shiftDownPairingLeft A B C φ) 1
      ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
          (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y)
    w'
    (seamDescentCupCochain_isCocycle A B C φ x hx y hy)
    (seamDescentCocycle_isCocycle A B C φ x hx y hy w' hw')
    (seamDescentDiffCochain_isCocycle A B C φ x hx y hy w' hw')
    (seamDescentCupClass_eq_seamDiffClass A B C φ x hx y hy w' hw')

/-! ### `(-2,1)`/index-0 seam vanishing (child `cup-13-5-2-3-2-2-3-1-2-1-1-1-3-1-2`)

The index-`0` analogue of the base seam-vanishing fact
`seamDescentCocycle_tateClass_zero` above.  The `(-2,1)` frame runs at TARGET
INDEX `m = 0`, where the seam cup term `tateNegOneCupCochain … 0 r y (fun _ => 1)`
is a CONSTANT `shiftDown C` element `K` (the `Fin 0 → G` domain collapses).

HISTORICAL NOTE (refutation).  An earlier scaffold tried to run the base tower
verbatim by claiming the constant cup `1`-cochain `fun g => K` is an inhomogeneous
`1`-cocycle iff `K` is `G`-invariant.  That is FALSE: for a constant `1`-cochain
`inhomogeneousCochains.d M 1 (fun _ => K) g = M.ρ (g 0) K`, so it is a `1`-cocycle
iff `K = 0`, not iff `K` is invariant (invariance is the degree-`0` story).  The
whole standalone constant-cup cocycle tower was therefore removed
(`cup-13-5-2-3-2-2-3-1-2-1-1-1-3-1-2-3`).  The CORRECT, frame-independent route is
below: the seam `1`-cocycle-ness comes from `seamPrim_mem_cocycles₁` (a coboundary
of the primitive `P` is a cocycle), and the class vanishing `[w'] = 0` is packaged
directly in the P-threaded `H1π` form consumed by
`exists_normImage_of_shiftDown_seamClass_zero`. -/

open CFT.Foundations CategoryTheory.Limits in
/-- **Reverse `Ĥ⁰` norm-image lemma.**  Degree-`0` companion of
`exists_normImage_of_shiftDown_seamClass_zero`'s step 3, run in reverse: if an
invariant representative `b ∈ Cᴳ` lies in the norm subgroup `N·C = im (N_G)`
(`∃ c, ∑_σ ρ(σ) c = b`), then its Tate-`H⁰` class `tateH0Class C b` vanishes.

Proof: package `c`'s coinvariant class through `groupHomology.H0Iso` to a
`groupHomology.H0 C` element `w` with `(H0Iso C).inv b = (tateH0Norm C) w`
(mirroring the `h7`/`hval` computation of
`exists_normImage_of_shiftDown_seamClass_zero` reversed), then
`tateH0Class_eq_of_coboundary C b 0 w` gives `tateH0Class C b = tateH0Class C 0 = 0`. -/
-- blueprint.tex cup:tate-explicit (p = 0 branch) / foundations:tate-def (Def. 1.11): N·C ⇒ [b]=0 in
-- Ĥ⁰
theorem tateH0Class_eq_zero_of_normImage (C : Rep k G) (b : C.ρ.invariants)
    (h : ∃ c : C, ∑ σ : G, C.ρ σ c = (b : C)) :
    tateH0Class C b = 0 := by
  obtain ⟨c, hc⟩ := h
  -- underlying-vector value of the concrete norm on `[c] ∈ C_G`
  have hval : ((normCoinvariantsToInvariants C).hom
        (Representation.Coinvariants.mk C.ρ c) : C) = ∑ σ : G, C.ρ σ c := by
    have hcomp : ModuleCat.ofHom (Representation.Coinvariants.mk C.ρ) ≫
          normCoinvariantsToInvariants C ≫ ModuleCat.ofHom C.ρ.invariants.subtype
        = ModuleCat.ofHom (Representation.norm C.ρ) := by
      ext y; rfl
    have key := congrArg (fun m => (ModuleCat.Hom.hom m) c) hcomp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at key
    rw [show ((normCoinvariantsToInvariants C).hom
          (Representation.Coinvariants.mk C.ρ c) : C)
          = Representation.norm C.ρ c from key, Representation.norm,
      LinearMap.coe_sum, Finset.sum_apply]
  have hb : (normCoinvariantsToInvariants C).hom (Representation.Coinvariants.mk C.ρ c)
      = b := by
    apply Subtype.ext; rw [hval, hc]
  -- the norm witness at the level of `groupHomology.H0`
  set w : groupHomology.H0 C :=
    (groupHomology.H0Iso C).inv.hom (Representation.Coinvariants.mk C.ρ c) with hw_def
  have hw : (groupCohomology.H0Iso C).inv.hom (b - 0) = (tateH0Norm C).hom w := by
    rw [sub_zero]
    have htate : (tateH0Norm C).hom w
        = (groupCohomology.H0Iso C).inv.hom
            ((normCoinvariantsToInvariants C).hom
              ((groupHomology.H0Iso C).hom.hom w)) := by
      simp only [tateH0Norm, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [htate, hw_def, ModuleCat.hom_inv_apply, hb]
  rw [tateH0Class_eq_of_coboundary C b 0 w hw, tateH0Class, map_zero, map_zero]

-- Long proof (48 lines), the three questions: (1) necessary? Yes: a vanishing `Ĥ⁰` class lies in
-- the image of the norm map (cokernel exactness, `H0Iso`, `normCoinvariantsToInvariants`,
-- coinvariant surjectivity). (2) lemma to extract? Each step is a Mathlib/Foundations lemma; it
-- shares its middle with `exists_normImage_of_shiftDown_seamClass_zero`, which reaches the same
-- cokernel element from a different class. (3) suboptimal or circular? No.
open CFT.Foundations CategoryTheory.Limits in
/-- **Reverse `Ĥ⁰` norm-image lemma (piece (b) of `cup-…-4-1`).**  The genuine
converse of `tateH0Class_eq_zero_of_normImage`: if an invariant representative
`b ∈ Cᴳ` has vanishing Tate-`Ĥ⁰` class (`tateH0Class C b = 0`), then it lies in the
norm subgroup `N·C = im (N_G)`, i.e. there is `c : C` with `∑_σ ρ(σ) c = b`.

Proof: this is exactly `step 3` (3a–3c) of the frame-independent seam core
`exists_normImage_of_shiftDown_seamClass_zero`, run against an arbitrary invariant
representative `b` rather than `q̄ = normHom C (P •)`.  Rewrite `[b] = 0` through the
norm-quotient packaging (`tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv`,
reversed) and cancel the mono iso to get `cokernel.π (tateH0Norm C) ((H0Iso C).inv b)
= 0`; exactness of the cokernel short complex
(`ShortComplex.exact_cokernel` / `moduleCat_exact_iff_range_eq_ker`) puts
`(H0Iso C).inv b` in the range of `tateH0Norm C`; transporting back through the
`H0Iso`/`normCoinvariantsToInvariants` bookkeeping and a coinvariant representative
(`Coinvariants.mk_surjective`) produces `c` with `∑_σ ρ(σ) c = b`.  Reusable: any
invariant with vanishing `Ĥ⁰` class is a norm image. -/
-- blueprint.tex cup:tate-explicit (p = 0 branch) / foundations:tate-def (Def. 1.11): [b]=0 in Ĥ⁰ ⇒
-- b ∈ N·C
theorem exists_normImage_of_tateH0Class_eq_zero (C : Rep k G) (b : C.ρ.invariants)
    (h : tateH0Class C b = 0) :
    ∃ c : C, ∑ σ : G, C.ρ σ c = (b : C) := by
  classical
  -- Step 3a: unfold `[b] = 0` to the cokernel-projection form and cancel the mono iso.
  have hcoker : (cokernel.π (tateH0Norm C)).hom
        ((groupCohomology.H0Iso C).inv.hom b) = 0 := by
    have hz : (tateCohomologyIsoNormQuotient C).inv.hom
          ((cokernel.π (tateH0Norm C)).hom
            ((groupCohomology.H0Iso C).inv.hom b)) = 0 := by
      rw [tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv C b]; exact h
    exact ((ModuleCat.mono_iff_injective (tateCohomologyIsoNormQuotient C).inv).1 inferInstance)
      (hz.trans (map_zero _).symm)
  -- Step 3b: `(H0Iso C).inv b` lies in the range of the norm map `tateH0Norm C`.
  have hex := ShortComplex.exact_cokernel (tateH0Norm C)
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  have hmem : (groupCohomology.H0Iso C).inv.hom b ∈
      LinearMap.range (tateH0Norm C).hom := by
    rw [hex]; exact LinearMap.mem_ker.2 hcoker
  obtain ⟨hh, hhh⟩ := hmem
  -- Step 3c: transport back through `H0Iso`/`normCoinvariantsToInvariants`.
  have h7 : (normCoinvariantsToInvariants C).hom ((groupHomology.H0Iso C).hom.hom hh)
      = b := by
    have htate : (tateH0Norm C).hom hh
        = (groupCohomology.H0Iso C).inv.hom
            ((normCoinvariantsToInvariants C).hom
              ((groupHomology.H0Iso C).hom.hom hh)) := by
      simp only [tateH0Norm, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [htate] at hhh
    exact ((ModuleCat.mono_iff_injective (groupCohomology.H0Iso C).inv).1 inferInstance) hhh
  obtain ⟨c, hc⟩ := Representation.Coinvariants.mk_surjective C.ρ
    ((groupHomology.H0Iso C).hom.hom hh)
  refine ⟨c, ?_⟩
  -- Underlying-vector value of the concrete norm on the coinvariant class of `c`.
  have hval : ((normCoinvariantsToInvariants C).hom
        (Representation.Coinvariants.mk C.ρ c) : C) = ∑ σ : G, C.ρ σ c := by
    have hcomp : ModuleCat.ofHom (Representation.Coinvariants.mk C.ρ) ≫
          normCoinvariantsToInvariants C ≫ ModuleCat.ofHom C.ρ.invariants.subtype
        = ModuleCat.ofHom (Representation.norm C.ρ) := by
      ext y; rfl
    have key := congrArg (fun m => (ModuleCat.Hom.hom m) c) hcomp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at key
    rw [show ((normCoinvariantsToInvariants C).hom
          (Representation.Coinvariants.mk C.ρ c) : C)
          = Representation.norm C.ρ c from key, Representation.norm,
      LinearMap.coe_sum, Finset.sum_apply]
  have step : (normCoinvariantsToInvariants C).hom (Representation.Coinvariants.mk C.ρ c)
      = b := by rw [hc]; exact h7
  have hcoe := congrArg (fun z : C.ρ.invariants => (z : C)) step
  rw [hval] at hcoe
  exact hcoe

/-- **The `(-2,1)` target-seam difference `a - b` is a genuine norm of `shiftDown C`**
(`cup-13-5-2-3-2-2-3-1-2-1-1`).

From the snake-free class identity `[a] = [b]` (`negSeamTarget_tateH0Class_eq`)
we get `[a - b] = 0` in `Ĥ⁰(shiftDown C)`, whence (via
`exists_normImage_of_tateH0Class_eq_zero`, the reversible norm-image ⇔ vanishing
bridge for `Ĥ⁰`) `a - b` is `(shiftDown C).ρ.norm w` for some `w ∈ shiftDown C`.
This is the genuine content that the augmentation crux
`exists_negSeamSection_cancellation_m0_augmentation_preimage` transports into
`ind C`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1)
theorem exists_negSeamTarget_shiftDown_norm (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    ∃ w : CFT.Foundations.shiftDown C,
      (CFT.Foundations.shiftDown C).ρ.norm w =
        ((⟨CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
              ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
                LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩,
            negSeamPullback_tateNegTwoQ1CupElement_mem_invariants A B C φ x hx y hy⟩
            - ⟨tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx :
                    (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1),
              tateNegOneCupCochain_negDegSeamPullback_mem_invariants A B C φ x hx y hy⟩ :
          (CFT.Foundations.shiftDown C).ρ.invariants) : CFT.Foundations.shiftDown C) := by
  classical
  have hzero :
      tateH0Class (CFT.Foundations.shiftDown C)
          (⟨CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
              ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
                LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩,
            negSeamPullback_tateNegTwoQ1CupElement_mem_invariants A B C φ x hx y hy⟩
            - ⟨tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx :
                    (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1),
              tateNegOneCupCochain_negDegSeamPullback_mem_invariants A B C φ x hx y hy⟩) = 0 := by
    have hcls := negSeamTarget_tateH0Class_eq A B C φ x hx y hy
    simp only [tateH0Class, map_sub] at hcls ⊢
    rw [hcls, sub_self]
  obtain ⟨w, hw⟩ :=
    exists_normImage_of_tateH0Class_eq_zero (CFT.Foundations.shiftDown C) _ hzero
  refine ⟨w, ?_⟩
  rw [show (CFT.Foundations.shiftDown C).ρ.norm w
        = ∑ σ : G, (CFT.Foundations.shiftDown C).ρ σ w from by
      simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply], hw]

/-- **Explicit augmentation-vanishing norm preimage of the `(-2,1)` target-seam
difference (`cup-13-5-2-3-2-2-3-1-2-1-1`).**

The genuine structural core isolated by the reduction of
`negSeamSection_cancellation_m0_augmentation` below: there exists a *specific*
induced-module `0`-cochain `c₀ : G → C.V` whose induced-module norm equals the
target-seam difference `a - b` (the two seam pullbacks pushed through the mono
`kernel.ι (normHom C)`) **and** whose `normHom C`-image `∑_σ c₀ σ` lies in the
augmentation submodule `I_G·C` (coinvariants class `0`).

Unlike the opaque `Classical`-chosen preimage `c` of
`kernelι_negSeamPullback_sub_tateNegOneCupCochain_eq_norm`, this preimage is
constructed from the cocycle data `x` (`hx`) and the `1`-cocycle `y` (`hy`) — the
`n = 1` analogue of the landed base-case Ĥ⁰-vanishing construction
(`normHom_negDegSeamTargetLift0_descentObstruction` +
`exists_negDegSeamTargetLift0_shiftDownPrimitive`, at the target-seam frame).  Its
augmentation vanishing is manifest by construction, whereas for a generic
norm-preimage it is genuinely false (`Ĥ⁻¹(C) ≠ 0`; documented counterexample
`C = k` trivial, `char k ∣ |G|`).  The reduction below upgrades this to the given
opaque `c` via `Ĥ⁻¹(Ind_G C) = 0` (independence of the coinvariants value on the
choice of norm-preimage). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1); thm:finrec-explicit
theorem exists_negSeamSection_cancellation_m0_augmentation_preimage
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    ∃ c₀ : G → C.V,
      (ind C).ρ.norm c₀ =
          (kernel.ι (normHom C)).hom
              (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
                  ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
                    LinearMap.mem_ker.2
                      (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩)
            - (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                    (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                    ((CFT.Foundations.negDegSeamPullback
                        (shiftDownShortComplex_shortExact A) 0 x hx :
                        (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y
                    (fun _ => 1))
        ∧ Representation.Coinvariants.mk C.ρ ((normHom C).hom c₀) = 0 := by
  classical
  -- Uniformly-typed abbreviations for the two `(-2,1)` seam representatives
  -- (both in `kernel (normHom C) = shiftDown C`), exactly as in the neighbouring
  -- `negSeamSection_cancellation_m0_kerN`; the heavy `Ĥ⁰` work is already done in
  -- `exists_negSeamTarget_shiftDown_norm`, so these `set`s are cheap here.
  set aElt : (kernel (normHom C) : Rep k G) :=
      CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
        ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
          LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩
    with haElt
  set bElt : (kernel (normHom C) : Rep k G) :=
      tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
        (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
        ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
          (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1)
    with hbElt
  -- The genuine norm witness `w ∈ shiftDown C` with `norm w = a - b`, produced
  -- (snake-free) by `exists_negSeamTarget_shiftDown_norm`.
  obtain ⟨w, hw⟩ := exists_negSeamTarget_shiftDown_norm A B C φ x hx y hy
  have hnorm : (CFT.Foundations.shiftDown C).ρ.norm w = aElt - bElt := by
    rw [hw]; rfl
  -- Package the witness in `ind C` through the equivariant inclusion.
  refine ⟨(kernel.ι (normHom C)).hom w, ?_, ?_⟩
  · -- Norm equation, by naturality of the norm along `kernel.ι (normHom C)`
    -- and distributing `kernel.ι` over the seam difference (`map_sub`), mirroring
    -- `negSeamSection_cancellation_m0_kerN`.
    have hnc := ConcreteCategory.congr_hom (Rep.norm_comm (kernel.ι (normHom C))) w
    simp only [CategoryTheory.comp_apply, Rep.norm_apply] at hnc
    have hnormW0 : (ind C).ρ.norm ((kernel.ι (normHom C)).hom w)
        = (kernel.ι (normHom C)).hom (aElt - bElt) := by
      rw [hnc, ← hnorm]; rfl
    rw [hnormW0, map_sub]
  · -- Augmentation vanishing, since `normHom C ∘ kernel.ι (normHom C) = 0`.
    have hz : (normHom C).hom ((kernel.ι (normHom C)).hom w) = 0 := by
      have hcomp : (normHom C).hom ((kernel.ι (normHom C)).hom w)
          = (kernel.ι (normHom C) ≫ normHom C).hom w := rfl
      rw [hcomp, kernel.condition]; rfl
    rw [hz, map_zero]

/-- **The honest augmentation-vanishing content of the `(-2,1)` target seam
(`cup-13-5-2-3-2-2-3-1-2-1`).**

This is the *sole* genuine mathematical obligation isolated by the reduction of
`negSeamSection_cancellation_m0_kerN` (below): given ANY induced-module cochain
`c : G → C` whose norm `(ind C).ρ.norm c` equals `kernel.ι (normHom C) (a - b)`
(the `(-2,1)` target-seam difference of the two seam pullbacks `a`, `b`), the
value `normHom C c = ∑_σ c σ ∈ C` lies in the augmentation submodule `I_G·C`,
i.e. its class in the coinvariants `C_G` vanishes.

This is exactly the well-definedness content of the target-seam `TateCohomology.δ` (blueprint
`cup:tate-explicit`, Prop. 2.14, `p = -2`): it is genuinely *false* for a generic
invariant of `shiftDown C` (the documented counterexample `C = k` trivial,
`char k ∣ |G|` has `Ĥ⁰(shiftDown C) ≅ Ĥ⁻¹(C) ≠ 0`), and holds here only because
`a - b` arises from the complete-resolution cocycle `x` (`hx`) and the `1`-cocycle
`y` (`hy`).  By Tate-acyclicity of `ind C` (`Ĥ⁻¹(ind C) = 0`, so
`ker (ind C).ρ.norm = I_G·(ind C)`), any two such `c` differ by an element of
`ker (ind C).ρ.norm` whose `normHom C`-image lands in `I_G·C` (`normHom C` is
equivariant), so the coinvariants class of `∑_σ c σ` is independent of the chosen
`c` — hence this is a well-posed statement about the target-seam class itself.

Once established, the diagram-chase
`CFT.Foundations.negSeam_pullback_diff_mem_norm_range` (the `δ₃`
well-definedness chase of `thm:finrec-explicit`) upgrades
`(kernel.ι (normHom C)) (a - b) = (ind C).ρ.norm c` together with this
augmentation vanishing into a genuine norm of `shiftDown C`, discharging the
target-seam crux with a witness in `ker (normHom C)`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1); thm:finrec-explicit
-- (δ₃ well-definedness)
theorem negSeamSection_cancellation_m0_augmentation (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0)
    (c : G → C.V)
    (hc : (kernel.ι (normHom C)).hom
            (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
                ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
                  LinearMap.mem_ker.2
                    (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩)
          - (kernel.ι (normHom C)).hom
              (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y
                  (fun _ => 1))
          = (ind C).ρ.norm c) :
    Representation.Coinvariants.mk C.ρ ((normHom C).hom c) = 0 := by
  classical
  -- Structural core (`cup-13-5-2-3-2-2-3-1-2-1-1`): a specific norm-preimage `c₀`
  -- of the target-seam difference whose `normHom C`-image is an augmentation.
  obtain ⟨c₀, hc₀norm, hc₀aug⟩ :=
    exists_negSeamSection_cancellation_m0_augmentation_preimage A B C φ x hx y hy
  -- `c` and `c₀` are two induced-module norm-preimages of the SAME target-seam
  -- difference; by `Ĥ⁻¹(Ind_G C) = 0` they share a coinvariants class.
  have hmk : Representation.Coinvariants.mk (ind C).ρ c
      = Representation.Coinvariants.mk (ind C).ρ c₀ :=
    mk_ind_eq_of_norm_eq C c c₀ (hc.symm.trans hc₀norm.symm)
  -- Push through the equivariant `normHom C` and use the augmentation vanishing of `c₀`.
  rw [mk_normHom_map C c, hmk, ← mk_normHom_map C c₀]
  exact hc₀aug

-- Long proof (50 lines), the three questions: (1) necessary? Yes: the difference of the two kernel
-- elements is a norm `N c` with `c` in the kernel of the coinvariant map (`hg`, `hf`), which yields
-- the witness. (2) lemma to extract? It shares `hg`/`hf` with
-- `negSeam_tateH0Class_coboundary_witness`; both are short computations on their own `aElt`/`bElt`.
-- (3) suboptimal or circular? No.
/-- **HONEST target-seam (`m = 0`) section-cancellation identity: the witness `w0`
lies in `ker (normHom C)` (`cup-13-5-2-3-2-2-3-1-2`).**

The strengthening of `negSeamSection_cancellation_m0` that the ind-acyclicity
shortcut bypassed.  That lemma produced *some* `w0` (a `Pi.single`, generically
**not** in `ker (normHom C)`) with the `τ`-summed `φ`-contraction of the seam
differential `negDegSeamDiff` equal to `norm L - norm w0`.  Here we assert the
same cancellation with a witness `w0` that additionally satisfies
`∑_σ w0 σ = 0`, i.e. `normHom C w0 = 0` — the genuine section-cancellation content
(`w0 ∈ shiftDown C`) needed so that `a - b` is a norm of `shiftDown C` rather than
merely of `ind C`.

This is the honest core: the `Pi.single`-based witness is insufficient because a
`G`-invariant of `shiftDown C` whose `kernel.ι`-image is a norm of `ind C` need
**not** be a norm of `shiftDown C` (concrete counterexample: `C = k` trivial,
`char k ∣ |G|`, where `Ĥ⁰(shiftDown C) ≅ Ĥ⁻¹(C) ≠ 0`).  Producing `w0 ∈ ker` is
exactly the section elimination that the `negSeamSection`-carrying double sum
inside `negDegSeamDiff` must undergo; it is the `m = 0` target-seam
specialization of the general descent core `negDegSeamDescent_combinatorial`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1);
-- foundations:ind-acyclic (Prop. 1.10)
theorem negSeamSection_cancellation_m0_kerN (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    ∃ w0 : G → C.V, (normHom C).hom w0 = 0 ∧
      ∀ τ' : G,
        (∑ τ : G, C.ρ τ
            (φ.hom ((CFT.Foundations.negDegSeamDiff
                (shiftDownShortComplex_shortExact A) 0 x (fun _ => 1)) (τ⁻¹ * τ')
              ⊗ₜ[k] y (fun _ => τ⁻¹))))
          = (∑ σ : G, C.ρ σ
              (CFT.Foundations.negSeamLift (shiftDownShortComplex_shortExact C)
                (((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y))
                (σ⁻¹ * τ')))
            - ∑ σ : G, C.ρ σ (w0 (σ⁻¹ * τ')) := by
  classical
  -- Abbreviations for the two seam pullbacks `a`, `b`, both in `kernel (normHom C)`
  -- (the literal domain of the mono `kernel.ι (normHom C)`).
  set aElt : (kernel (normHom C) : Rep k G) :=
      CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
      ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
        LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩
    with haElt
  set bElt : (kernel (normHom C) : Rep k G) :=
      tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
      (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
      ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
        (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1)
    with hbElt
  -- Step 1 (landed): `kernel.ι a - kernel.ι b` is the norm of some `c ∈ ind C`.
  obtain ⟨c, hc⟩ :=
    kernelι_negSeamPullback_sub_tateNegOneCupCochain_eq_norm A B C φ x hx y hy
  -- Step 2 (honest core, `cup-13-5-2-3-2-2-3-1-2-1`): `∑_σ c σ` is an augmentation.
  have hg : Representation.Coinvariants.mk C.ρ ((normHom C).hom c) = 0 :=
    negSeamSection_cancellation_m0_augmentation A B C φ x hx y hy c hc
  have hf : (kernel.ι (normHom C)).hom (aElt - bElt) = (ind C).ρ.norm c := by
    rw [map_sub]; exact hc
  -- Step 3 (diagram chase): `a - b` is a genuine norm of `shiftDown C`.
  obtain ⟨w, hw⟩ :=
    CFT.Foundations.negSeam_pullback_diff_mem_norm_range
      (shiftDownShortComplex_shortExact C) hf hg
  -- The witness `w0 = kernel.ι w` lies in `ker (normHom C)` and has the right norm.
  refine ⟨(kernel.ι (normHom C)).hom w, ?_, ?_⟩
  · -- `normHom C (kernel.ι w) = 0` (`kernel.condition`).
    have hcomp : (normHom C).hom ((kernel.ι (normHom C)).hom w)
        = (kernel.ι (normHom C) ≫ normHom C).hom w := rfl
    rw [hcomp, kernel.condition]; rfl
  · intro τ'
    -- `norm (kernel.ι w) = kernel.ι (norm w) = kernel.ι (a - b)` (norm naturality).
    have hnc := ConcreteCategory.congr_hom (Rep.norm_comm (kernel.ι (normHom C))) w
    simp only [CategoryTheory.comp_apply, Rep.norm_apply] at hnc
    have hnormW0 : (ind C).ρ.norm ((kernel.ι (normHom C)).hom w)
        = (kernel.ι (normHom C)).hom (aElt - bElt) := by
      rw [hnc, ← hw]; rfl
    -- Landed pointwise form of `kernel.ι a - kernel.ι b`.
    have happly :=
      kernelι_negSeamPullback_sub_tateNegOneCupCochain_apply A B C φ x hx y hy τ'
    -- Pointwise norm value of the witness, distributed over the difference.
    have hval : (ind C).ρ.norm ((kernel.ι (normHom C)).hom w) τ'
        = (kernel.ι (normHom C)).hom aElt τ'
          - (kernel.ι (normHom C)).hom bElt τ' := by
      rw [hnormW0, map_sub]; rfl
    -- Collapse the `w0`-sum to the norm of `kernel.ι w`, unfold, and apply the landed form.
    rw [← norm_ind_apply C ((kernel.ι (normHom C)).hom w) τ', hval, haElt, hbElt, happly]
    abel

/-- **HONEST (-2,1) target-seam norm witness: `a - b` is a norm of an element of
`ker (normHom C)` (`cup-13-5-2-3-2-2-3-1-2`).**

The strengthening of `kernelι_negSeamPullback_sub_tateNegOneCupCochain_eq_norm`
required by the assembly `cup-13-5-2-3-2-2-3-2`: writing
`a := negSeamPullback hSC ⟨mk E, _⟩` and
`b := tateNegOneCupCochain (shiftDown A) B (shiftDown C) … 0 r y (fun _ => 1)`,
the difference `a - b`, pushed through the equivariant mono `kernel.ι (normHom C)`,
is the norm `(ind C).ρ.norm w0` of an explicit `0`-cochain `w0 : G → C` **that
additionally lies in `ker (normHom C)`** (`∑_σ w0 σ = 0`).  Equivalently (by
injectivity of the mono `kernel.ι (normHom C)` and the norm-naturality
`kernel.ι ((shiftDown C).ρ.norm z) = (ind C).ρ.norm (kernel.ι z)`), `a - b` is a
genuine norm of `shiftDown C`, so its class in `Ĥ⁰(shiftDown C)` vanishes.

Proof: assemble the landed pointwise difference form
`kernelι_negSeamPullback_sub_tateNegOneCupCochain_apply`
(`kernel.ι(a-b)(τ') = ∑_σ C.ρ σ (L (σ⁻¹τ')) - B(τ')`, where `B` is the
seam-differential `φ`-contraction) with the HONEST section cancellation
`negSeamSection_cancellation_m0_kerN` (`B(τ') = ∑_σ C.ρ σ (L (σ⁻¹τ')) - ∑_σ C.ρ σ
(w0 (σ⁻¹τ'))` with `w0 ∈ ker`); the `norm L` terms cancel (`sub_sub_cancel`) and
`∑_σ C.ρ σ (w0 (σ⁻¹τ')) = (ind C).ρ.norm w0 τ'` by `norm_ind_apply`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, target degree -1);
-- foundations:ind-acyclic (Prop. 1.10)
theorem kernelι_negSeamPullback_sub_tateNegOneCupCochain_eq_norm_kerN
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    ∃ w0 : G → C.V, (normHom C).hom w0 = 0 ∧
      (kernel.ι (normHom C)).hom
            (CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
              ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
                LinearMap.mem_ker.2
                  (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩)
          - (kernel.ι (normHom C)).hom
              (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx :
                    (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y
                (fun _ => 1))
        = (ind C).ρ.norm w0 := by
  obtain ⟨w0, hw0norm, hw0⟩ := negSeamSection_cancellation_m0_kerN A B C φ x hx y hy
  refine ⟨w0, hw0norm, ?_⟩
  funext τ'
  have hpt := kernelι_negSeamPullback_sub_tateNegOneCupCochain_apply A B C φ x hx y hy τ'
  rw [hw0 τ', sub_sub_cancel] at hpt
  rw [CFT.Foundations.norm_ind_apply, ← hpt]
  rfl

-- Long proof (44 lines), the three questions: (1) necessary? Yes: the same norm decomposition as
-- `negSeamSection_cancellation_m0_kerN`, transported through `groupHomology.H0Iso` (`hcancel`,
-- `harg`). (2) lemma to extract? See the twin. (3) suboptimal or circular? No.
open CFT.Foundations CategoryTheory.Limits in
/-- **The `(-2,1)` target-seam `Ĥ⁰` coboundary witness (`cup-13-5-2-3-2-2-3-2`, the
parent deliverable).**  Assembling the honest `ker`-witness crux
`kernelι_negSeamPullback_sub_tateNegOneCupCochain_eq_norm` (`kernel.ι(a-b) = (ind C).ρ.norm c`),
the augmentation vanishing `negSeamSection_cancellation_m0_augmentation`
(`∑_σ c σ ∈ I_G·C`), and the δ₃ diagram chase
`negSeam_pullback_diff_mem_norm_range`, the difference `a - b` is a genuine norm
of `shiftDown C`: `(shiftDown C).ρ.norm w0 = a - b`.  Packaging `w0` as the
`H₀`-class `w := H0Iso.inv (mk w0)` gives the coboundary equation in exactly the
form consumed by `tateH0Class_eq_of_coboundary`

    H0Iso.inv (⟨a⟩ - ⟨b⟩) = tateH0Norm.hom w,

via the standard `H0Iso ↔ normCoinvariantsToInvariants ↔ tateH0Norm`
compatibility (mirroring `negSeam_cokernel_pi_norm_range`, Foundations/…Neg.lean:224,
and the `hcomp` step at TateExplicit.lean:531-533). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -2, target degree -1) /
-- foundations:tate-def (Def. 1.11)
theorem negSeam_tateH0Class_coboundary_witness (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin 1 → G) → B) (hy : inhomogeneousCochains.d B 1 y = 0) :
    ∃ w : groupHomology.H0 (CFT.Foundations.shiftDown C),
      (groupCohomology.H0Iso (CFT.Foundations.shiftDown C)).inv.hom
          ((⟨CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
                ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
                  LinearMap.mem_ker.2
                    (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩,
              negSeamPullback_tateNegTwoQ1CupElement_mem_invariants A B C φ x hx y hy⟩
                : (CFT.Foundations.shiftDown C).ρ.invariants)
            - ⟨tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y
                  (fun _ => 1),
                tateNegOneCupCochain_negDegSeamPullback_mem_invariants A B C φ x hx y hy⟩)
        = (CFT.Foundations.tateH0Norm (CFT.Foundations.shiftDown C)).hom w := by
  classical
  obtain ⟨c, hc⟩ :=
    kernelι_negSeamPullback_sub_tateNegOneCupCochain_eq_norm A B C φ x hx y hy
  have hg : Representation.Coinvariants.mk C.ρ ((normHom C).hom c) = 0 :=
    negSeamSection_cancellation_m0_augmentation A B C φ x hx y hy c hc
  -- Fold the two seam pullbacks `a`, `b` (both elements of `shiftDown C = ker (normHom C)`).
  set aElt : (kernel (normHom C) : Rep k G) :=
      CFT.Foundations.negSeamPullback (shiftDownShortComplex_shortExact C)
      ⟨((Rep.coinvariantsMk k G).app C).hom (tateNegTwoQ1CupElement A B C φ x y),
        LinearMap.mem_ker.2 (tateNegTwoQ1CupElement_mem_kerNorm A B C φ x hx y hy)⟩
    with haElt
  set bElt : (kernel (normHom C) : Rep k G) :=
      tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
      (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 0
      ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
        (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y (fun _ => 1)
    with hbElt
  -- Step 3 (δ₃ diagram chase): `a - b` is a genuine norm of `shiftDown C`.
  have hf : (kernel.ι (normHom C)).hom (aElt - bElt) = (ind C).ρ.norm c := by
    rw [map_sub]; exact hc
  obtain ⟨w0, hw0⟩ :=
    CFT.Foundations.negSeam_pullback_diff_mem_norm_range
      (shiftDownShortComplex_shortExact C) hf hg
  -- `hw0 : (shiftDown C).ρ.norm w0 = aElt - bElt`.
  -- Package `w0` as the `H₀`-class `w := H0Iso.inv (mk w0)`.
  refine ⟨(groupHomology.H0Iso (CFT.Foundations.shiftDown C)).inv.hom
      (Representation.Coinvariants.mk (CFT.Foundations.shiftDown C).ρ w0), ?_⟩
  set u := (groupHomology.H0Iso (CFT.Foundations.shiftDown C)).inv.hom
      (Representation.Coinvariants.mk (CFT.Foundations.shiftDown C).ρ w0) with hu
  -- `H0Iso.hom` cancels `H0Iso.inv` on the coinvariant class of `w0`.
  have hcancel : (groupHomology.H0Iso (CFT.Foundations.shiftDown C)).hom.hom u
      = Representation.Coinvariants.mk (CFT.Foundations.shiftDown C).ρ w0 := by
    rw [hu, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  -- The invariant `⟨a⟩ - ⟨b⟩` is the concrete norm image of `[w0]`.
  have harg :
      ((⟨aElt, negSeamPullback_tateNegTwoQ1CupElement_mem_invariants A B C φ x hx y hy⟩
            : (CFT.Foundations.shiftDown C).ρ.invariants)
          - ⟨bElt, tateNegOneCupCochain_negDegSeamPullback_mem_invariants A B C φ x hx y hy⟩)
        = (CFT.Foundations.normCoinvariantsToInvariants (CFT.Foundations.shiftDown C)).hom
            (Representation.Coinvariants.mk (CFT.Foundations.shiftDown C).ρ w0) := by
    apply Subtype.ext
    change aElt - bElt = (CFT.Foundations.shiftDown C).ρ.norm w0
    exact hw0.symm
  rw [harg, CFT.Foundations.tateH0Norm, ModuleCat.comp_apply, ModuleCat.comp_apply, hcancel]

/-! ### `V ∈ N·C`: REFUTED P-independent crux — DELETED (see `cup-…-4-3`)

The three P-independent theorems that used to live here —
`negSeamTargetCupElement_mem_invariants` (`V ∈ Cᴳ`),
`negSeamTargetCupElement_tateH0Class_zero` (`[V] = 0` in `Ĥ⁰(C)`), and
`negSeamTargetCupElement_mem_norm` (`V ∈ N·C`) — are FALSE as stated and were
removed (spec correction `cup-13-5-2-3-2-2-3-1-2-1-1-1-3-1-2-4-3`).

VERIFIED REFUTATION.  `k = ℚ`, `G = ℤ/2 = {1,s}`, `A = triv`, `B = C = sign`
(`ρ_s = −1`), `φ : triv ⊗ sign ≅ sign`.  Equivariant cocycle `x` with
`x![1,1]=0, x![1,s]=1` (an `IsCompleteResolutionCocycle A 1`), `1`-cocycle `y`
with `y(1)=0, y(s)=1`.  Then via `tateNegTwoQ1CupElement_eq_sum`,
`V = φ(0⊗0) + φ(1⊗ρ_s·1) = φ(1⊗(−1)) = −1 ∈ C`.  Invariance FAILS
(`C.ρ_s V = −(−1) = 1 ≠ −1 = V`, so `V ∉ Cᴳ`) and `N·C = {0}` in the sign rep
(`N_G c = c + ρ_s c = c − c = 0`), so `V ∉ N·C`.  (Consistency with the PROVEN
`tateNegTwoQ1CupElement_mem_kerNorm`: `N_G V = −1 + 1 = 0`, i.e. the cup product
only lands `V` in `ker N_G = Ĥ^{-1}` content, NOT in `Cᴳ` or `N·C`.)

The genuine `(-2,1)`/index-0 norm-image content is the P-THREADED residual
`normHom C (P •) ∈ N·C` below (`normHom_seam_mem_norm`), whose seam hypotheses
`(w', hw', P, hP)` are unsatisfiable in the refuting model (so it is vacuous, not
false, there); its proof requires the r-driven `Ĥ⁰` degeneration in the P-given
context and is deferred to `cup-…-4-2` — it must NOT route back through any
P-independent `V ∈ N·C`. -/

/-! ### Base-frame Tate-H⁰ crux tower (relocated below the seam-vanishing tower)

The base-case `q ∈ N·C` crux `exists_normImage_eq_negDegSeamTargetLift0` and its
supporting `negDegSeamTargetLift0` tower are placed here, AFTER
`seamDescentCocycle_tateClass_zero`, so the crux can cite that crux-free
`[w'] = 0` result (via the `tateCocycleClass_eq_isoInv_H1π` form-bridge) to
discharge the `H1π`-form seam-vanishing hypothesis of
`exists_normImage_of_shiftDown_seamClass_zero`.  Every real consumer of these
declarations is another member of this tower (a closed dependency sink), so the
relocation breaks no live consumer.  Task
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1`. -/

/-- **Form-bridge: the degree-1 Tate cocycle class in `H1π`/`isoCocycles₁` form.**
For `B : Rep k G` and an inhomogeneous `1`-cocycle `y` whose `Fin 1 ≃ G` reindex
`g ↦ y (fun _ => g)` is a low-degree `groupCohomology.cocycles₁ B` element, the
class `tateCocycleClass B 1 y` (built via `cocyclesMk` + `groupCohomology.π`)
coincides with the image of that `cocycles₁` element under `groupCohomology.H1π`
transported by `tateCohomologyIsoGroupCohomology B 1`.  The two presentations
differ only by the reindex absorbed by `cochainsIso₁`; this is the glue that lets
the `tateCocycleClass`-form vanishing `seamDescentCocycle_tateClass_zero` discharge
the `H1π`-form hypothesis of `exists_normImage_of_shiftDown_seamClass_zero`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14): tateCocycleClass ↔ H1π form-bridge
lemma tateCocycleClass_eq_isoInv_H1π (B : Rep.{u} k G)
    (y : (Fin (0 + 1) → G) → B)
    (hy : inhomogeneousCochains.d B 1 y = 0)
    (hm : (fun g : G => y (fun _ => g)) ∈ groupCohomology.cocycles₁ B) :
    tateCocycleClass B 1 y hy
      = (CFT.Foundations.tateCohomologyIsoGroupCohomology B 1).inv.hom
          ((groupCohomology.H1π B).hom ⟨_, hm⟩) := by
  have hh : (groupCohomology.cochainsIso₁ B).hom.hom y = fun g : G => y (fun _ => g) := by
    funext g
    simp only [groupCohomology.cochainsIso₁, Iso.symm_hom, LinearEquiv.toModuleIso_inv,
      ModuleCat.hom_ofHom, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_symm,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      Equiv.funUnique_symm_apply]
    -- residual (if any) is `y (uniqueElim g) = y (fun _ => g)`; `uniqueElim g` is
    -- defeq to `fun _ => g`, so `congr 1` closes it (no-op if simp already closed).
    all_goals congr 1
  have hi : Function.Injective ⇑(groupCohomology.iCocycles B 1) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have inner : (groupCohomology.π B 1).hom (groupCohomology.cocyclesMk y hy)
      = (groupCohomology.H1π B).hom ⟨_, hm⟩ := by
    rw [show (groupCohomology.H1π B)
          = (groupCohomology.isoCocycles₁ B).inv ≫ groupCohomology.π B 1 from rfl,
      ModuleCat.comp_apply]
    congr 1
    rw [← groupCohomology.cocyclesMk₁_eq B ⟨_, hm⟩]
    apply hi
    rw [groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
    change y = (groupCohomology.cochainsIso₁ B).inv.hom (fun g : G => y (fun _ => g))
    rw [← hh]
    exact (ModuleCat.inv_hom_apply (groupCohomology.cochainsIso₁ B) y).symm
  unfold tateCocycleClass
  rw [inner]

open CFT.Foundations CategoryTheory.Limits in
/-- **Norm-image content of the base-case seam primitive** (crux child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1`).  The irreducible Tate-H⁰
fact: the value `q := normHom C (P •)` of the degree-0 `ind C` primitive `P` of
the descent-obstruction 1-cocycle lies in the *norm subgroup* `N·C`, i.e. there is
`c : C` with `∑_{σ} ρ(σ) c = q`.  Equivalently `[q] = 0` in
`Ĥ⁰(C) = Cᴳ/N·C` (`tateCohomologyIsoNormQuotient C`), which is FORCED by the base
`r = negDegSeamPullback … (fun _ => 1)` having ZERO NORM CLASS
(`negDegSeamPullback_zero_mem_kerN`), traced to `q` through the seam cup cochain
(`hw'`) and the Tate LES of the norm SES `0 → shiftDown C →ᵢ ind C →N C → 0`
(where `ind C` induced makes the connecting map `δ : Ĥ⁰(C) → Ĥ¹(shiftDown C)` an
iso).  All the invariant-lift plumbing is discharged in the wrapper
`exists_ind_invariant_normHom_eq_negDegSeamTargetLift0` below; this lemma is the
pure `q ∈ N·C` obstruction. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): norm-image of
-- seam primitive value
theorem exists_normImage_eq_negDegSeamTargetLift0 (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y g)
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j)))
    (P : (Fin 0 → G) → ind C)
    (hP : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    ∃ c : C, ∑ σ : G, C.ρ σ c = (normHom C).hom (P (fun _ => (1 : G))) := by
  classical
  -- **Honest F1-driven route (route (a), task
  -- `profinite-cup-cyclebreak-crux-1-1-1-2`).**  The refuted F1-free seam-diagonal
  -- reduction (`exists_normImage_seamDiagonal` / `exists_normImage_seamDiagonal_cupNaive`,
  -- machine-checked FALSE, see `tasks/sources/BASECASE-ASIDE-REINDEX-REFUTATION.md`)
  -- has been REMOVED.  The base-case `q ∈ N·C` is obtained through the crux-free
  -- seam-class vanishing `[w'] = 0` (`seamDescentCocycle_tateClass_zero`, itself
  -- proved via the direct source-cup class formula F1 `tateCup_explicit_pNeg_q0`
  -- through `seamDescentCupClass_eq_deltaC`), fed — via the `tateCocycleClass ↔
  -- H1π` form-bridge `tateCocycleClass_eq_isoInv_H1π` — into the
  -- frame-independent Tate-H⁰ norm-image core
  -- `exists_normImage_of_shiftDown_seamClass_zero`.  This mirrors the honest
  -- `(-2,1)`/index-0 route (`normHom_seam_mem_norm`), and depends on F1 only
  -- through F1's STATEMENT (F1's own proof is a separate `open` task); there is no
  -- dependence on the false seam-diagonal residual.
  have hcw' := seamDescentCocycle_isCocycle A B C φ x hx y hy w' hw'
  have hbridge := tateCocycleClass_eq_isoInv_H1π (CFT.Foundations.shiftDown C) w' hcw'
    (seamPrim_mem_cocycles₁ C P w' hP)
  have hzero := seamDescentCocycle_tateClass_zero A B C φ x hx y hy w' hw'
  exact exists_normImage_of_shiftDown_seamClass_zero C P w' hP (hbridge.symm.trans hzero)

/-- **Tate-H⁰ norm-class content of the base-case seam descent** (child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1`).  Given a degree-0 `ind C`
primitive `P` of the descent-obstruction 1-cocycle `D g := ι(w' g)` (`∂P = D`),
the value `q := normHom C (P •)` is a `G`-invariant element of `C` (because
`normHom ∘ ι = 0`), and the base `r = negDegSeamPullback … (fun _ => 1)` has ZERO
NORM CLASS (`negDegSeamPullback_zero_mem_kerN`), which forces `q` into the norm
subgroup `N·C = normHom C ((ind C)ᴳ)`.  This lemma packages that fact as the
existence of a `G`-invariant `c₀ : ind C` with `normHom C c₀ = q`; the surrounding
`exists_negDegSeamTargetLift0_shiftDownPrimitive_descent` then corrects `P` by
`c₀` (whose degree-0 differential vanishes by invariance) and pulls the result
back through the mono `kernel.ι (normHom C)`.

MACHINE-CHECKED REDUCTION (session of refute-1-2-1-1-2-1-1): the invariant-lift
*construction* ("Step 3") is discharged here as compiling glue — given a `C`-level
norm witness `c` with `∑_σ ρ(σ) c = q` (the crux child
`exists_normImage_eq_negDegSeamTargetLift0`), the induced element `c₀ := σ ↦ ρ(σ) c`
is `G`-invariant with `normHom C c₀ = ∑_σ ρ(σ) c = q`.  The remaining obligation
is the pure `q ∈ N·C` fact isolated in that child. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): Tate-H⁰ norm
-- class of seam primitive
theorem exists_ind_invariant_normHom_eq_negDegSeamTargetLift0 (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y g)
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j)))
    (P : (Fin 0 → G) → ind C)
    (hP : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    ∃ c₀ : ind C, (∀ g0 : G, (ind C).ρ g0 c₀ = c₀)
      ∧ (normHom C).hom c₀ = (normHom C).hom (P (fun _ => (1 : G))) :=
  -- Reuse the shared frame-independent invariant-lift core, fed the base-case
  -- crux child `exists_normImage_eq_negDegSeamTargetLift0` (`q ∈ N·C`).
  exists_ind_invariant_normHom_of_normImage C P
    (exists_normImage_eq_negDegSeamTargetLift0 A B C φ x hx y hy w' hw' P hP)

-- Long proof (63 lines), the three questions: (1) necessary? Yes: degree-`0` twin of the
-- `q`-version (norm correction by an invariant `c₀`, pointwise pull-back, differential check). (2)
-- lemma to extract? See the twin. (3) suboptimal or circular? No.
/-- **Norm-descent of the base-case seam primitive from an `ind C` primitive**
(child `profinite-cup-base-bridge-refute-1-2-1-1-2-1`).  Given a degree-0 `ind C`
primitive `P` of the descent-obstruction 1-cocycle `D g := ι(w' g)` (`∂P = D`,
which the acyclicity of `ind C` supplies), this descends `P` to a `shiftDown C`
primitive `p'` of `w'`.  Isolates the genuine Tate-H⁰ *norm-class* content: since
`D` is norm-vanishing, `q := normHom C (P •)` is a `0`-cocycle (an element of
`Cᴳ`), and the base `r = negDegSeamPullback … (fun _ => 1)` has ZERO NORM CLASS
(`negDegSeamPullback_zero_mem_kerN`), which forces `q` into the norm subgroup
`N·C`; correcting `P` by an invariant lift of `q` gives a norm-vanishing primitive
that pulls back through the mono `kernel.ι (normHom C)` to the desired `p'`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): norm-descent of
-- seam primitive
theorem exists_negDegSeamTargetLift0_shiftDownPrimitive_descent (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y g)
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j)))
    (P : (Fin 0 → G) → ind C)
    (hP : (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 P
        = fun g => (kernel.ι (normHom C)).hom (w' g)) :
    ∃ p' : (Fin 0 → G) → CFT.Foundations.shiftDown C,
      (groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d 0 (0 + 1) p'
        = w' := by
  classical
  set ιC := kernel.ι (normHom C) with hιdef
  -- Child (Tate-H⁰ norm class): an invariant `c₀` with `normHom c₀ = normHom (P •)`.
  obtain ⟨c₀, hc0inv, hc0norm⟩ :=
    exists_ind_invariant_normHom_eq_negDegSeamTargetLift0 A B C φ x hx y hy w' hw' P hP
  -- `hP` as a `0 + 1` index (defeq to `d 0 1`).
  have hP01 : (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) P
      = fun g => (ιC).hom (w' g) := hP
  -- Corrected primitive `P' := P - c₀` (a constant shift by the invariant `c₀`).
  set P' : (Fin 0 → G) → ind C := fun σ => P σ - c₀ with hP'def
  -- `d 0 1` of the constant invariant cochain vanishes.
  have hdc0 : (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
      (fun _ : Fin 0 → G => c₀) = 0 := by
    funext g
    change (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
        (fun _ : Fin 0 → G => c₀) g = (0 : ind C)
    rw [groupCohomology.inhomogeneousCochains.d_def (ind C) 0,
      inhomogeneousCochains.d_hom_apply]
    simp [hc0inv (g 0)]
  -- `∂P' = ∂P = fun g => ι(w' g)`.
  have hdP' : (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) P'
      = fun g => (ιC).hom (w' g) := by
    have hsplit : P' = P - (fun _ : Fin 0 → G => c₀) := by
      funext σ; simp [hP'def, Pi.sub_apply]
    rw [hsplit, map_sub, hP01, hdc0, sub_zero]
  -- `normHom (P' σ) = 0` for every `σ` (single point; uses `normHom c₀ = normHom (P •)`).
  have hnorm' : ∀ σ : Fin 0 → G, (normHom C).hom (P' σ) = 0 := by
    intro σ
    have hσ : P σ = P (fun _ => (1 : G)) := by
      congr 1; funext i; exact i.elim0
    simp only [hP'def, map_sub, hσ, hc0norm, sub_self]
  -- Pull each `P' σ` back through the mono `ι` into `shiftDown C`.
  have hS := shiftDownShortComplex_shortExact C
  have hpre : ∀ σ : Fin 0 → G, ∃ pσ : CFT.Foundations.shiftDown C,
      (ιC).hom pσ = P' σ := fun σ => negSeam_exact hS (hnorm' σ)
  choose p hp using hpre
  refine ⟨p, ?_⟩
  -- `(cochainsMap ι).f 0 p = P'`.
  have hf0 : (groupCohomology.cochainsMap (MonoidHom.id G) ιC).f 0 p = P' := by
    funext σ; exact hp σ
  -- Naturality square for `cochainsMap ι`.
  have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) ιC :
      groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C) ⟶
        groupCohomology.inhomogeneousCochains (ind C)).comm 0 (0 + 1)
  have h := ConcreteCategory.congr_hom hcomm p
  simp only [CategoryTheory.comp_apply] at h
  -- `(cochainsMap ι).f 1 (∂p) = fun g => ι(w' g)`.
  have h' : (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
        ((groupCohomology.cochainsMap (MonoidHom.id G) ιC).f 0 p)
      = (groupCohomology.cochainsMap (MonoidHom.id G) ιC).f (0 + 1)
          ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d 0 (0 + 1) p) := h
  rw [hf0, hdP'] at h'
  have key : (groupCohomology.cochainsMap (MonoidHom.id G) ιC).f (0 + 1)
      ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d 0 (0 + 1) p)
      = fun g => (ιC).hom (w' g) := h'.symm
  -- `ι` is injective ⇒ `∂p = w'`.
  have hinj : Function.Injective (ιC).hom :=
    (Rep.mono_iff_injective ιC).1 inferInstance
  funext g
  have hcf : (ιC).hom
        ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d 0 (0 + 1) p g)
      = (ιC).hom (w' g) := congrFun key g
  exact hinj hcf

-- Long proof (62 lines), the three questions: (1) necessary? Yes: degree-`0` twin of the
-- `q`-version (cocycle in `ind C`, coboundary by `cocycle_isCoboundary_of_isZero_H1`, descent). (2)
-- lemma to extract? See the twin. (3) suboptimal or circular? No.
/-- **shiftDown-level degree-0 primitive for the base-case descent obstruction**
(child of `profinite-cup-base-bridge-refute-1-2-1-1`).  The norm-vanishing
descent obstruction pulls back pointwise along the mono `kernel.ι (normHom C)`
(`negSeam_exact` of `shiftDownShortComplex_shortExact C`) to a `1`-cochain `w'` in
`shiftDown C`; this lemma asserts that `w'` is a `∂`-coboundary of a degree-0
`shiftDown C` cochain `p'` (identity-face vanishing + coboundary, machine-checked
in `tasks/sources/basecase-targetlift-descent-probe.py` / `…-C3.py`).  This is the
section-dependent (fixed base `r`) analogue of the scalar
`exists_negSeamShiftDownPrimitive0` proven one Tate level down.

**Proof (R1 acyclicity-descent route).**  The obstruction `D g := ι(w' g)` is a
genuine `1`-cocycle in `ind C` (Step 1 below: `∂D = ι ∘ ∂(cup) − ∂∂(L₀) = 0`,
using `tateNegOneCupCochain_isCocycle` for the shiftDown cup cochain of the base
`r` and `negDegSeamPullback_zero_mem_kerN` for its norm class).  Since `ind C` is
induced, `H¹(G, ind C) = 0` (`isZero_groupCohomology_of_isInduced`), so the
acyclicity bridge `cocycle_isCoboundary_of_isZero_H1` produces an `ind C`
primitive `P` with `∂P = D` (Step 2).  The remaining Tate-H⁰ norm-class descent
of `P` to `shiftDown C` is `exists_negDegSeamTargetLift0_shiftDownPrimitive_descent`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): shiftDown
-- primitive (deg 0)
theorem exists_negDegSeamTargetLift0_shiftDownPrimitive (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (w' : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
    (hw' : (fun g => (kernel.ι (normHom C)).hom (w' g))
        = fun g =>
            (kernel.ι (normHom C)).hom
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback
                      (shiftDownShortComplex_shortExact A) 0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                  y g)
              - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
                  (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
                  (fun j => g (Fin.natAdd 0 j))) :
    ∃ p' : (Fin 0 → G) → CFT.Foundations.shiftDown C,
      (groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d 0 (0 + 1) p'
        = w' := by
  classical
  -- The base seam element `r` and the shiftDown cup 1-cochain it generates.
  set r : (Fin 1 → G) → (shiftDownShortComplex A).X₁ :=
    (CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
      (Fin 1 → G) → (shiftDownShortComplex A).X₁) with hrdef
  set cup : (Fin 1 → G) → CFT.Foundations.shiftDown C :=
    tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
      (shiftDownPairingLeft A B C φ) 1 (r (fun _ => 1)) y with hcupdef
  set L0 : (Fin 0 → G) → ind C := negDegSeamNaiveTargetLift0 A B C φ x hx y hy with hL0def
  set ιC := kernel.ι (normHom C) with hιdef
  -- Reindexing `(fun j => g (Fin.natAdd 0 j)) = g`.
  have hreidx : ∀ g : Fin (0 + 1) → G, (fun j => g (Fin.natAdd 0 j)) = g := by
    intro g; funext j; congr 1; apply Fin.ext; simp
  -- `D = (fun g => ι(cup g)) - ∂L₀` as `ind C` cochains.
  have hDeq : (fun g => (ιC).hom (w' g))
      = (fun g => (ιC).hom (cup g))
        - (groupCohomology.inhomogeneousCochains (ind C)).d 0 1 L0 := by
    rw [hw']
    funext g
    simp only [Pi.sub_apply]
    rw [hreidx g]
  -- Step 1: the cup cochain is a cocycle, so `∂D = 0`.
  have hcupcocy : (groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d 1 2 cup
      = 0 := by
    have h := tateNegOneCupCochain_isCocycle (CFT.Foundations.shiftDown A) B
      (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) (r (fun _ => 1))
      (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
        (shiftDownShortComplex_shortExact A) x hx) 0 y hy
    rw [hcupdef, groupCohomology.inhomogeneousCochains.d_def (CFT.Foundations.shiftDown C) 1]
    exact h
  have hDcocy : (groupCohomology.inhomogeneousCochains (ind C)).d 1 2
      (fun g => (ιC).hom (w' g)) = 0 := by
    rw [hDeq, map_sub]
    -- `∂∂L₀ = 0`.
    have hdd : (groupCohomology.inhomogeneousCochains (ind C)).d 1 2
        ((groupCohomology.inhomogeneousCochains (ind C)).d 0 1 L0) = 0 := by
      have h := ConcreteCategory.congr_hom
        (HomologicalComplex.d_comp_d (groupCohomology.inhomogeneousCochains (ind C)) 0 1 2) L0
      simpa [CategoryTheory.comp_apply] using h
    -- `∂(fun g => ι(cup g)) = ι(∂cup) = 0` via the `cochainsMap ι` comm square.
    have hcomm := ConcreteCategory.congr_hom
      ((groupCohomology.cochainsMap (MonoidHom.id G) ιC :
          groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C) ⟶
            groupCohomology.inhomogeneousCochains (ind C)).comm 1 2) cup
    simp only [CategoryTheory.comp_apply] at hcomm
    have hKF : (groupCohomology.inhomogeneousCochains (ind C)).d 1 2
        (fun g => (ιC).hom (cup g)) = 0 := by
      have e : (groupCohomology.inhomogeneousCochains (ind C)).d 1 2
            (fun g => (ιC).hom (cup g))
          = (groupCohomology.cochainsMap (MonoidHom.id G) ιC).f 2
              ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d 1 2 cup) :=
        hcomm
      rw [e, hcupcocy]
      exact map_zero _
    rw [hKF, hdd, sub_zero]
  -- Step 2: acyclicity of `ind C` gives a degree-0 primitive `P` of `D`.
  have hZ : CategoryTheory.Limits.IsZero (groupCohomology (ind C) 1) :=
    CFT.Foundations.isZero_groupCohomology_of_isInduced (CFT.Foundations.isInduced_ind C) 0
  obtain ⟨P, hP⟩ := cocycle_isCoboundary_of_isZero_H1 (ind C) hZ
    (fun g => (ιC).hom (w' g)) hDcocy
  -- Step 3: descend `P` to `shiftDown C` (Tate-H⁰ norm-class content).
  exact exists_negDegSeamTargetLift0_shiftDownPrimitive_descent A B C φ x hx y hy w' hw' P hP

-- Long proof (52 lines), the three questions: (1) necessary? Yes: the descent obstruction is
-- norm-vanishing (`normHom_negDegSeamTargetLift0_descentObstruction`), lifts pointwise to
-- `shiftDown C` and has a primitive whose image under `kernel.ι` is the correction. (2) lemma to
-- extract? Same glue as `exists_negSeamAcyclicityPrimitive`, on a different obstruction. (3)
-- suboptimal or circular? No.
/-- **Norm-vanishing acyclicity correction for the corrected `n = 1` base-case target
lift** (deliverable of `profinite-cup-base-bridge-refute-1-2-1-1`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`, `n = 1`).

This is the genuine remaining existence content of the corrected base-case target
lift, isolated as a *norm-vanishing primitive* — the exact section-dependent
analogue of the proven `p = -1` acyclicity primitive
`exists_negSeamAcyclicityPrimitive0` (`TateExplicit.lean`), generalised from a
scalar `ker N` base to the section-dependent cochain base
`r = negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx (fun _ => 1)`
(a `shiftDown A` element).

The descent-face obstruction
`KF g − ∂(negDegSeamTargetLift0) g` (with `KF g` the `ker(normHom C)`-image of
`tateNegOneCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft) 1 r y`)
is norm-vanishing and (machine-checked in
`tasks/sources/basecase-targetlift-descent-probe.py` / `…-C3.py`) an identity-face
vanishing coboundary; hence a *norm-vanishing* `Ind_G C` primitive `c` with
`∂c = KF − ∂(negDegSeamTargetLift0)` exists by the same
`shiftDownShortComplex_shortExact C` exactness (`negSeam_exact`) used one Tate
level down.  Combining `c` with the (LIFT-correct) `negDegSeamTargetLift0` yields
the corrected lift `exists_negDegSeamTargetLift0`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): acyclicity
-- correction
theorem exists_negDegSeamTargetLift0_correction (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    ∃ c : (Fin 0 → G) → ind C,
      (∀ σ : Fin 0 → G, (normHom C).hom (c σ) = 0) ∧
      (∀ g : Fin (0 + 1) → G,
        (kernel.ι (normHom C)).hom
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
              (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
              y g)
          - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
              (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
              (fun j => g (Fin.natAdd 0 j))
        = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) c
              (fun j => g (Fin.natAdd 0 j))) := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  have hnorm := normHom_negDegSeamTargetLift0_descentObstruction A B C φ x hx y hy
  have hwex : ∀ g : Fin (0 + 1) → G, ∃ w : CFT.Foundations.shiftDown C,
      (kernel.ι (normHom C)).hom w
        = (kernel.ι (normHom C)).hom
            (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
              (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
              y g)
          - (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
              (negDegSeamNaiveTargetLift0 A B C φ x hx y hy)
              (fun j => g (Fin.natAdd 0 j)) :=
    fun g => negSeam_exact hS (hnorm g)
  choose w' hw'pt using hwex
  obtain ⟨p', hp'⟩ :=
    exists_negDegSeamTargetLift0_shiftDownPrimitive A B C φ x hx y hy w' (funext hw'pt)
  refine ⟨fun σ => (kernel.ι (normHom C)).hom (p' σ), ?_, ?_⟩
  · intro σ
    have hcomp : (normHom C).hom ((kernel.ι (normHom C)).hom (p' σ))
        = (kernel.ι (normHom C) ≫ normHom C).hom (p' σ) := rfl
    rw [hcomp, kernel.condition]
    rfl
  · intro g
    have hg0 : (fun j => g (Fin.natAdd 0 j)) = g := by
      funext j
      have hj : Fin.natAdd 0 j = j := by
        apply Fin.ext; simp
      rw [hj]
    have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (ind C)).comm 0 (0 + 1)
    have h := ConcreteCategory.congr_hom hcomm p'
    simp only [CategoryTheory.comp_apply] at h
    have hstep : (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
          (fun σ => (kernel.ι (normHom C)).hom (p' σ))
        = fun g' => (kernel.ι (normHom C)).hom (w' g') := by
      calc (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
            (fun σ => (kernel.ι (normHom C)).hom (p' σ))
          = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
              ((groupCohomology.cochainsMap (MonoidHom.id G)
                (kernel.ι (normHom C))).f 0 p') := rfl
        _ = (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (0 + 1)
              ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d 0 (0 + 1)
                p') := h
        _ = (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (0 + 1) w' := by
              rw [hp']
        _ = fun g' => (kernel.ι (normHom C)).hom (w' g') := rfl
    rw [hstep, ← hw'pt g]
    exact (congrArg (kernel.ι (normHom C)).hom (congrArg w' hg0)).symm

/-- **Existence of the CORRECTED `n = 1` base-case target lift** (deliverable of
`profinite-cup-base-bridge-refute-1-2-1`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`, `n = 1`).

Sessions 1–2 of `refute-1-2` machine-refuted every *closed-form* candidate for
the corrected base-case target lift (no scalar `negDegSeamW`; no naive lift of any
`A`- or `ind A`-valued base), while machine-verifying that a degree-0 lift `u`
DOES exist — unique up to `(ind C)^G` invariants, with the invariant freedom pinned
by the `normHom` LIFT constraint.  This lemma packages that existence as a
`Classical.choose` target, exactly mirroring the proven `p = -1`
`exists_negSeamAcyclicityPrimitive0` machinery.

The witness is `u := negDegSeamTargetLift0 + c`, where the existing
`negDegSeamTargetLift0` supplies the (correct) LIFT clause
(`normHom_negDegSeamTargetLift0`) and `c` is the norm-vanishing acyclicity
correction of `exists_negDegSeamTargetLift0_correction` supplying the (corrected)
descent clause; the two combine by linearity of `normHom` and the `Ind_G C`
differential. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): corrected target
-- lift (existence)
theorem exists_negDegSeamTargetLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    ∃ u : (Fin 0 → G) → ind C,
      (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0 u
          = Phi C 0
              (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
                (Psi B ((1 + 1) + 0) y))
      ∧ (∀ g : Fin (0 + 1) → G,
          (kernel.ι (normHom C)).hom
              (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                ((CFT.Foundations.negDegSeamPullback
                    (shiftDownShortComplex_shortExact A) 0 x hx :
                    (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
                y g)
            = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u
                (fun j => g (Fin.natAdd 0 j))) := by
  classical
  obtain ⟨c, hc0, hcd⟩ := exists_negDegSeamTargetLift0_correction A B C φ x hx y hy
  refine ⟨negDegSeamNaiveTargetLift0 A B C φ x hx y hy + c, ?_, ?_⟩
  · -- LIFT: `normHom` is additive; the correction is norm-vanishing.
    rw [map_add]
    have hc : (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0 c = 0 := by
      funext σ; exact hc0 σ
    rw [hc, add_zero, normHom_negDegSeamNaiveTargetLift0]
  · -- DESCENT: `∂(n + c) = ∂n + ∂c`, and `∂c = KF − ∂n` by the correction spec.
    intro g
    rw [map_add, Pi.add_apply, ← hcd g]
    abel

/-- **The CORRECTED explicit target-seam cochain lift `u₀`, degree-0 base case,
`p ≤ -2` seam** (deliverable of `profinite-cup-base-bridge-refute-1-2`; blueprint
`cup:tate-explicit`, Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1).

The section-FREE naive lift `negDegSeamNaiveTargetLift0` (built from the outer `x`)
has the correct `normHom` LIFT but the WRONG differential: the base-case descent
LHS is genuinely section-dependent (machine-refuted, refute-1-1 / refute-1-2), so a
section-free lift cannot match it pointwise.  The corrected lift is the
`Classical.choose` witness of `exists_negDegSeamTargetLift0`, which bundles both the
(unchanged) `normHom` LIFT and the section-carrying descent identity — exactly
mirroring the proven `p = -1` `negSeamTargetLift0` (a choose-witness of
`exists_negSeamAcyclicityPrimitive0`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): corrected
-- degree-0 lift u₀
noncomputable def negDegSeamTargetLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    (Fin 0 → G) → ind C :=
  (exists_negDegSeamTargetLift0 A B C φ x hx y hy).choose

/-- **LIFT (1), degree-0 base case, `p ≤ -2` seam (corrected lift).**  `normHom C ∘ u₀`
equals the source `0`-cochain `Phi C 0 (tateNegCupCochain A B C φ (1+1) 0 x (Psi …))`.
This is `choose_spec.1` of `exists_negDegSeamTargetLift0`; the RHS carries the outer
`x` (unchanged from the naive lift's LIFT), the acyclicity correction being
norm-vanishing. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): (1) LIFT (deg 0)
theorem normHom_negDegSeamTargetLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0
        (negDegSeamTargetLift0 A B C φ x hx y hy)
      = Phi C 0
          (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
            (Psi B ((1 + 1) + 0) y)) :=
  (exists_negDegSeamTargetLift0 A B C φ x hx y hy).choose_spec.1

/-- **DESCENT (2), degree-0 base case, `p ≤ -2` (negative-degree) seam**
(deliverable of `profinite-cup-1-1-1-1-3-1-3-4-1-2-1-1-1-1-2`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `i+N=0`, `n = 1`).

The `n = 1`, `q = 0`, `p ≤ -2` analogue of the `p = -1` degree-0 descent equation
`kernelι_negSeamCupCochain_eq_d_targetLift0` (one Tate degree lower).  The
`ker(normHom C)`-image of the fixed **shifted negative-degree explicit cup
cochain** — the `p = -1`-shape cup cochain
`tateNegOneCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)`
at first-slot Tate degree `-1`, second-slot length `2`, on the seam-shifted
first-slot representative
`r = negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx (fun _ => 1)`
(a single `shiftDown A` element) with the raw second-slot cochain `y` —
equals the `Ind_G C` differential of the degree-0 target lift
`negDegSeamTargetLift0` (from `…-1-1-1-1-1`), on the reindexed `0 + 1` face.

This fixes the exact `EXPLICIT_COCHAIN` shared (byte-identically) with the
RHS cup-expansion sibling `profinite-cup-1-1-1-1-3-1-3-4-1-2-1-1-1-2` and the
snake-crux assembly `…-1-1-1-1-3`.

Since the negative-degree target lift carries no `negSeamW`/acyclicity split
(`negDegSeamTargetLift0` is the reduced naive lift directly), the descent equation
is exactly the naive-lift descent for the shifted representative: the RHS
differential of the single-element `0`-cochain collapses to `ρ(g 0) U − U`, and the
LHS unfolds (via `kernelι_shiftDown_tateNegOneCupCochain_apply` /
`negDegSeamPullback_spec`) to the τ-summed seam-differential `W`-form; the two
match after reconciling the shifted raw-`y` frame with the target lift's
`Psi B ((1+1)+0) y` frame (the degree-`(-1)` homogeneous dictionary). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): descent witness
theorem kernelι_negDegSeamCupCochain_eq_d_targetLift0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (g : Fin (0 + 1) → G) :
    ((kernel.ι (normHom C)).hom
        (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
          (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
          ((CFT.Foundations.negDegSeamPullback
              (shiftDownShortComplex_shortExact A) 0 x hx :
              (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
          y g))
      = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1)
          (negDegSeamTargetLift0 A B C φ x hx y hy)
          (fun j => g (Fin.natAdd 0 j)) :=
  -- The corrected `negDegSeamTargetLift0` is the `Classical.choose` witness of
  -- `exists_negDegSeamTargetLift0`; its descent clause is `choose_spec.2`.
  (exists_negDegSeamTargetLift0 A B C φ x hx y hy).choose_spec.2 g

-- Long proof (74 lines), the three questions: (1) necessary? Yes: degree-`0` twin of
-- `tateNegOneCupCochain_negDegSeamPullback_sub_canon_isCoboundary` (equal norms, pull-back `w`,
-- mono check). (2) lemma to extract? See the twin (follow-up in the task notes). (3) suboptimal or
-- circular? No.
/-- **Section→canonical class-reconciliation coboundary at degree `0`, base
`n = 1`** (deliverable of
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3-1-1-1-2`; blueprint
`cup:tate-explicit`, Prop. 2.14, case `p ≤ -2`, boundary `q = 0`, `n = 1`).

The `q = 0` analogue of
`tateNegOneCupCochain_negDegSeamPullback_sub_canon_isCoboundary` (which is
`[NeZero q]`-only and therefore excludes this boundary case).  The section-based
`1`-cochain and the section-FREE canonical PP `1`-cochain are cohomologous in
`shiftDown C`: their difference is `∂w` for an explicit `0`-cochain `w`.

Mirrors the q≥1 bridge with `u = negDegSeamTargetLift0` (section side,
descent identity `kernelι_negDegSeamCupCochain_eq_d_targetLift0`) and
`ub = negDegSeamNaiveTargetLift0` (canonical side, descent identity
`kernelι_PP_eq_d_targetLift0_base`, sibling `…-1-1`).  Both lifts agree along
`normHom C` (`normHom_negDegSeamTargetLift0` and
`normHom_negDegSeamNaiveTargetLift0` share the RHS `Phi C 0 (tateNegCupCochain …)`),
so `u g - ub g ∈ ker(normHom C)` and `negSeam_exact` supplies the pointwise witness
`w`; closed by `kernel.ι (normHom C)`-mono + `cochainsMap`/∂ commutation.  The base
`(fun j => g (Fin.natAdd 0 j))` descent reframe is reconciled by `harg`.

Feeding this `w` to `tateCocycleClass_eq_of_coboundary` gives the `q = 0` clause of
the base snake `seamDescentCupClass_snake`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, q = 0, n = 1): section→canon class
-- coboundary
theorem tateNegOneCupCochain_negDegSeamPullback_sub_canon_isCoboundary_q0
    (A B C : Rep k G) [DecidableEq G] (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    ∃ w : (Fin 0 → G) → (CFT.Foundations.shiftDown C),
      (fun g =>
          tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
              (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
              ((CFT.Foundations.negDegSeamPullback
                  (shiftDownShortComplex_shortExact A) 0 x hx :
                  (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
              y g
        - Phi (CFT.Foundations.shiftDown C) 1
            (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) 1 1
              (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
                (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
              (Psi B ((0 + 1) + (0 + 1))
                (fun gg : Fin ((0 + 1) + (0 + 1)) → G =>
                  y (fun i =>
                    gg (finCongr (show (0 + 2) + 0 = (0 + 1) + (0 + 1) by omega) i))))) g)
      = inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 0 w := by
  classical
  have hS := shiftDownShortComplex_shortExact C
  set u := negDegSeamTargetLift0 A B C φ x hx y hy with hudef
  set ub := negDegSeamNaiveTargetLift0 A B C φ x hx y hy with hubdef
  -- Fold the difference `1`-cochain.
  set D : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C := fun g =>
      tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
          (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
          ((CFT.Foundations.negDegSeamPullback
              (shiftDownShortComplex_shortExact A) 0 x hx :
              (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1))
          y g
        - Phi (CFT.Foundations.shiftDown C) 1
            (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
              (shiftDownPairingLeft A B C φ) 1 1
              (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
                (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
              (Psi B ((0 + 1) + (0 + 1))
                (fun gg : Fin ((0 + 1) + (0 + 1)) → G =>
                  y (fun i =>
                    gg (finCongr (show (0 + 2) + 0 = (0 + 1) + (0 + 1) by omega) i))))) g
    with hDdef
  -- Both ind lifts agree along `normHom C`, so `u g - ub g ∈ ker(normHom C)`.
  have hnorm : ∀ g : Fin 0 → G,
      (shiftDownShortComplex C).g.hom (u g - ub g) = 0 := by
    intro g
    change (normHom C).hom (u g - ub g) = 0
    have h1 := congrFun (normHom_negDegSeamTargetLift0 A B C φ x hx y hy) g
    have h2 := congrFun (normHom_negDegSeamNaiveTargetLift0 A B C φ x hx y hy) g
    rw [groupCohomology.cochainsMap_id_f_apply] at h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [map_sub, hudef, hubdef, h1, h2, sub_self]
  -- Pointwise `ker(normHom C)`-witness `w`.
  choose w hwpt using (fun g => negSeam_exact hS (hnorm g))
  refine ⟨w, ?_⟩
  rw [← groupCohomology.inhomogeneousCochains.d_def (CFT.Foundations.shiftDown C) 0]
  have hmono : Function.Injective
      ⇑(ConcreteCategory.hom ((groupCohomology.cochainsMap (MonoidHom.id G)
        (kernel.ι (normHom C))).f (0 + 1))) :=
    (ModuleCat.mono_iff_injective _).1
      (groupCohomology.cochainsMap_id_f_map_mono (kernel.ι (normHom C)) (0 + 1))
  have hw0 : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f 0 w
      = fun g => u g - ub g := by
    rw [groupCohomology.cochainsMap_id_f_apply]; funext g; exact hwpt g
  have hRHS : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (0 + 1)
        ((groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C)).d 0 (0 + 1) w)
      = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d 0 (0 + 1)
          ((groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f 0 w) := by
    have hcomm := (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C)) :
        groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C) ⟶
          groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).comm 0 (0 + 1)
    have h := ConcreteCategory.congr_hom hcomm w
    simp only [CategoryTheory.comp_apply] at h
    exact h.symm
  have hLHS : (groupCohomology.cochainsMap (MonoidHom.id G) (kernel.ι (normHom C))).f (0 + 1) D
      = (groupCohomology.inhomogeneousCochains (CFT.Foundations.ind C)).d 0 (0 + 1)
          (fun g => u g - ub g) := by
    rw [hDdef, groupCohomology.cochainsMap_id_f_apply]
    funext g
    have harg : (fun j => g (Fin.natAdd 0 j)) = g := by
      funext j; congr 1; apply Fin.ext
      simp only [Fin.val_natAdd, Nat.zero_add]
    have hsub : (fun g : Fin 0 → G => u g - ub g) = u - ub := rfl
    simp only [Function.comp_apply]
    refine (map_sub (kernel.ι (normHom C)).hom _ _).trans ?_
    rw [hsub, map_sub, Pi.sub_apply]
    congr 1
    · have hl := kernelι_negDegSeamCupCochain_eq_d_targetLift0 A B C φ x hx y hy g
      rw [harg] at hl
      rw [hudef]; exact hl
    · have hb := kernelι_PP_eq_d_targetLift0_base A B C φ x hx y hy g
      rw [harg] at hb
      rw [hubdef]; exact hb
  exact hmono (by rw [hLHS, hRHS, hw0])

-- Long proof (67 lines), the three questions: (1) necessary? Yes: the snake data for the seam cup
-- class: the shiftDown coboundary `w`, the identity `PP = cupSec - ∂w` (`hkey`) and the cocycle
-- check `hxBc`. (2) lemma to extract? No closed step with a second consumer. (3) suboptimal or
-- circular? No.
open CFT.Foundations CategoryTheory.Limits in
/-- **Base-case (`n = 1`, `q = 0`) snake descent for the seam cup class.**  The
`n = 1` boundary analogue of `tateδ_shiftDown_tateNegClass_cup_q0_snake` (which
handles `n = m + 2 ≥ 2`).  It produces the norm-SES snake data
`(u, xB)` witnessing that the source `0`-cocycle
`q0 = Phi C 0 (tateNegCupCochain A B C φ (1+1) 0 x (Psi B ((1+1)+0) y))` underlying
`α = seamDescentH0Class` lifts along `normHom C` to `u`, whose induced-module
coboundary `∂u` descends (via `kernel.ι (normHom C)`) to a `shiftDown C`
`1`-cocycle `xB` whose Tate class is EXACTLY the seam cup class `[cup]`
(`tateNegOneCupCochain` on the seam pullback `r`).  This is the genuine snake /
cup-δ content of `seamDescentCupClass_eq_deltaC`: once supplied, the general
connecting-map identity `tateδ_tateH0Class` turns `δ_C[α]` into exactly this class.
The class clause is phrased directly against `[cup]` (not the canonical
`Phi ∘ tateNegCupCochain` form) so the section-vs-canonical coboundary bridge is
absorbed here rather than in the assembly. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): base-case q=0
-- snake descent
theorem seamDescentCupClass_snake (A B C : Rep k G) (φ : A ⊗ B ⟶ C) [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0) :
    ∃ (u : (Fin 0 → G) → ind C)
      (xB : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
      (hxBc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (0 + 1) xB = 0),
      (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0 u
          = Phi C 0
              (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
                (Psi B ((1 + 1) + 0) y))
        ∧ (kernel.ι (normHom C)).hom ∘ xB
            = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u
        ∧ tateCocycleClass (CFT.Foundations.shiftDown C) (0 + 1) xB hxBc
            = tateCocycleClass (CFT.Foundations.shiftDown C) 1
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A)
                      0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y)
                (seamDescentCupCochain_isCocycle A B C φ x hx y hy) := by
  classical
  have : NeZero (0 + 1) := by rw [Nat.zero_add]; infer_instance
  -- Section-vs-canonical bridge: the section cup cochain minus the canonical PP
  -- cochain is an `ind`-coboundary (prereq `…-3-1-1-1-2`).
  obtain ⟨w, hw⟩ :=
    tateNegOneCupCochain_negDegSeamPullback_sub_canon_isCoboundary_q0 A B C φ x hx y hy
  -- `xB := PP`, the CANONICAL `Phi`/`Psi` degree-`1` cocycle (matches prereqs 1 & 2).
  set PP := Phi (CFT.Foundations.shiftDown C) 1
      (tateNegCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) 1 1
        (CFT.Foundations.negDegSeamPullbackCanon A 0 x hx :
          (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁)
        (Psi B ((0 + 1) + (0 + 1))
          (fun gg : Fin ((0 + 1) + (0 + 1)) → G =>
            y (fun i =>
              gg (finCongr (show (0 + 2) + 0 = (0 + 1) + (0 + 1) by omega) i)))))
    with hPPdef
  -- The section cup `1`-cocycle `[cup]` (RHS of the class clause).
  set cupSec :=
      tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
        (shiftDownPairingLeft A B C φ) 1
        ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
            (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y
    with hcupSecdef
  -- `cupSec` is a `1`-cocycle.
  have hcup1 : (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1).hom cupSec = 0 := by
    rw [hcupSecdef]; exact seamDescentCupCochain_isCocycle A B C φ x hx y hy
  -- `∂¹(∂⁰w) = 0`.
  have hddw : (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1).hom
        (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 0 w) = 0 := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.d_comp_d
        (groupCohomology.inhomogeneousCochains (CFT.Foundations.shiftDown C))
        0 (0 + 1) ((0 + 1) + 1)) w
    simp only [CategoryTheory.comp_apply] at h
    rw [CochainComplex.of_d, CochainComplex.of_d] at h
    exact h
  -- `PP = cupSec - ∂⁰w` (from the bridge), hence `PP` is a `1`-cocycle.
  have hkey : PP = cupSec - inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 0 w := by
    funext g
    have hg := congrFun hw g
    simp only [Pi.sub_apply]
    rw [← hg]; abel
  have hxBc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (0 + 1) PP = 0 := by
    change (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 1).hom PP = 0
    rw [hkey, map_sub, hcup1, hddw, sub_zero]
  refine ⟨negDegSeamNaiveTargetLift0 A B C φ x hx y hy, PP, hxBc, ?_, ?_, ?_⟩
  · -- (1) LIFT: `normHom C · u = q0`.
    exact normHom_negDegSeamNaiveTargetLift0 A B C φ x hx y hy
  · -- (2) DESCENT: canonical PP base descent (prereq `…-3-1-1-1-1`), after the
    -- `0 + 1` face reindex.
    funext g
    have h := kernelι_PP_eq_d_targetLift0_base A B C φ x hx y hy g
    have harg : (fun j => g (Fin.natAdd 0 j)) = g := by
      funext j; congr 1; apply Fin.ext; simp only [Fin.val_natAdd, Nat.zero_add]
    rw [harg] at h
    simp only [Function.comp_apply, hPPdef]
    exact h
  · -- (3) CLASS: `[xB] = [cup]` via the section-vs-canonical coboundary bridge.
    refine tateCocycleClass_eq_of_coboundary (CFT.Foundations.shiftDown C) 0 PP cupSec hxBc
      (by rw [hcupSecdef]; exact seamDescentCupCochain_isCocycle A B C φ x hx y hy)
      (-w) ?_
    funext g
    have hg := congrFun hw g
    change PP g - cupSec g = (inhomogeneousCochains.d (CFT.Foundations.shiftDown C) 0 (-w)) g
    rw [map_neg, Pi.neg_apply, ← hg]
    abel

-- `hcocycle`: part of the `port-source` statement (rule 5), not used by the proof.
set_option linter.unusedVariables false in
open CFT.Foundations CategoryTheory.Limits in
/-- **Snake-crux assembly for the `n = 1`, `q = 0`, `p ≤ -2` seam** (deliverable of
`profinite-cup-1-1-1-1-3-1-3-4-1-2-1-1-1-1-3`; blueprint `cup:tate-explicit`,
Prop. 2.14, case `p ≤ -2`, boundary `i+N = 0`, `n = 1`).

One Tate degree below `tateδ_shiftDown_tateH0Class_cup_snake`: the standard
snake-lemma data for the degree-`0 → 1` connecting map of
`SC = shiftDownShortComplex C` applied to the invariant `0`-cochain
`y' = Phi C 0 (tateNegCupCochain A B C φ (1+1) 0 x (Psi B ((1+1)+0) y))`.

The corrected degree-`0` target lift `negDegSeamTargetLift0` (from `…-1-1-1-1-1`)
was built precisely so that its `ker(normHom C)`-descent lands *exactly* on the
shifted negative-degree explicit seam cup cochain — the descent identity
`kernelι_negDegSeamCupCochain_eq_d_targetLift0` (`…-1-1-1-1-2`).  So, unlike the
naive-lift route (`seamDescentCupClass_snake`, which needs the section→canonical
coboundary bridge), here the seam cup cochain *is itself* the snake descent `xB`:
`u := negDegSeamTargetLift0` (LIFT via `normHom_negDegSeamTargetLift0`), `xB` is
the seam cup cochain (cocycle via `seamDescentCupCochain_isCocycle`), the descent
equation is the pointwise `…_eq_d_targetLift0` identity (after the `0 + 1` face
reindex `harg`), and the class equality is `rfl` (same cochain, `0 + 1 = 1`).

The class-equality conclusion is byte-identical to the parent DELIVERABLE's shared
`EXPLICIT_COCHAIN` (the RHS produced by the cup-expansion sibling `…-1-1-1-1-2`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): snake crux
-- assembly
theorem tateδ_shiftDown_tateNegOneClass_cup_q0_snake (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    [DecidableEq G]
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (hcocycle : inhomogeneousCochains.d C 0
        (Phi C 0 (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
          (Psi B ((1 + 1) + 0) y))) = 0) :
    ∃ (u : (Fin 0 → G) → ind C)
      (xB : (Fin (0 + 1) → G) → CFT.Foundations.shiftDown C)
      (hxBc : inhomogeneousCochains.d (CFT.Foundations.shiftDown C) (0 + 1) xB = 0),
      (groupCohomology.cochainsMap (MonoidHom.id G) (normHom C)).f 0 u
          = Phi C 0
              (tateNegCupCochain A B C φ (1 + 1) 0 (x : (Fin (1 + 1) → G) → A)
                (Psi B ((1 + 1) + 0) y))
        ∧ (kernel.ι (normHom C)).hom ∘ xB
            = (groupCohomology.inhomogeneousCochains (ind C)).d 0 (0 + 1) u
        ∧ tateCocycleClass (CFT.Foundations.shiftDown C) (0 + 1) xB hxBc
            = tateCocycleClass (CFT.Foundations.shiftDown C) 1
                (tateNegOneCupCochain (CFT.Foundations.shiftDown A) B
                  (CFT.Foundations.shiftDown C) (shiftDownPairingLeft A B C φ) 1
                  ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A)
                      0 x hx :
                      (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y)
                (seamDescentCupCochain_isCocycle A B C φ x hx y hy) := by
  classical
  have : NeZero (0 + 1) := by rw [Nat.zero_add]; infer_instance
  -- The `hcocycle` hypothesis is carried by the parent DELIVERABLE; it is not
  -- needed here because `u := negDegSeamTargetLift0` is a *genuine* target lift
  -- (its descent is pinned by `kernelι_negDegSeamCupCochain_eq_d_targetLift0`),
  -- so `∂u`'s `ker(normHom C)`-membership is not re-derived from `∂y' = 0`.
  clear hcocycle
  refine ⟨negDegSeamTargetLift0 A B C φ x hx y hy,
    tateNegOneCupCochain (CFT.Foundations.shiftDown A) B (CFT.Foundations.shiftDown C)
      (shiftDownPairingLeft A B C φ) 1
      ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx :
          (Fin 1 → G) → (shiftDownShortComplex A).X₁) (fun _ => 1)) y,
    seamDescentCupCochain_isCocycle A B C φ x hx y hy, ?_, ?_, ?_⟩
  · -- (1) LIFT: `normHom C · u = q0` (corrected lift's LIFT clause).
    exact normHom_negDegSeamTargetLift0 A B C φ x hx y hy
  · -- (2) DESCENT: the seam cup cochain descends `∂u` (corrected-lift descent
    -- identity), after the `0 + 1` face reindex.
    funext g
    have h := kernelι_negDegSeamCupCochain_eq_d_targetLift0 A B C φ x hx y hy g
    have harg : (fun j => g (Fin.natAdd 0 j)) = g := by
      funext j; congr 1; apply Fin.ext; simp only [Fin.val_natAdd, Nat.zero_add]
    rw [harg] at h
    simp only [Function.comp_apply]
    exact h
  · -- (3) CLASS: `xB` IS the seam cup cochain, so the classes are literally equal.
    rfl

open CFT.Foundations CategoryTheory.Limits in
/-- **`n = 1` boundary half of the target-degree-`0` seam identity**
(deliverable of `profinite-cup-…-1-2-1-1-1`, blueprint `cup:tate-explicit`,
Prop. 2.14, case `p ≤ -2`, boundary `i + N = 0`, `n = 1`).

The target connecting map `TateCohomology.δ (shiftDownShortComplex_shortExact C) 0` applied to
the `Ĥ⁰(C)` class of `Phi C 0 (tateNegCupCochain A B C φ (1+1) 0 x (Psi …))` equals
the shifted negative-degree cup at degree `(Int.negSucc 1 + 1, 2) = (-1, 2)` onto
`tateNegOneClass (shiftDown A) r hr ⊗ₜ tateCocycleClass B 2 y hy`, where
`r = negDegSeamPullback … 0 x hx (fun _ => 1)` (`hr` its `ker N_G` membership,
`negDegSeamPullback_zero_mem_kerN`).  The first slot lands in Tate degree `-1`
(hence `tateNegOneClass`, NOT `tateNegClass`).

CRUX-FREE ASSEMBLY.  The source `Ĥ⁰(C)` class is (by `def` + proof irrelevance on
`cocyclesMk`) exactly `seamDescentH0Class A B C φ x hx y hy = α`.  So the LHS is
`(TateCohomology.δ …) α`, which the crux-free δ_C-cancellation lemma
`seamDescentCupClass_eq_deltaC` identifies with the `Ĥ¹(shiftDown C)` class of the
explicit seam cup cochain; the shifted `(-1, 2)` cup expansion
`tateCup_shiftDown_tateNegOneClass_q0_explicit` identifies the RHS with the SAME
class (degrees `1` and `0 + 1` are defeq, cocycle proofs proof-irrelevant).
No new `sorry`; no added hypotheses. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n=1): seam
theorem tateδ_shiftDown_tateNegOneClass_cup_q0 (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C)
    (x : Rep.EquivariantValueFun A (Fin (1 + 1) → G))
    (hx : CFT.Foundations.IsCompleteResolutionCocycle A 1 x)
    (y : (Fin ((1 + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B ((1 + 1) + 0) y = 0)
    (hcocycle : inhomogeneousCochains.d C 0
        (CFT.Cup.Phi C 0 (tateNegCupCochain A B C φ (1 + 1) 0
          (x : (Fin (1 + 1) → G) → A) (CFT.Cup.Psi B ((1 + 1) + 0) y))) = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) 0).hom
        ((tateH0ToTateZero C).hom
          ((groupCohomology.π C 0).hom
            (groupCohomology.cocyclesMk
              (CFT.Cup.Phi C 0 (tateNegCupCochain A B C φ (1 + 1) 0
                (x : (Fin (1 + 1) → G) → A) (CFT.Cup.Psi B ((1 + 1) + 0) y)))
              hcocycle)))
      = (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (Int.negSucc 1 + 1) ((1 + 1 : ℕ) : ℤ)).hom
          (tateNegOneClass (shiftDown A)
              ((CFT.Foundations.negDegSeamPullback (shiftDownShortComplex_shortExact A) 0 x hx
                  : (Fin (0 + 1) → G) → (shiftDownShortComplex A).X₁) (fun _ => (1 : G)))
              (CFT.Foundations.negDegSeamPullback_zero_mem_kerN
                (shiftDownShortComplex_shortExact A) x hx)
            ⊗ₜ[k] tateCocycleClass B (1 + 1) y hy) := by
  classical
  have hcup := seamDescentCupClass_eq_deltaC A B C φ x hx y hy
  have hF3 := tateCup_shiftDown_tateNegOneClass_q0_explicit A B C φ x hx y hy
  -- The source `Ĥ⁰(C)` class is (by `def` + proof irrelevance on `cocyclesMk`)
  -- exactly `α = seamDescentH0Class`.  Isolate that class-level identity so the
  -- rewrite does not `whnf` the outer `TateCohomology.δ` application.
  have hclass : (tateH0ToTateZero C).hom
        ((groupCohomology.π C 0).hom
          (groupCohomology.cocyclesMk
            (CFT.Cup.Phi C 0 (tateNegCupCochain A B C φ (1 + 1) 0
              (x : (Fin (1 + 1) → G) → A) (CFT.Cup.Psi B ((1 + 1) + 0) y)))
            hcocycle))
      = seamDescentH0Class A B C φ x hx y hy := by
    rw [seamDescentH0Class,
      Subsingleton.elim hcocycle (seamDescentH0Cochain_isCocycle A B C φ x hx y hy)]
  -- LHS `= (TateCohomology.δ …) α`; the δ_C-cancellation and the shifted cup expansion both
  -- land on the `Ĥ¹(shiftDown C)` class of the explicit seam cup cochain (degrees
  -- `1` and `0 + 1` are defeq, cocycle proofs proof-irrelevant).
  rw [hclass]
  exact hcup.symm.trans hF3.symm


end CFT.Cup
