/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.CompatDeflLayerBothProfiniteNegOne
import CFT.ProfiniteCup.CompatDeltaBothPosDiscStage2Pass

/-!
# Degree-`(-1)` negative-factor cochain-to-class bridge (`N = 0` / norm-kernel)

Task `dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1-2-1` (blueprint
`prop:profinite-cup-compat` (v'-β) / `cup:tate` (Prop. 2.13)).

This module is the **`N = 0` / norm-kernel twin** of
`CFT.ProfiniteCup.homologyπ_cyclesMk_botRelabelNegCochain`
(`CompatDeltaBothPosDiscStage2Pass.lean`).  It shows that the degree-`(-1)`
norm-kernel connecting cochain `nkNegOneCochain A a`
(`CompatDeflLayerBothProfiniteNegOne.lean`) represents exactly the degree-`(-1)`
Tate class `CFT.Cup.tateNegOneClass A a ha` under the comparison bridge.

## Main results

* `nkNegOneCochain_eq_iCycles_tateNegOneHomCycle` — **underlying-cochain
  reconciliation** (the norm-kernel analog of
  `botRelabelNegCochain_eq_componentNegEquiv_reduce`): as cochains
  `X_{-1} ⟶ A`,

      nkNegOneCochain A a = ((homCochainComplex A).iCycles (-1)) (tateNegOneHomCycle A a ha).

  Both are equivariant value-function cochains; compare through the injective
  value-function equivalence `dualStandardComplexValueEquiv A 0`.  A negative
  cochain's value function is determined by its value on the native
  permutation-basis generator `single (fun _ => 1) 1` (equivariance transports
  it to every `u = (u 0) • (fun _ => 1)`), and there both sides read off `a`:
  the LHS by definition of `nkNegOneValueFun`, the RHS by
  `CFT.Cup.iCycles_tateNegOneHomCycle_hom_gen`
  (`CFT/Cup/TateExplicit.lean`), whose generator
  `(mixedDomainIso ℤ H 1).inv (single (fun _ => 1) 1)` coincides `rfl`-defeq with
  `(dualStandardComplex_xIso ℤ H 0).inv (single (fun _ => 1) 1)`.

* `homologyπ_cyclesMk_nkNegOneCochain` — **class-level bridge** (the direct
  analog of `homologyπ_cyclesMk_botRelabelNegCochain`): the `homCochainComplex`
  homology class of the cocycle `cyclesMk (nkNegOneCochain A a)` equals the
  comparison-bridge image of `tateNegOneClass A a ha`.  Proof reduces (via the
  `iCycles`-mono of `homCochainComplex`) to the cochain reconciliation, then
  applies `CFT.Cup.tateCohomologyIsoLinearYonedaHomology_tateNegOneClass`.
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.ProfiniteCup

open CFT.Foundations CFT.ProfiniteCohomology CFT.Cup

-- Route P (p15-finite-refactor-7): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationFiberSum.lean`).
private noncomputable local instance instFintypeOfFiniteCDBPS2PNOB (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {H : Type} [Group H] [Finite H] [DecidableEq H]

/-- `iCycles` (in `.hom` form) of a `cyclesMk` element recovers the underlying
cochain; local copy of the `private` helper `iCycles_cyclesMk'` in
`CompatDeltaBothPosDiscStage2Pass.lean`. -/
private lemma forget2Ab_apply3 {M N : ModuleCat ℤ} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat ℤ) Ab).map f x = f.hom x := rfl

omit [DecidableEq H] in
private lemma iCycles_cyclesMk'' {M : Rep ℤ H} (i j : ℤ)
    (hj : (ComplexShape.up ℤ).next i = j)
    (x : (forget₂ (ModuleCat ℤ) Ab).obj ((homCochainComplex M).X i))
    (hx : ((forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex M).d i j)) x = 0) :
    ((homCochainComplex M).iCycles i).hom ((homCochainComplex M).cyclesMk x j hj hx) = x := by
  have h := (homCochainComplex M).i_cyclesMk x j hj hx
  simpa only [forget2Ab_apply3] using h

/-- **Underlying-cochain reconciliation (`N = 0` / norm-kernel).**  The degree-`-1`
norm-kernel connecting cochain `nkNegOneCochain A a` coincides, as a cochain
`X_{-1} ⟶ A`, with the underlying cochain of the target Tate cycle
`tateNegOneHomCycle A a ha` read through `(homCochainComplex A).iCycles (-1)`.
This is the norm-kernel twin of
`botRelabelNegCochain_eq_componentNegEquiv_reduce`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / cup:tate (Prop. 2.13) — cochain reconciliation
theorem nkNegOneCochain_eq_iCycles_tateNegOneHomCycle (A : Rep ℤ H) (a : A)
    (ha : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk ℤ H).app A).hom a) = 0) :
    (nkNegOneCochain A a : (CFT.Cup.homCochainComplex A).X (-1))
      = ((CFT.Cup.homCochainComplex A).iCycles (-1)).hom
          (CFT.Cup.tateNegOneHomCycle A a ha) := by
  -- Length (~47 lines). Necessary as written: the identity is proved pointwise through the
  -- injective value-function equivalence (equivariance reduces every tuple to the base tuple
  -- `fun _ => 1`, where `iCycles_tateNegOneHomCycle_hom_gen` evaluates). The general lemma behind it
  -- — "two cochains `X₀ ⟶ A` agreeing on the base tuple are equal" — is not available upstream of
  -- this module; extracting it would serve one consumer, so it stays inline. The construction is
  -- right (`nkNegOneCochain` is `valueEquiv.symm` of its value function, consumed through
  -- `nkNegOneValueFun_apply`); the strategy is direct, not circular.
  -- Both sides are morphisms `(dualStandardComplex ℤ H).X 0 ⟶ A`; compare via the
  -- injective value-function equivalence.
  show (nkNegOneCochain A a : (dualStandardComplex ℤ H).X 0 ⟶ A)
      = ((CFT.Cup.homCochainComplex A).iCycles (-1)).hom
          (CFT.Cup.tateNegOneHomCycle A a ha)
  -- Value of a negative cochain on the native permutation basis (in `Rep.Hom.hom` form).
  have hval : ∀ (F : (dualStandardComplex ℤ H).X 0 ⟶ A) (u : Fin (0 + 1) → H),
      (CFT.Foundations.dualStandardComplexValueEquiv A 0 F : (Fin (0 + 1) → H) → A) u
        = (Rep.Hom.hom F) ((Rep.Hom.hom (CFT.Foundations.dualStandardComplex_xIso ℤ H 0).inv)
            (MonoidAlgebra.single u (1 : ℤ))) := by
    intro F u
    rw [CFT.Foundations.dualStandardComplexValueEquiv_apply_coe, Linear.homCongr_apply]
    simp only [Iso.refl_hom, Category.comp_id]
    rfl
  apply (CFT.Foundations.dualStandardComplexValueEquiv A 0).injective
  apply Subtype.ext
  funext u
  set F : (dualStandardComplex ℤ H).X 0 ⟶ A :=
    ((CFT.Cup.homCochainComplex A).iCycles (-1)).hom (CFT.Cup.tateNegOneHomCycle A a ha) with hF
  -- LHS value function is `nkNegOneValueFun A a`, so its value at `u` is `A.ρ (u 0) a`.
  have hLHS : (CFT.Foundations.dualStandardComplexValueEquiv A 0
        (nkNegOneCochain A a) : (Fin (0 + 1) → H) → A) u = A.ρ (u 0) a := by
    rw [nkNegOneCochain, LinearEquiv.apply_symm_apply, nkNegOneValueFun_apply]
  -- Equivariance of the RHS value function: value at `u` = `A.ρ (u 0) •` value at `fun _ => 1`.
  have hu : ((u 0) • (fun _ : Fin (0 + 1) => (1 : H))) = u := by
    funext i
    fin_cases i
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rfl
  have hequiv := Rep.EquivariantValueFun.apply_smul
      (CFT.Foundations.dualStandardComplexValueEquiv A 0 F) (u 0)
      (fun _ : Fin (0 + 1) => (1 : H))
  rw [hu] at hequiv
  -- Value at the base generator `fun _ => 1` is `a` (via `iCycles_tateNegOneHomCycle_hom_gen`).
  have hbase : (CFT.Foundations.dualStandardComplexValueEquiv A 0 F
        : (Fin (0 + 1) → H) → A) (fun _ => 1) = a := by
    rw [hval, hF,
      show (Rep.Hom.hom (CFT.Foundations.dualStandardComplex_xIso ℤ H 0).inv)
            (MonoidAlgebra.single (fun _ : Fin (0 + 1) => (1 : H)) (1 : ℤ))
          = (CFT.Cup.mixedDomainIso ℤ H 1).inv.hom
            (MonoidAlgebra.single (fun _ : Fin 1 => (1 : H)) (1 : ℤ)) from rfl]
    exact CFT.Cup.iCycles_tateNegOneHomCycle_hom_gen A a ha
  -- Assemble.
  change (CFT.Foundations.dualStandardComplexValueEquiv A 0 (nkNegOneCochain A a)
        : (Fin (0 + 1) → H) → A) u
      = (CFT.Foundations.dualStandardComplexValueEquiv A 0 F : (Fin (0 + 1) → H) → A) u
  rw [hLHS, hequiv, hbase]

/-- **The reconciled degree-`(-1)` norm-kernel cochain `nkNegOneCochain A a`
represents the negative Tate class `tateNegOneClass A a ha`.**  Its class in
`Ĥ⁻¹(H, A)` (the `homCochainComplex` homology class of the cocycle, transported
along the comparison bridge) is exactly `tateNegOneClass A a ha`.  This is the
`N = 0` / norm-kernel twin of `homologyπ_cyclesMk_botRelabelNegCochain`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / cup:tate (Prop. 2.13)
theorem homologyπ_cyclesMk_nkNegOneCochain (A : Rep ℤ H) (a : A)
    (ha : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk ℤ H).app A).hom a) = 0) :
    ((CFT.Cup.homCochainComplex A).homologyπ (Int.negSucc 0)).hom
        ((CFT.Cup.homCochainComplex A).cyclesMk (nkNegOneCochain A a)
          (Int.negSucc 0 + 1) (by simp)
          (deflLayer_forget₂_cocycle A (Int.negSucc 0) (nkNegOneCochain A a)
            (nkNegOneCochain_comp_d A a ha)))
      = (CFT.Cup.tateCohomologyIsoLinearYonedaHomology A (-1)).hom.hom
          (CFT.Cup.tateNegOneClass A a ha) := by
  -- Reduce the class identity to equality of the two cocycles, then (via the
  -- `iCycles`-mono of `homCochainComplex`) to the cochain reconciliation.
  -- (`Int.negSucc 0` is used where `nkNegOneCochain` forces it; it is defeq to `-1`,
  -- the degree of the Tate cycle/class machinery.  We stay in term mode — using the
  -- default transparency `isDefEq` for the `Int.negSucc 0 ≡ -1` reconciliation — because
  -- `rw`/`apply` re-typecheck at `instances` transparency, at which the mixed goal is
  -- not type-correct.)
  -- `iCycles` of the `cyclesMk` cocycle recovers the underlying cochain (at `negSucc 0`).
  have e1 :
      ((CFT.Cup.homCochainComplex A).iCycles (Int.negSucc 0)).hom
          ((CFT.Cup.homCochainComplex A).cyclesMk (nkNegOneCochain A a)
            (Int.negSucc 0 + 1) (by simp)
            (deflLayer_forget₂_cocycle A (Int.negSucc 0) (nkNegOneCochain A a)
              (nkNegOneCochain_comp_d A a ha)))
        = nkNegOneCochain A a :=
    iCycles_cyclesMk'' (Int.negSucc 0) (Int.negSucc 0 + 1) (by simp) (nkNegOneCochain A a)
      (deflLayer_forget₂_cocycle A (Int.negSucc 0) (nkNegOneCochain A a)
        (nkNegOneCochain_comp_d A a ha))
  -- The cochain reconciliation (at `-1`).
  have e2 := nkNegOneCochain_eq_iCycles_tateNegOneHomCycle A a ha
  -- `iCycles` is mono, so the two cocycles agree as cycles (compared at `-1`).
  have hcyc :
      ((CFT.Cup.homCochainComplex A).cyclesMk (nkNegOneCochain A a)
            (Int.negSucc 0 + 1) (by simp)
            (deflLayer_forget₂_cocycle A (Int.negSucc 0) (nkNegOneCochain A a)
              (nkNegOneCochain_comp_d A a ha))
          : (CFT.Cup.homCochainComplex A).cycles (-1))
        = CFT.Cup.tateNegOneHomCycle A a ha :=
    (ModuleCat.mono_iff_injective
      ((CFT.Cup.homCochainComplex A).iCycles (-1))).mp inferInstance (e1.trans e2)
  -- Assemble: apply `homologyπ (-1)` to `hcyc`, then the bridge representative lemma.
  exact (congrArg (fun z => ((CFT.Cup.homCochainComplex A).homologyπ (-1)).hom z) hcyc).trans
    (CFT.Cup.tateCohomologyIsoLinearYonedaHomology_tateNegOneClass A a ha).symm

end CFT.ProfiniteCup
