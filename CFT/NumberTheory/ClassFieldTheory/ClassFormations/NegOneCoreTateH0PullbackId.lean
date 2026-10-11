/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnLayerIso

public import CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingReprNeg

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit



/-!
# Part 9: the CORE `Ĥ⁰`-representative identity for the finite Tate connecting map

This module discharges the strictly-smaller CORE sublemma of the `δ`-value
computation for the UN-column short exact sequence (blueprint
`\label{cf:tate-les-lc-surj}`, ~7404–7470): the equality, in `Ĥ⁰(S.X₁)`, of the
two invariant representatives

* the connecting representative `negSeamPullback hS ⟨[S.g xW'], _⟩` produced by the
  abstract closed form `groupCohomology.tateδ_tateNegOneClass`, and
* a *supplied* residual representative `c₀res` of `i(c₀) = N_{G/U}(xW')`.

## Mathematical content

`negSeamPullback hS ā` (see `CFT/Foundations/TateConnectingReprNeg.lean`) lifts the
coinvariants class `ā = [S.g xW']` through a **chosen** section of `S.g`, applies the
seam norm `N_H = Σ_{τ ∈ H} ρ τ`, and pulls the result back along the mono `S.f`.
Its `S.f`-image is `N_H (negSeamLift hS ā)`.  We are additionally handed a genuine
`S.X₂`-lift `xW'` of the same class (`S.g xW'` has class `ā`) whose seam norm equals
the `S.f`-image of the target residual representative, i.e. `S.f c₀res = N_H xW'`.

Because `negSeamLift hS ā` and `xW'` both project (via `S.g` then `mk`) to the same
coinvariants class `ā`, their difference lies in the augmentation submodule, so by
the δ₃ well-definedness chase `negSeam_pullback_diff_mem_norm_range` the difference
`negSeamPullback hS ā - c₀res` is a genuine norm `N_H w`.  A norm has trivial class
in `Ĥ⁰` (`negSeam_cokernel_pi_norm_range`), so the two `tateH0Class`
representatives coincide.

The main abstract lemma `tateH0Class_negSeamPullback_eq` is stated for an arbitrary
finite group `H` and short exact sequence `S`; the corollary
`tateH0Class_negSeamPullback_unSurjColumn_eq` specialises it to
`S = unSurjColumn A A'' j U` at a finite quotient level, matching the wording of the
owning `δ`-value task.

## Import discipline

Strictly BELOW `NegOneUniversalNormDescentML`; imports only the UN-column boundary
files (`UNSurjectivityColumn`, `UNSurjectivityColumnLayerIso`), the concrete
negative-seam connecting representative (`TateConnectingReprNeg`), and the abstract
Tate representative API (`groupCohomology.TateExplicit`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]` (`Representation.norm`, `tateCohomology`): the source carried a
-- file-level `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1)
-- forbids. A named `local instance` is `instanceReducible`, so the statements stay
-- defeq-interchangeable with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteNegOneCoreTateH0PullbackId (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section Abstract

variable {k H : Type u} [CommRing k] [Group H] [Finite H]

/-- **CORE `Ĥ⁰`-representative identity (abstract form).**  For a short exact
sequence `S : 0 → S.X₁ → S.X₂ → S.X₃ → 0` of `Rep k H` (`H` finite), a genuine
middle lift `xW' : S.X₂` whose image class `[S.g xW'] ∈ (S.X₃)_H` is norm-killed
(`ht`), and a supplied invariant `c₀res : (S.X₁)ᴴ` whose `S.f`-image is the seam
norm of `xW'` (`hc₀ : S.f c₀res = N_H xW'`), the abstract connecting
representative `negSeamPullback hS ⟨[S.g xW'], _⟩` and `c₀res` represent the same
class in `Ĥ⁰(S.X₁)`.

The two lifts `negSeamLift hS [S.g xW']` and `xW'` of the class `[S.g xW']` differ
by an augmentation element, so `negSeamPullback hS ⟨[S.g xW'], _⟩ - c₀res` is a norm
by the δ₃ well-definedness chase `negSeam_pullback_diff_mem_norm_range`; a norm has
trivial `Ĥ⁰`-class (`negSeam_cokernel_pi_norm_range`). -/
-- blueprint.tex cf:tate-les-lc-surj (~7404–7470): CORE Ĥ⁰-representative equality
theorem tateH0Class_negSeamPullback_eq
    {S : ShortComplex (Rep k H)} (hS : S.ShortExact) (xW' : S.X₂)
    (ht : (TateCohomology.normCoinvariantsToInvariants S.X₃).hom
            (((Rep.coinvariantsMk k H).app S.X₃).hom (S.g.hom xW')) = 0)
    (c₀res : S.X₁.ρ.invariants)
    (hc₀ : S.f.hom c₀res.1 = S.X₂.ρ.norm xW') :
    groupCohomology.tateH0Class S.X₁
        ⟨TateCohomology.negSeamPullback hS
            ⟨((Rep.coinvariantsMk k H).app S.X₃).hom (S.g.hom xW'),
              LinearMap.mem_ker.2 ht⟩,
          TateCohomology.negSeamPullback_mem_invariants hS _⟩
      = groupCohomology.tateH0Class S.X₁ c₀res := by
  classical
  set ā : LinearMap.ker (TateCohomology.normCoinvariantsToInvariants S.X₃).hom :=
    ⟨((Rep.coinvariantsMk k H).app S.X₃).hom (S.g.hom xW'), LinearMap.mem_ker.2 ht⟩
    with hā_def
  set a := TateCohomology.negSeamPullback hS ā with ha_def
  have ha_inv : a ∈ S.X₁.ρ.invariants :=
    TateCohomology.negSeamPullback_mem_invariants hS ā
  -- Step 1: the difference of the two pull-backs is a norm.
  obtain ⟨w, hw⟩ := TateCohomology.negSeam_pullback_diff_mem_norm_range hS
    (d₁ := a - c₀res.1)
    (c := TateCohomology.negSeamLift hS ā.1 - xW')
    (by
      rw [ha_def, map_sub, TateCohomology.negSeamPullback_spec hS ā, hc₀,
        TateCohomology.negSeamNorm, map_sub])
    (by
      rw [map_sub, map_sub, TateCohomology.negSeamLift_g_mk, sub_eq_zero, hā_def]
      rfl)
  -- Step 2: a norm has trivial `Ĥ⁰`-class, so the two cokernel classes agree.
  have hmem : (a - c₀res.1) ∈ S.X₁.ρ.invariants := sub_mem ha_inv c₀res.2
  have hcok := TateCohomology.negSeam_cokernel_pi_norm_range (a - c₀res.1) hmem hw
  have key : (cokernel.π (TateCohomology.tateH0Norm S.X₁)).hom
        ((groupCohomology.H0Iso S.X₁).inv.hom ⟨a, ha_inv⟩)
      = (cokernel.π (TateCohomology.tateH0Norm S.X₁)).hom
        ((groupCohomology.H0Iso S.X₁).inv.hom c₀res) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have heq : (⟨a, ha_inv⟩ : S.X₁.ρ.invariants) - c₀res = ⟨a - c₀res.1, hmem⟩ := by
      apply Subtype.ext; rfl
    rw [heq]
    exact hcok
  -- Step 3: repackage the cokernel classes as `tateH0Class` representatives.
  rw [← groupCohomology.tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv S.X₁ ⟨a, ha_inv⟩,
    ← groupCohomology.tateCohomologyIsoNormQuotient_inv_cokernelπ_H0Iso_inv S.X₁ c₀res, key]

end Abstract

section UNColumn

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **CORE `Ĥ⁰`-representative identity for the UN column** (specialisation of
`tateH0Class_negSeamPullback_eq` to `S = unSurjColumn A A'' j U`).  With
`xW' : unLayerRep A U` a genuine UN middle element, `t := N_U(j)(xW')` its
image (`= S.g xW'`) norm-killed at `U`, and `c₀res` a supplied residual
representative of `i(c₀) = N_{G/U}(xW')` (`hc₀`), the abstract connecting
representative agrees with `c₀res` in `Ĥ⁰((unSurjColumn A A'' j U).X₁)`. -/
-- blueprint.tex cf:tate-les-lc-surj (~7404–7470): CORE identity on the UN column
theorem tateH0Class_negSeamPullback_unSurjColumn_eq
    (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (h : UNNormImageSurjAt A A'' j U)
    (xW' : unLayerRep A U)
    (ht : (TateCohomology.normCoinvariantsToInvariants (unLayerRep A'' U)).hom
            (((Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unLayerRep A'' U)).hom
              ((unNormImageRepHom A A'' j U).hom xW')) = 0)
    (c₀res : (unResidualRep A A'' j U).ρ.invariants)
    (hc₀ : (unSurjColumn A A'' j U).f.hom c₀res.1
            = (unLayerRep A U).ρ.norm xW') :
    groupCohomology.tateH0Class (unSurjColumn A A'' j U).X₁
        ⟨TateCohomology.negSeamPullback (unSurjColumn_shortExact A A'' j U h)
            ⟨((Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unLayerRep A'' U)).hom
                ((unNormImageRepHom A A'' j U).hom xW'),
              LinearMap.mem_ker.2 ht⟩,
          TateCohomology.negSeamPullback_mem_invariants _ _⟩
      = groupCohomology.tateH0Class (unSurjColumn A A'' j U).X₁ c₀res :=
  tateH0Class_negSeamPullback_eq (unSurjColumn_shortExact A A'' j U h) xW' ht c₀res hc₀

end UNColumn

end ClassFieldTheory
