/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCupNegBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCompact

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerC2Compact

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Duality

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic


/-!
# Duality — the `i ≤ -2` finite-layer cup cochain map into `Z²(C^V)`

This module builds the **map definition** (Deliverable 2) and the
**lands-in-`Z²`** conclusion (Deliverable 3) of the `i ≤ -2` branch child
`dual-1-3-1-1-1-2-3-1` of the Hom-side cup leg of `dual:topological-pairing`(b).
The **input bridge** (Deliverable 1) lives in the companion module
`CFT/Duality/FiniteLayerCupNegBridge.lean` (`valueChainEquiv` / `expand` /
`continuous_expand`).

Fix `i = Int.negSucc n` with `n ≥ 1` (`NeZero n`), so `j = -i = n + 1 ≥ 2` and
the target Tate degree is `q = 2`.  For a fixed inhomogeneous cocycle
representative `yRep` of `yV ∈ H^{2-i}(G/V, A^V)` (degree `N = 2 - i = n + 3`,
encoded as a `Fin ((n+1)+2)`-cochain), the finite-layer cup cochain map sends a
degree-`i` Tate cocycle `x ∈ finiteLayerCycles A C V i` to the degree-2 cocycle
`x ∪ yV` of `C^V`.  The coefficient leg is the finite-layer realisation of the
evaluation pairing `evalPairing A C : Hom(A,C) ⊗ A ⟶ C` (exactly the `φ` of
`ContinuousCohomology.profiniteLayerCup`).

## Main definitions

* `TateCohomology.finiteLayerCupCoeffNeg` — the finite-layer evaluation coefficient
  leg `(Hom(A,C))^V ⊗ A^V ⟶ C^V`.
* `TateCohomology.negSuccTateValue` — the value-function input to
  `tateNegCupCochain`, the bridge `valueChainEquiv M n` applied to the degree-`i`
  Tate coordinate of the cocycle `x`.
* `TateCohomology.finiteLayerCupNegCochain` — the explicit inhomogeneous degree-2
  cup cochain `Phi C 2 (tateNegCupCochain … (n+1) 2 (bridge x) (Psi … yRep))`.
* `TateCohomology.finiteLayerCupNegMap` — the bundled map
  `finiteLayerCycles A C V (Int.negSucc n) → ↥(cocycles₂ (Rep.quotientToInvariants C V))`.

## Main results

* `TateCohomology.finiteLayerCupNegCochain_isCocycle` — the degree-2 cup cochain is
  an inhomogeneous 2-cocycle (`Deliverable 3`): from
  `groupCohomology.tateNegCupCochain_isCocycle` (`+ Phi_homogD`), reusing the `hcocycle`
  discharge of `tateCup_explicit_pNeg`.

blueprint.tex `cup:tate-explicit` (Prop. 2.14, case `p ≤ -2`);
`dual:topological-pairing`(b).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct
open ContinuousCohomology ClassFieldTheory TateCohomology groupCohomology
open TateCohomology (evalPairing)
open groupCohomology

namespace TateCohomology

/-- Module-local `Fintype` from `Finite` (replaces the blanket
`attribute [local instance] Fintype.ofFinite`; `TechDebt.md` rule-1 recipe). -/
noncomputable local instance instFintypeOfFiniteFiniteLayerCupNegMap (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C)) (V : OpenNormalSubgroup G)

/-- **The finite-layer evaluation coefficient leg** at `V` for the `i ≤ -2`
cup, over the finite group `G/V`: the coefficient map `(Hom(A,C))^V ⊗ A^V ⟶ C^V`
obtained by assembling the invariant tensor
`tensorCoeff (homRep A C) A V : (Hom(A,C))^V ⊗ A^V → ((Hom(A,C)) ⊗ A)^V`, then
applying the evaluation pairing on the fixed points
`fixedRepMap ((homRep A C) ⊗ A) C (evalPairing A C) V`.  This is *exactly* the
`φ` used by `ContinuousCohomology.profiniteLayerCup (homRep A C) A C (evalPairing A C)`,
so the (later) homology-agreement obligation matches through
`profiniteLayerCup_eq_map`. -/
-- blueprint.tex dual:topological-pairing (b) — finite-layer eval coeff leg (p ≤ -2)
@[implicit_reducible]
noncomputable def finiteLayerCupCoeffNeg :
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G) ⊗ Rep.quotientToInvariants A
        (V : Subgroup G)) ⟶
      Rep.quotientToInvariants C (V : Subgroup G) :=
  tensorCoeff (homRep A C) A (V : Subgroup G) ≫
    fixedRepMap ((homRep A C) ⊗ A) C (evalPairingHomRep A C) (V : Subgroup G)

open scoped Classical in
/-- **The value-function input** to `tateNegCupCochain` produced by a degree-`i`
Tate cocycle `x` (`i = Int.negSucc n`).  The degree-`i` Tate term is
`(tateComplex M).X (Int.negSucc n) = (Fin n → G/V) →₀ M`
(`M := Rep.quotientToInvariants (homRep A C) V`); the input bridge `valueChainEquiv M n`
(`CFT/Duality/FiniteLayerCupNegBridge.lean`) turns its coordinate `x` into the
complete-resolution value function `Rep.EquivariantValueFun M (Fin (n+1) → G/V)`
consumed by `groupCohomology.tateNegCupCochain`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — value-function input via the bridge
noncomputable def negSuccTateValue (n : ℕ)
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    Rep.EquivariantValueFun (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
      (Fin (n + 1) → (G ⧸ (V : Subgroup G))) :=
  valueChainEquiv (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) n
    (show (Fin n → (G ⧸ (V : Subgroup G))) →₀ Rep.quotientToInvariants (homRep A C) (V : Subgroup G)
      from x.1)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The bridge value equals `expand` of the Tate coordinate.**  Unfolds the
`valueChainEquiv` forward map to the explicit section-value expansion `expand`. -/
lemma negSuccTateValue_eq (n : ℕ) (x : finiteLayerCycles A C V (Int.negSucc n)) :
    negSuccTateValue A C V n x =
      expand (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) n
        (show (Fin n → (G ⧸ (V : Subgroup G))) →₀ Rep.quotientToInvariants (homRep A C)
            (V : Subgroup G)
          from x.1) :=
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
open scoped Classical in
/-- **Complete-resolution cocycle condition from the finite-layer cocycle
condition** (blueprint.tex `foundations:tate-def`, Def. 1.11).  If
`x ∈ finiteLayerCycles A C V (Int.negSucc n)` (a degree-`i` Tate cocycle, `n ≥ 1`),
its bridged value function `negSuccTateValue A C V n x` is a complete-resolution
cocycle.  The degree-`i = Int.negSucc n` Tate differential `d i (i+1)` is
*definitionally* the inhomogeneous chain differential `(inhomogeneousChains M).d n (n-1)`
(`tateComplex_d_neg`); under the bridge `reduce ∘ expand = id` (`reduce_expand`)
this is exactly the `reduce`-form of the cocycle condition
(`reduce_d_eq_zero_iff`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — finite-layer cocycle ⇒ complete-res cocycle
theorem finiteLayerCycles_isCompleteResolutionCocycle (n : ℕ) [NeZero n]
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants (homRep A C)
        (V : Subgroup G)) n
      (negSuccTateValue A C V n x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [negSuccTateValue_eq, ← reduce_d_eq_zero_iff, reduce_expand]
  -- Goal: `(inhomogeneousChains M).d (m+1) ((down ℕ).next (m+1)) x.1 = 0`.
  -- Turn the finite-layer cocycle membership into the chain-differential vanishing.
  have hx : (finiteLayerSc A C V (Int.negSucc (m + 1))).g.hom
      (show (Fin (m + 1) → (G ⧸ (V : Subgroup G))) →₀ Rep.quotientToInvariants (homRep A C)
          (V : Subgroup G)
        from x.1) = 0 :=
    LinearMap.mem_ker.mp x.2
  rw [finiteLayerSc_g_eq] at hx
  have hnext : (ComplexShape.up ℤ).next (Int.negSucc (m + 1)) = -((m : ℤ) + 1) := by
    rw [CochainComplex.next]; push_cast [Int.negSucc_eq]; ring
  have hx1 := (tateComplex_d_next_hom_eq_zero_iff _ _ (-((m : ℤ) + 1)) hnext
    (show (Fin (m + 1) → (G ⧸ (V : Subgroup G))) →₀ Rep.quotientToInvariants (homRep A C)
        (V : Subgroup G)
      from x.1)).mp hx
  -- Source index `Int.negSucc (m+1)` is defeq `-(m+2)`, so `tateComplex_d_neg` applies.
  have key : ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).d
      (-((m : ℤ) + 2)) (-((m : ℤ) + 1))).hom
      (show (Fin (m + 1) → (G ⧸ (V : Subgroup G))) →₀ Rep.quotientToInvariants (homRep A C)
          (V : Subgroup G)
        from x.1) = 0 := hx1
  rw [tateComplex_d_neg] at key
  -- `(down ℕ).next (m+1) = m` aligns the goal index with `key`.
  have hdn : (ComplexShape.down ℕ).next (m + 1) = m := by
    rw [ChainComplex.next_nat_succ]
  rw [hdn]
  exact key

/-- **The explicit inhomogeneous degree-2 cup cochain** `G/V^2 → C^V` induced by
the degree-`i` Tate cocycle `x` and the fixed cocycle representative `yRep` of
`yV` (degree `N = (n+1)+2 = 2 - i`).  This is the `p ≤ -2` explicit cup cochain of
`cup:tate-explicit` at the finite layer:
`Phi C 2 (tateNegCupCochain … (n+1) 2 (bridge x) (Psi A N yRep))` with the
coefficient leg `finiteLayerCupCoeffNeg` and `bridge x = negSuccTateValue A C V n x`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, q = 2) — explicit inhomogeneous 2-cochain
@[implicit_reducible]
noncomputable def finiteLayerCupNegCochain (n : ℕ)
    (yRep : (Fin ((n + 1) + 2) → (G ⧸ (V : Subgroup G))) → Rep.quotientToInvariants A
        (V : Subgroup G))
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    (Fin 2 → (G ⧸ (V : Subgroup G))) → Rep.quotientToInvariants C (V : Subgroup G) :=
  Phi (Rep.quotientToInvariants C (V : Subgroup G)) 2
    (tateNegCupCochain (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
        (Rep.quotientToInvariants A (V : Subgroup G))
      (Rep.quotientToInvariants C (V : Subgroup G)) (finiteLayerCupCoeffNeg A C V) (n + 1) 2
      ((negSuccTateValue A C V n x : (Fin (n + 1) → (G ⧸ (V : Subgroup G))) → _))
      (Psi (Rep.quotientToInvariants A (V : Subgroup G)) ((n + 1) + 2) yRep))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Deliverable 3 (lands-in-`Z²`).**  The explicit degree-2 cup cochain
`finiteLayerCupNegCochain` is an inhomogeneous 2-cocycle of `C^V`:
`inhomogeneousCochains.d (Rep.quotientToInvariants C V) 2 (…) = 0`.  This is exactly the
`hcocycle` obligation of `tateCup_explicit_pNeg`: `tateNegCupCochain_isCocycle`
(homogeneity + `homogD C 2 = 0`, given `x` a complete-resolution cocycle
via `finiteLayerCycles_isCompleteResolutionCocycle` and `yRep` a cocycle) then
`Phi_homogD` turns the homogeneous cocycle into the inhomogeneous coboundary
vanishing. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2, q = 2): hcocycle at the finite layer
theorem finiteLayerCupNegCochain_isCocycle (n : ℕ) [NeZero n]
    (yRep : (Fin ((n + 1) + 2) → (G ⧸ (V : Subgroup G))) → Rep.quotientToInvariants A
        (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G))
        ((n + 1) + 2) yRep = 0)
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    inhomogeneousCochains.d (Rep.quotientToInvariants C (V : Subgroup G)) 2
        (finiteLayerCupNegCochain A C V n yRep x) = 0 := by
  classical
  have hx : TateCohomology.IsCompleteResolutionCocycle
      (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) n (negSuccTateValue A C V n x) :=
    finiteLayerCycles_isCompleteResolutionCocycle A C V n x
  have hcc := tateNegCupCochain_isCocycle (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
    (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C (V : Subgroup G))
    (finiteLayerCupCoeffNeg A C V) n (negSuccTateValue A C V n x) hx 2
    (Psi (Rep.quotientToInvariants A (V : Subgroup G)) ((n + 1) + 2) yRep)
    (isHomogeneous_Psi (Rep.quotientToInvariants A (V : Subgroup G)) ((n + 1) + 2) yRep)
    (homogD_Psi_eq_zero (Rep.quotientToInvariants A (V : Subgroup G)) ((n + 1) + 2) yRep hy)
  have h := Phi_homogD (Rep.quotientToInvariants C (V : Subgroup G)) 2 _ hcc.1
  rw [hcc.2, map_zero] at h
  -- `h : 0 = (inhomogeneousCochains.d C 2).hom (Phi C 2 (tateNegCupCochain …))`
  exact h.symm

/-- **Deliverable 2 (the map).**  The `i ≤ -2` finite-layer cup cochain map
`finiteLayerCycles A C V (Int.negSucc n) → ↥(cocycles₂ (Rep.quotientToInvariants C V))`.  For a
fixed cocycle representative `yRep` of `yV` (with cocycle witness `hy`), it sends
a degree-`i` Tate cocycle `x` to the degree-2 cocycle `x ∪ yV` of `C^V`, packaged
in the compact model `cocycles₂ (Rep.quotientToInvariants C V)` of `dual-1-3-1-1-1-1` via the
Mathlib low-degree comparison `isoCocycles₂` applied to `cocyclesMk` of the
explicit cup cochain (`finiteLayerCupNegCochain_isCocycle`). -/
-- blueprint.tex dual:topological-pairing (b) — finite-layer cup cochain map (i ≤ -2)
@[implicit_reducible]
noncomputable def finiteLayerCupNegMap (n : ℕ) [NeZero n]
    (yRep : (Fin ((n + 1) + 2) → (G ⧸ (V : Subgroup G))) → Rep.quotientToInvariants A
        (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G))
        ((n + 1) + 2) yRep = 0)
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    ↥(cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))) :=
  (groupCohomology.isoCocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))).hom
    (groupCohomology.cocyclesMk (finiteLayerCupNegCochain A C V n yRep x)
      (finiteLayerCupNegCochain_isCocycle A C V n yRep hy x))

/-- **The source Tate class of a degree-`i` cocycle** (`i = Int.negSucc n`, `n ≥ 1`),
as an element of `Ĥⁱ(G/V, Hom(A,C)^V) = (tateCohomologyFunctor i).obj (Rep.quotientToInvariants
(homRep A C) V)`.
Mirrors `negOneSrcClass` (`CFT/Duality/FiniteLayerCupNegOne.lean`) for the `i ≤ -2`
branch: it is the image of `x` under the projection to the concrete subquotient model
`finiteLayerQuot = Zⁱ/Bⁱ` (`Submodule.mkQ` of `finiteLayerBoundaries`) transported back
along `finiteLayerHomologyEquiv`.  The `letI` aligns the `ℤ`-module instance on the
cocycles with the one `finiteLayerBoundaries` is built over. -/
-- blueprint.tex dual:topological-pairing (a) — source Tate class of a cocycle (i ≤ -2)
@[implicit_reducible]
noncomputable def negSuccSrcClass (n : ℕ)
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    tateCohomology (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) (Int.negSucc n) := by
  letI : Module ℤ ↑(finiteLayerCycles A C V (Int.negSucc n)) :=
    (finiteLayerCycles A C V (Int.negSucc n)).module
  exact (finiteLayerHomologyEquiv A C V (Int.negSucc n)).symm
    ((finiteLayerBoundaries A C V (Int.negSucc n)).mkQ x)

-- BUMP: A.1 (`respectTransparency.types`), per-declaration knob.
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
open scoped Classical in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Source-class identification (i ≤ -2).**  The concrete source Tate class
`negSuccSrcClass x` (the image of the cocycle `x` under the projection to
`finiteLayerQuot = Zⁱ/Bⁱ` transported back by `finiteLayerHomologyEquiv`) coincides
with the explicit `p ≤ -2` representative `TateCohomology.tateNegClass` of its bridged
value function `negSuccTateValue A C V n x` (a complete-resolution cocycle via
`finiteLayerCycles_isCompleteResolutionCocycle`).  Both are the degree-`i = Int.negSucc n`
homology class of the same Tate-complex cycle read through the shared
`tateComplex`/`tateCohomology` model; this pins the source factor of the
homology-agreement statement to the shape consumed by `tateCup_explicit_pNeg`.
Deferred to the source-identification child `dual-1-3-1-1-1-2-3-3-1`. -/
-- blueprint.tex dual:topological-pairing (a) / cup:tate-explicit (p ≤ -2) — source class
theorem negSuccSrcClass_eq_tateNegClass (n : ℕ) [NeZero n]
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    negSuccSrcClass A C V n x
      = TateCohomology.tateNegClass (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) n
          (negSuccTateValue A C V n x)
          (finiteLayerCycles_isCompleteResolutionCocycle A C V n x) := by
  -- Length (44 lines, half of them comments): necessary as written — two model bridges, the cycle
  -- (`iCycles` injectivity) and the homology projection (`moduleCatCyclesIso_inv_π_apply`). The
  -- general lemma would be a `finiteLayerSc` ↔ `(tateComplex _).sc` API in `FiniteLayerCompact`
  -- (shared with the `i = -1` sibling); not this module's to add. Strategy direct, not circular.
  -- Pin the `ℤ`-module instance on the cocycles carrier to the `.module` used by
  -- `finiteLayerBoundaries`/`negSuccSrcClass` (avoids the `AddCommGroup.toIntModule`
  -- diamond when elaborating `mkQ`).
  let : Module ℤ ↑(finiteLayerCycles A C V (Int.negSucc n)) :=
    (finiteLayerCycles A C V (Int.negSucc n)).module
  -- Rewrite the RHS Tate class as the homology class of the native Tate cycle
  -- `tateNegTateCycle` (`CFT/Cup/TateNegChainRepr.lean`, `homologyπ_tateNegTateCycle`).
  rw [← groupCohomology.homologyπ_tateNegTateCycle
      (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) n
      (negSuccTateValue A C V n x)
      (finiteLayerCycles_isCompleteResolutionCocycle A C V n x)]
  -- Both source cycles have the same underlying inhomogeneous `n`-chain `x.1`
  -- (`reduce ∘ expand = id`), so they agree by `iCycles` injectivity.
  have hcyc : (finiteLayerSc A C V (Int.negSucc n)).moduleCatCyclesIso.inv.hom x
      = groupCohomology.tateNegTateCycle (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) n
          (negSuccTateValue A C V n x)
          (finiteLayerCycles_isCompleteResolutionCocycle A C V n x) := by
    apply (ModuleCat.mono_iff_injective
      ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).iCycles
          (Int.negSucc n))).1
      inferInstance
    rw [groupCohomology.iCycles_tateNegTateCycle, negSuccTateValue_eq, reduce_expand]
    change (finiteLayerSc A C V (Int.negSucc n)).iCycles.hom
        ((finiteLayerSc A C V (Int.negSucc n)).moduleCatCyclesIso.inv.hom x) = _
    -- Mathlib v4.36: the `rw` now closes the goal; the former terminal `rfl` is redundant.
    rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  -- Bridge the RHS homology projection to the concrete `moduleCatHomologyIso` model.
  have hrhs : ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).homologyπ
          (Int.negSucc n)).hom
        ((finiteLayerSc A C V (Int.negSucc n)).moduleCatCyclesIso.inv.hom x)
      = (finiteLayerSc A C V (Int.negSucc n)).moduleCatHomologyIso.inv.hom
          ((finiteLayerBoundaries A C V (Int.negSucc n)).mkQ x) := by
    -- `(tateComplex M).homologyπ (negSucc n)` is defeq `(finiteLayerSc …).homologyπ`,
    -- and `finiteLayerBoundaries.mkQ x = moduleCatLeftHomologyData.π x`; close by defeq.
    exact ShortComplex.moduleCatCyclesIso_inv_π_apply
      (finiteLayerSc A C V (Int.negSucc n)) x
  -- `negSuccSrcClass = finiteLayerHomologyEquiv.symm (mkQ x)` is defeq to
  -- `moduleCatHomologyIso.inv.hom (mkQ x)` (`finiteLayerHomologyEquiv` is
  -- `moduleCatHomologyIso.toLinearEquiv.toAddEquiv`).
  rw [← hcyc, hrhs]
  -- `negSuccSrcClass x = finiteLayerHomologyEquiv.symm (mkQ x)`, and
  -- `finiteLayerHomologyEquiv = moduleCatHomologyIso.toLinearEquiv.toAddEquiv`, whose
  -- `.symm` application is defeq to `moduleCatHomologyIso.inv.hom`.
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Target model bridge (i ≤ -2), step 4.**  The LHS `H2π`-model of the
`i ≤ -2` finite-layer cup cochain map.  Since `finiteLayerCupNegMap` is *defined*
as `isoCocycles₂.hom (cocyclesMk (finiteLayerCupNegCochain …))` and
`H2π = isoCocycles₂.inv ≫ π 2` (`Mathlib.…GroupCohomology.LowDegree`), the two
`isoCocycles₂` legs cancel (`Iso.inv_hom_id_apply`), leaving the degree-2 class of
the explicit cup cochain `finiteLayerCupNegCochain`.  This is STEP 4 of
`finiteLayerCupNegMap_homology_agreement` (mirrors
`finiteLayerCupCochainNegOne_H2π_bridge` for `i = -1`; here it is simpler because
the map is already built through `isoCocycles₂` rather than a raw `cocycles₂`
subtype). -/
-- blueprint.tex dual:topological-pairing (b) — LHS H2π model of the i ≤ -2 cup cochain
theorem finiteLayerCupNegMap_H2π_bridge (n : ℕ) [NeZero n]
    (yRep : (Fin ((n + 1) + 2) → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A
        (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G))
        ((n + 1) + 2) yRep = 0)
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    (groupCohomology.H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom
        (finiteLayerCupNegMap A C V n yRep hy x)
      = (groupCohomology.π (Rep.quotientToInvariants C (V : Subgroup G)) 2).hom
          (groupCohomology.cocyclesMk (finiteLayerCupNegCochain A C V n yRep x)
            (finiteLayerCupNegCochain_isCocycle A C V n yRep hy x)) := by
  rw [finiteLayerCupNegMap, groupCohomology.H2π]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1
  exact Iso.hom_inv_id_apply (groupCohomology.isoCocycles₂
      (Rep.quotientToInvariants C (V : Subgroup G))) _

/-- **Coefficient pull-through for `Phi ∘ tateNegCupCochain`.**  Post-composing the
explicit `p ≤ -2` cup cochain `Phi C' q (tateNegCupCochain … φ …)` with a coefficient
map `ψ : C' ⟶ D'` folds `ψ` into the pairing leg `φ ↦ φ ≫ ψ`.  `Phi` only reindexes
the argument and `tateNegCupCochain` is a finite `φ.hom`-sum, so this is `map_sum`
plus `Rep.hom_comp`.  This is the cochain-level content of STEP 3 (coefficient
functoriality) of `finiteLayerCupNegMap_homology_agreement`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p ≤ -2): cup-cochain coefficient functoriality
private lemma phi_tateNegCupCochain_postcomp {k G' : Type} [CommRing k] [Group G'] [Finite G']
    {A' B' C' D' : Rep k G'} (φ : A' ⊗ B' ⟶ C') (ψ : C' ⟶ D')
    (j q : ℕ) (a : (Fin j → G') → A') (b : (Fin (j + (q + 1)) → G') → B') :
    (fun σ => ψ.hom
      (groupCohomology.Phi C' q (groupCohomology.tateNegCupCochain A' B' C' φ j q a b) σ))
      = groupCohomology.Phi D' q (groupCohomology.tateNegCupCochain A' B' D' (φ ≫ ψ) j q a b) := by
  funext σ
  simp only [groupCohomology.Phi, LinearMap.coe_mk, AddHom.coe_mk,
    groupCohomology.tateNegCupCochain_apply, map_sum, Rep.hom_comp]
  exact Finset.sum_congr rfl (fun τ _ => (LinearMap.comp_apply _ _ _).symm)

/-- **Degree relabel of the Tate coefficient-functoriality map** (local copy of the
generic `cofinalNonposASide_functor_map_degree_cast`).  For `m = m'`,
`(tateCohomologyFunctor m).map φ` is the one at `m'` conjugated by degree-cast
`eqToHom`s. -/
private lemma tateFunctor_map_degree_cast {k H : Type}
    [CommRing k] [Group H] [Finite H] {X Y : Rep k H} (φ : X ⟶ Y) {m m' : ℤ} (h : m = m') :
    (tateCohomologyFunctor (R := k) (G := H) m).map φ
      = eqToHom (by rw [h]) ≫ (tateCohomologyFunctor (R := k) (G := H) m').map φ
          ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- **Degree relabel of the Tate↔group comparison iso** (`hom` direction).  For
`j = j'`, `(tateCohomologyIsoGroupCohomology M j).hom` is the one at `j'`
conjugated by degree-cast `eqToHom`s. -/
private lemma isoGC_hom_degree_cast {H : Type} [Group H] [Finite H] (M : Rep ℤ H)
    {j j' : ℕ} [NeZero j] [NeZero j'] (h : j = j') :
    (TateCohomology.tateCohomologyIsoGroupCohomology M j).hom
      = eqToHom (by rw [h]) ≫ (TateCohomology.tateCohomologyIsoGroupCohomology M j').hom
          ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- **Tate↔group comparison is natural in the coefficients, `groupCohomology.map` form.**
`TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology` with its right leg respelled
from `(groupCohomology.functor ℤ H n).map φ` to `groupCohomology.map (MonoidHom.id H) φ n`, so
that the composite is typed through `groupCohomology _ n` and the iso legs cancel by plain
`rw` (the degree-`(n : ℤ)` sibling of `ClassFieldTheory.tateIso_hom_naturality`). -/
private lemma tateIso_hom_naturality_nat {H : Type} [Group H] [Finite H] {X Y : Rep ℤ H}
    (φ : X ⟶ Y) (n : ℕ) [NeZero n] :
    (tateCohomologyFunctor (R := ℤ) (G := H) (n : ℤ)).map φ ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology Y n).hom
      = (TateCohomology.tateCohomologyIsoGroupCohomology X n).hom ≫
        groupCohomology.map (MonoidHom.id H) φ n := by
  have h := TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology φ n
  rw [groupCohomology.functor_map] at h
  exact h

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Coefficient pull-through (i ≤ -2, step 3).**  Post-composing the explicit degree-2
cochain built with `tensorCoeff` by the evaluation map `fixedRepMap (evalPairing A C)` gives
`finiteLayerCupNegCochain` (extracted from `finiteLayerCupNegMap_homology_agreement`). -/
private lemma fixedRepMap_comp_negCupCochain (n : ℕ)
    (yRep : (Fin ((n + 1) + 2) → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A
        (V : Subgroup G))
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    (fun σ => (fixedRepMap (homRep A C ⊗ A) C (evalPairingHomRep A C)
        (V : Subgroup G)).hom
      (groupCohomology.Phi (Rep.quotientToInvariants (homRep A C ⊗ A) (V : Subgroup G)) 2
        (groupCohomology.tateNegCupCochain (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants
              (homRep A C ⊗ A) (V : Subgroup G))
          (tensorCoeff (homRep A C) A (V : Subgroup G)) (n + 1) 2
          ((negSuccTateValue A C V n x : (Fin (n + 1) → (G ⧸ (V : Subgroup G))) → _))
          (groupCohomology.Psi (Rep.quotientToInvariants A (V : Subgroup G))
            ((n + 1) + 2) yRep)) σ))
      = finiteLayerCupNegCochain A C V n yRep x := by
  rw [finiteLayerCupNegCochain, finiteLayerCupCoeffNeg]
  exact phi_tateNegCupCochain_postcomp _ _ (n + 1) 2 _ _

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
open scoped Classical in
/-- **Homology agreement (i ≤ -2).**  After post-composing with the degree-2 class
map `H2π (Rep.quotientToInvariants C V)` (`cocyclesTwoClassMap_continuous`, `dual-1-3-1-1-1-1`), the
`i ≤ -2` finite-layer cup cochain map `finiteLayerCupNegMap` represents the
homology-level finite-layer cup
`profiniteLayerCup (homRep A C) A C (evalPairing A C) i (2-i) hm hq V` applied to
`srcClass(x) ⊗ yV`, where `srcClass(x) = negSuccSrcClass x` is the source Tate class
of the cocycle `x` (`i = Int.negSucc n`) and `yV = [yRep]` is the degree-`(2-i)`
class of `yRep` (here `2 - i = (n+1)+2`).  The target-degree bridge
`(i + (2-i)).toNat = 2` is absorbed by `eqToHom`.

Proof route (child `dual-1-3-1-1-1-2-3-3-2`): rewrite `profiniteLayerCup` to its
coefficient-map form (`profiniteLayerCup_eq_map`) and the source factor to the
explicit `p ≤ -2` representative (`negSuccSrcClass_eq_tateNegClass`); identify the
`B`-leg `π (cocyclesMk yRep hy)` with `tateCocycleClass (Rep.quotientToInvariants A V) ((n+1)+2)
yRep hy`
via `tateCohomologyIsoGroupCohomology`; apply the explicit `p ≤ -2`, `q = 2`
representative `tateCup_explicit_pNeg` (`CFT/Cup/TateExplicit.lean`); fold the
coefficient functoriality `tateCohomologyFunctor.map (fixedRepMap (evalPairing))`
into the explicit cochain (`tensorCoeff ≡ fixedRepMap = finiteLayerCupCoeffNeg`); and
identify the `H2π`/`isoCocycles₂` target model with the degree-2
`tateCohomologyIsoGroupCohomology` transport of the explicit cochain
`finiteLayerCupNegCochain`. -/
-- blueprint.tex dual:topological-pairing (b) — homology agreement of the i ≤ -2 cup cochain map
theorem finiteLayerCupNegMap_homology_agreement (n : ℕ) [NeZero n]
    (yRep : (Fin ((n + 1) + 2) → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A
        (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G))
        ((n + 1) + 2) yRep = 0)
    (x : finiteLayerCycles A C V (Int.negSucc n)) :
    (H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom (finiteLayerCupNegMap A C V n yRep hy x)
      = (eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)))
            (show (Int.negSucc n + (((n + 1) + 2 : ℕ) : ℤ)).toNat = 2 by
              rw [Int.negSucc_eq]; push_cast; omega))).hom
          ((ContinuousCohomology.profiniteLayerCup (homRep A C) A C (evalPairingHomRep A C)
              (Int.negSucc n) (((n + 1) + 2 : ℕ) : ℤ)
              (by push_cast; omega) (by rw [Int.negSucc_eq]; push_cast; omega) V).hom
            (negSuccSrcClass A C V n x ⊗ₜ[ℤ]
              (groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) ((n + 1) + 2)).hom
                (groupCohomology.cocyclesMk yRep hy))) := by
  -- Length (~80 lines, a third comments): the four blueprint steps (source class, explicit
  -- `p ≤ -2` formula, coefficient pull-through, target model). Extracted: the pull-through
  -- (`fixedRepMap_comp_negCupCochain`) and the degree casts (`tateFunctor_map_degree_cast`,
  -- `isoGC_hom_degree_cast`). Further extraction = one lemma shared with the `i = -1` mirror
  -- `finiteLayerCupCochainNegOne_homology_agreement`. Strategy direct, not circular.
  have : NeZero ((((n + 1) + 2 : ℕ) : ℤ)).toNat := ⟨by push_cast; omega⟩
  have : NeZero ((Int.negSucc n + (((n + 1) + 2 : ℕ) : ℤ)).toNat) :=
    ⟨by rw [Int.negSucc_eq]; push_cast; omega⟩
  rw [ContinuousCohomology.profiniteLayerCup_eq_map, negSuccSrcClass_eq_tateNegClass]
  -- Expand the finite-layer cup to its coefficient-map form (`profiniteLayerCup_eq_map`),
  -- rewrite the source factor to the explicit `p ≤ -2` representative
  -- (`negSuccSrcClass_eq_tateNegClass`), and unfold the categorical composite / tensor
  -- into nested `ModuleCat` applications so the abstract Tate cup
  -- `tateCup … tensorCoeff (Int.negSucc n) ((n+1)+2)` is applied directly to
  -- `tateNegClass … ⊗ₜ (iso.inv (π (cocyclesMk yRep hy)))`.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply]
  -- After step 2 the goal matches the `i = -1` mirror
  -- (`finiteLayerCupCochainNegOne_homology_agreement`, `dual-1-3-1-1-1-2-2-3-2`):
  -- RHS is the `eqToHom`/`isoGC` transport of
  -- `tateCohomologyFunctor.map (fixedRepMap (evalPairing))` applied to the explicit
  -- Tate class of
  -- `Phi C 2 (tateNegCupCochain … tensorCoeff (n+1) 2 (negSuccTateValue x) (Psi yRep))`.
  have : NeZero ((n + 1) + 2) := ⟨by omega⟩
  -- Step 1: identify the `B`-leg with `tateCocycleClass (Rep.quotientToInvariants A V) ((n+1)+2)
  -- yRep hy`.
  rw [show ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants A (V : Subgroup G)))
              (by rw [Int.toNat_natCast] :
                (((((n + 1) + 2 : ℕ) : ℤ).toNat : ℕ) : ℤ) = (((n + 1) + 2 : ℕ) : ℤ)))).hom
            (((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (V : Subgroup G))
                ((((n + 1) + 2 : ℕ) : ℤ).toNat)).inv).hom
              ((groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) ((n + 1) + 2)).hom
                (groupCohomology.cocyclesMk yRep hy))))
          = groupCohomology.tateCocycleClass (Rep.quotientToInvariants A
              (V : Subgroup G)) ((n + 1) + 2) yRep hy from by
        rw [groupCohomology.tateCocycleClass]; rfl]
  -- Step 2: apply the explicit `p ≤ -2`, `q = 2` Tate cup formula `tateCup_explicit_pNeg`.
  have key := groupCohomology.tateCup_explicit_pNeg
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) (Rep.quotientToInvariants A
        (V : Subgroup G))
    (Rep.quotientToInvariants (homRep A C ⊗ A) (V : Subgroup G)) (tensorCoeff (homRep A C) A
        (V : Subgroup G))
    n (negSuccTateValue A C V n x)
    (finiteLayerCycles_isCompleteResolutionCocycle A C V n x)
    2 yRep hy
  -- `key` uses the `@[implicit_reducible]` wrapper `groupCohomology.tateNegClass`; unfold it to the
  -- `TateCohomology.tateNegClass` produced by `negSuccSrcClass_eq_tateNegClass`.
  dsimp only [groupCohomology.tateNegClass] at key
  rw [key]
  -- Steps 3+4: fold the coefficient functoriality
  -- `tateCohomologyFunctor.map (fixedRepMap (evalPairing))` into the explicit cochain
  -- (`tensorCoeff ≫ fixedRepMap = finiteLayerCupCoeffNeg`) and identify the
  -- `H2π`/`isoCocycles₂` target model with the degree-2 `tateCohomologyIsoGroupCohomology`
  -- transport of `finiteLayerCupNegCochain`; mirrors steps 3-4 of
  -- `finiteLayerCupCochainNegOne_homology_agreement` (`dual-1-3-1-1-1-2-2-3-2`).
  -- Step 4 (target model): `finiteLayerCupNegMap_H2π_bridge` rewrites the LHS to
  -- `(π (Rep.quotientToInvariants C V) 2).hom (cocyclesMk (finiteLayerCupNegCochain …))`.
  rw [finiteLayerCupNegMap_H2π_bridge A C V n yRep hy x]
  have hK : (Int.negSucc n + (((n + 1) + 2 : ℕ) : ℤ)) = ((2 : ℕ) : ℤ) := by
    rw [Int.negSucc_eq]; push_cast; ring
  simp only [groupCohomology.tateCocycleClass]
  have hKn : (Int.negSucc n + (((n + 1) + 2 : ℕ) : ℤ)).toNat = 2 := by
    rw [hK, Int.toNat_natCast]
  rw [tateFunctor_map_degree_cast
      (fixedRepMap (homRep A C ⊗ A) C (evalPairingHomRep A C) (V : Subgroup G)) hK,
    isoGC_hom_degree_cast (Rep.quotientToInvariants C (V : Subgroup G)) hKn]
  -- Fuse all applied morphisms into one composite and collapse the degree-cast `eqToHom`s.
  simp only [← ModuleCat.comp_apply, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  -- The RHS composite is now
  -- `π B 2 ≫ isoGC B 2 .inv ≫ (T 2).map ψ ≫ isoGC C 2 .hom` applied to `cocyclesMk W`.
  -- Naturality of the Tate↔group comparison in the coefficient leg turns
  -- `(T 2).map ψ ≫ isoGC C 2 .hom` into `isoGC B 2 .hom ≫ groupCohomology.map id ψ 2`; the
  -- `isoGC B 2 .inv ≫ isoGC B 2 .hom` legs cancel by plain `rw`: `tateIso_hom_naturality_nat`
  -- keeps the composite typed through `groupCohomology _ 2`, not `(functor ℤ _ 2).obj`.
  rw [tateIso_hom_naturality_nat, Iso.inv_hom_id_assoc, ModuleCat.comp_apply,
    map_id_π_cocyclesMk]
  -- Conclude: both sides are `π C 2` of `cocyclesMk` of equal cochains.
  congr 1
  apply (ModuleCat.mono_iff_injective
    (groupCohomology.iCocycles (Rep.quotientToInvariants C (V : Subgroup G)) 2)).1 inferInstance
  rw [groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
  exact (fixedRepMap_comp_negCupCochain A C V n yRep x).symm

end TateCohomology
