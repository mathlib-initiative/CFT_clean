/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDualityChainIso


/-!
# Bridge interface: the `homNorm` representative as a `tateNegClass`

Statements-first scaffold for the model bridge `profinite-cup-1-1-1-4-1`.

Two currently-unlinked presentations of negative-degree Tate homology meet here:

* the `tateNegClass` model (`groupCohomology.tateNegClass` / `TateCohomology.tateNegClass`),
  built via `reduce` / `reduceCycle` on Mathlib's `inhomogeneousChains` and
  `completeNegHomologyIso` over the *dual-standard-complex* Hom complex, and

* the truncated-Hom model
  (`ContinuousCohomology.truncHomComplex` / `homNorm` / `truncHomHomologyIso`),
  built over the truncated Hom-complex on `negTerm k G i = Rep.ofMulAction k G (Fin i → G)`.

This module pins the interface (the value function `x_z` of a `homNorm z`
representative, the cocycle hypothesis derivable from the truncated-Hom cycle
condition, and the transported right-hand-side class `homNormTruncClass`) and
states the bridge lemma identifying the two.  Every bridge proof is `sorry`'d to
a proof child (`profinite-cup-1-1-1-4-1-2` for `n ≥ 2`,
`profinite-cup-1-1-1-4-1-3` for the `n = 1` boundary).

## Degree bookkeeping

For `A : Rep k G`, `z : (negTerm k G (n+1)).V →ₗ[k] A.V`:
* `homNorm (negTerm k G (n+1)) A z : negTerm k G (n+1) ⟶ A` is the norm
  representative; its value function is `x_z`.
* `truncHomTerm A p = Hom(negTerm k G (p+2), A)`, so `homNorm z` lives in
  `truncHomTerm A (n-1)` and its homology class in `(truncHomComplex A).homology (n-1)`.
* For `n = m + 2 ≥ 2`, `truncHomHomologyIso A m : homology (m+1) ≅ Θ^{-(m+3)}`, and
  `Int.negSucc (m+2) = -(m+3)`, so the class transports into
  `tateCohomology A (Int.negSucc (m+2))` — exactly where `tateNegClass A (m+2)` lands.
* `n = 1` (`homology 0`) is a genuine boundary: `truncHomHomologyToHomology` is
  undefined there and `homology 0 ≅ groupHomology 1` is *false* (the truncation
  drops `X(1) → X(0)`); it is handled by the separate child
  `profinite-cup-1-1-1-4-1-3`.
-/

@[expose] public section

open CategoryTheory
open ContinuousCohomology groupCohomology TateCohomology

namespace ContinuousCohomology

universe u

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/Cup/TateExplicit.lean`).
noncomputable local instance instFintypeOfFiniteDTNB (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)

/-- **Value function of the norm representative** (`profinite-cup-1-1-1-4-1`).
The `G`-equivariant value function `x_z` of the norm representative
`homNorm (negTerm k G (n+1)) A z : negTerm k G (n+1) ⟶ A`, obtained through the
permutation-module universal property `Rep.ofMulActionValueEquiv`.  This is the
input consumed by `groupCohomology.tateNegClass`. -/
-- blueprint.tex profinite-cohom:deflation-chain (norm representative value function)
noncomputable def xOfZ (n : ℕ) (z : (negTerm k G (n + 1)).V →ₗ[k] A.V) :
    Rep.EquivariantValueFun A (Fin (n + 1) → G) :=
  Rep.ofMulActionValueEquiv A (Fin (n + 1) → G) (homNorm (negTerm k G (n + 1)) A z)

/-- Pointwise API of `xOfZ`: its value at `s` is the norm representative evaluated on the
basis vector `single s 1`.  Consumers rewrite with this instead of unfolding `xOfZ`. -/
lemma xOfZ_apply (n : ℕ) (z : (negTerm k G (n + 1)).V →ₗ[k] A.V) (s : Fin (n + 1) → G) :
    (xOfZ A n z : (Fin (n + 1) → G) → A) s
      = (homNorm (negTerm k G (n + 1)) A z).hom (MonoidAlgebra.single s (1 : k)) :=
  rfl

/-! ### The `n = m + 2 ≥ 2` bridge -/

/-- **Truncated-Hom cycle condition** on `z` for `n = m + 2`
(`profinite-cup-1-1-1-4-1`).  The norm representative
`homNorm (negTerm k G (m+3)) A z` lives in `truncHomTerm A (m+1)`; the condition
that it is a cycle of `truncHomComplex A` is the vanishing of the outgoing
differential `truncHomD A m` on it. -/
-- blueprint.tex profinite-cohom:deflation-chain (truncHom cycle condition on homNorm z)
def IsTruncHomCycle (m : ℕ) (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V) : Prop :=
  (truncHomD A m).hom (homNorm (negTerm k G (m + 1 + 2)) A z) = 0

/-- Unfolding API of `IsTruncHomCycle`, used instead of unfolding the definition. -/
lemma isTruncHomCycle_iff (m : ℕ) (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V) :
    IsTruncHomCycle A m z ↔ (truncHomD A m).hom (homNorm (negTerm k G (m + 1 + 2)) A z) = 0 :=
  Iff.rfl

/-- **The `homNorm z` cycle** in `(truncHomComplex A).cycles (m+1)`
(`profinite-cup-1-1-1-4-1`).  Packages the norm representative
`homNorm (negTerm k G (m+3)) A z`, together with the truncated-Hom cycle
condition, as an element of the cycles at homology degree `m + 1`. -/
-- blueprint.tex profinite-cohom:deflation-chain (homNorm z as a truncHom cycle)
@[implicit_reducible]
noncomputable def homNormCycle (m : ℕ) (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V)
    (hz : IsTruncHomCycle A m z) :
    (forget₂ (ModuleCat.{u} k) Ab).obj ((truncHomComplex A).cycles (m + 1)) :=
  (truncHomComplex A).cyclesMk (homNorm (negTerm k G (m + 1 + 2)) A z) m
    (ChainComplex.next_nat_succ m)
    (by
      -- `d (m+1) m = truncHomD A m` and `hz : truncHomD A m (homNorm z) = 0`.
      have hd : (truncHomComplex A).d (m + 1) m = truncHomD A m := truncHomComplex_d A m
      rw [hd]
      exact hz)

/-- **Transported right-hand-side class** (`profinite-cup-1-1-1-4-1`), `n = m + 2`.
The `tateCohomology A (Int.negSucc (m+2))` class obtained by taking the homology
class of the `homNorm z` cycle in `(truncHomComplex A).homology (m+1)` and
transporting it through the homology–duality bridge `truncHomHomologyIso A m`
(`homology (m+1) ≅ Θ^{-(m+3)}`), identifying `Int.negSucc (m+2) = -(m+3)`.  This
is the presentation consumed by `deflCochain_homologyMap_eq_deflationTateNeg`. -/
-- blueprint.tex profinite-cohom:deflation-chain (RHS: transported homNorm z homology class)
noncomputable def homNormTruncClass (m : ℕ) (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V)
    (hz : IsTruncHomCycle A m z) :
    tateCohomology A (Int.negSucc (m + 2)) :=
  (eqToHom (show (_root_.tateCohomologyFunctor (-((m : ℤ) + 3))).obj A
        = (_root_.tateCohomologyFunctor (Int.negSucc (m + 2))).obj A by
      have hi : (Int.negSucc (m + 2) : ℤ) = -((m : ℤ) + 3) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [hi])).hom
    ((truncHomHomologyIso A m).hom.hom
      ((forget₂ (ModuleCat.{u} k) Ab).map ((truncHomComplex A).homologyπ (m + 1))
        (homNormCycle A m z hz)))

open scoped Classical in
/-- **Value-function bridge for `reduce`** (`profinite-cup-1-1-1-4-1`), `n = m+2`.
The Tate-model `reduce` of the norm-representative value function `xOfZ A (m+2) z`
coincides with the truncated-Hom-model term identification `truncHomTermLEquiv`
applied to the same norm representative `homNorm z`.  Both sides are the image of
`homNorm z` under the self-duality of the permutation module `negTerm`, expressed
in the two presentations (the coinvariants-tensor duality chain of `reduce`
versus the `diagonalHomEquiv` of `truncHomTermLEquiv`). -/
-- blueprint.tex profinite-cohom:deflation-chain
-- (value-function identity: reduce = truncHomTermLEquiv on homNorm z)
theorem reduce_xOfZ (m : ℕ) (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V) :
    TateCohomology.reduce A (m + 2) (xOfZ A (m + 2) z)
      = truncHomTermLEquiv A (m + 1) (homNorm (negTerm k G (m + 1 + 2)) A z) := by
  set f : negTerm k G (m + 1 + 2) ⟶ A := homNorm (negTerm k G (m + 1 + 2)) A z with hf
  rw [reduce_apply_single_sum, truncHomTermLEquiv_apply]
  refine Finsupp.ext fun y => ?_
  rw [Finsupp.linearEquivFunOnFinite_symm_apply]
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ y
    (fun b => (xOfZ A (m + 2) z : (Fin (m + 2 + 1) → G) → A) (Fin.partialProd b))]
  simp only [Finset.mem_univ, ite_true]
  rw [diagonalHomEquiv_apply, xOfZ_apply]

/-- **The value function `x_z` is a complete-resolution cocycle**
(`profinite-cup-1-1-1-4-1`), `n = m + 2`.  Given the truncated-Hom cycle
condition on `z`, its norm-representative value function `xOfZ A (m+2) z` satisfies
the genuine complete-resolution cocycle condition, hence represents a
`tateNegClass`. -/
-- blueprint.tex profinite-cohom:deflation-chain (truncHom cycle ⇒ complete-resolution cocycle)
theorem isCompleteResolutionCocycle_xOfZ (m : ℕ) [DecidableEq G]
    (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V) (hz : IsTruncHomCycle A m z) :
    TateCohomology.IsCompleteResolutionCocycle A (m + 2) (xOfZ A (m + 2) z) := by
  -- Reduce the cocycle condition to a cycle condition on `reduce`, then transport
  -- it across the value-function bridge into the truncated-Hom model, where it is
  -- exactly `hz` via the differential-compatibility square `truncHomTermIso_comm`.
  rw [← TateCohomology.reduce_d_eq_zero_iff, reduce_xOfZ,
    show (ComplexShape.down ℕ).next (m + 2) = m + 1 from ChainComplex.next_nat_succ (m + 1),
    ← truncHomTermIso_hom_apply, groupHomology.inhomogeneousChains.d_def]
  have hcomm := truncHomTermIso_comm A m
  have happ := congrArg
    (fun φ : truncHomTerm A (m + 1) ⟶ (groupHomology.inhomogeneousChains A).X (m + 1) =>
      φ.hom (homNorm (negTerm k G (m + 1 + 2)) A z)) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ, (isTruncHomCycle_iff A m z).1 hz, map_zero]

/-- **Tate-identification reconciliation** (`profinite-cup-1-1-1-4-1`).  The two
negative-degree Tate/homology identifications used by the two sides of the bridge
agree once the propositionally-equal degree indices `a = b = -(n+1)` are matched
by the object cast.  Both `tateNegIsoHomology` (profinite side, index `a`) and
`tateCohomologyIsoGroupHomology` (Foundations side, index `b`) unfold to the same
natural iso `(TateCohomology.isoGroupHomology _ n _).app A`, so after unifying the
indices the `eqToHom` object cast is the identity and the inverses coincide. -/
private lemma tateNeg_recon (n : ℕ) [NeZero n] {a b : ℤ}
    (ha : a = -(n + 1)) (hb : b = -(n + 1)) (hab : a = b)
    (c : groupHomology A n) :
    (eqToHom (show (_root_.tateCohomologyFunctor a).obj A
          = (_root_.tateCohomologyFunctor b).obj A by rw [hab])).hom
        ((tateNegIsoHomology A a n ha).inv.hom c)
      = (TateCohomology.tateCohomologyIsoGroupHomology A b n hb).inv.hom c := by
  subst hab
  simp only [eqToHom_refl]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **Morphism-level homology transport** (`profinite-cup-1-1-1-4-1`), `n = m + 2`.
Transporting `homologyπ` of `truncHomComplex A` through the homology-duality iso
`truncHomHomologyToHomology A m` is the cycles-level composite of the chain iso
`truncHomComplexIso` with the two `cyclesIsoSc'` presentations, followed by the
`homologyπ` of `inhomogeneousChains A` — naturality of `homologyπ`.  Extracted from
`homNormTruncClass_groupHomology` (rule 6). -/
private lemma homologyπ_truncHomHomologyToHomology (m : ℕ) :
    (truncHomComplex A).homologyπ (m + 1) ≫ (truncHomHomologyToHomology A m).hom
      = (HomologicalComplex.cyclesMap (truncHomComplexIso A).hom (m + 1)
          ≫ ((shiftedInhomogeneousChains A).cyclesIsoSc' (m + 2) (m + 1) m
                (ChainComplex.prev ℕ (m + 1)) (ChainComplex.next_nat_succ m)).hom
          ≫ ShortComplex.cyclesMap (shiftedSc'Iso A m).hom
          ≫ ((groupHomology.inhomogeneousChains A).cyclesIsoSc' (m + 3) (m + 2) (m + 1)
                (ChainComplex.prev ℕ (m + 2)) (ChainComplex.next_nat_succ (m + 1))).inv)
        ≫ (groupHomology.inhomogeneousChains A).homologyπ (m + 2) := by
  rw [truncHomHomologyToHomology, shiftedHomologyIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    ShortComplex.homologyMapIso_hom, HomologicalComplex.homologyFunctor_map]
  -- `erw`: the `rw` form fails (`Did not find an occurrence of the pattern`): the goal's
  -- `homologyπ ≫ homologyMap` sits behind the `homologyFunctor`/`sc'` presentation: its objects
  -- (`homologyFunctor.obj`, `groupHomology`) only match after unfolding those Mathlib defs.
  erw [HomologicalComplex.homologyπ_naturality_assoc]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc]
  rw [ShortComplex.homologyπ_naturality_assoc]
  -- `erw`: same as above for `π_homologyIsoSc'_inv` (`rw` finds no occurrence).
  erw [HomologicalComplex.π_homologyIsoSc'_inv]
  -- Mathlib v4.36: the `simp only` now closes the goal; the former terminal `rfl` is redundant.
  simp only [Category.assoc]

/-- **Homology-class transport** (`profinite-cup-1-1-1-4-1`), `n = m + 2`.
The homology-duality iso `truncHomHomologyToHomology A m`
(`homology (m+1) ≅ groupHomology A (m+2)`) sends the truncated-Hom homology class
of the norm representative `homNorm z` to the group-homology class of the
inhomogeneous cycle `reduceCycle` produced from its value function `xOfZ A (m+2) z`.

This is the geometric core of the bridge: it identifies the two chain models
(`truncHomComplex` via `truncHomComplexIso`/`shiftedHomologyIso` vs. Mathlib's
`inhomogeneousChains` via `reduce`) at the level of homology classes, using the
value-function identity `reduce_xOfZ`. -/
-- blueprint.tex profinite-cohom:deflation-chain (homNorm z class to reduceCycle class)
theorem homNormTruncClass_groupHomology (m : ℕ) [DecidableEq G]
    (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V) (hz : IsTruncHomCycle A m z) :
    (truncHomHomologyToHomology A m).hom.hom
        ((forget₂ (ModuleCat.{u} k) Ab).map ((truncHomComplex A).homologyπ (m + 1))
          (homNormCycle A m z hz))
      = (groupHomology.π A (m + 2)).hom
          (reduceCycle A (m + 2) (xOfZ A (m + 2) z)
            (isCompleteResolutionCocycle_xOfZ A m z hz)) := by
  -- Length (rule 6, ~80 lines): necessary — two independent chases (morphism-level
  -- `hEq1`, element-level `hEq2` through four iso factors).  The morphism-level half is
  -- extracted (`homologyπ_truncHomHomologyToHomology`); the element-level half is
  -- specific to the `homNormCycle` representative, so no further general lemma.  The
  -- construction is fine (`truncHomComplex`, `homNormCycle` are `@[implicit_reducible]`
  -- wrappers); the strategy is direct, not circular.
  classical
  set φ := (truncHomComplexIso A).hom with hφ
  set c := homNormCycle A m z hz with hc
  -- The cycles-level composite carrying the class through the chain models.
  set w : ((truncHomComplex A).cycles (m + 1)) ⟶
      ((groupHomology.inhomogeneousChains A).cycles (m + 2)) :=
    HomologicalComplex.cyclesMap φ (m + 1)
      ≫ ((shiftedInhomogeneousChains A).cyclesIsoSc' (m + 2) (m + 1) m
            (ChainComplex.prev ℕ (m + 1)) (ChainComplex.next_nat_succ m)).hom
      ≫ ShortComplex.cyclesMap (shiftedSc'Iso A m).hom
      ≫ ((groupHomology.inhomogeneousChains A).cyclesIsoSc' (m + 3) (m + 2) (m + 1)
            (ChainComplex.prev ℕ (m + 2)) (ChainComplex.next_nat_succ (m + 1))).inv
    with hw
  -- **Eq1 (morphism level):** transport of `homologyπ` through the composite iso is
  -- `w` followed by `M.homologyπ` — pure naturality of `homologyπ`.
  have hEq1 : (truncHomComplex A).homologyπ (m + 1) ≫ (truncHomHomologyToHomology A m).hom
      = w ≫ (groupHomology.inhomogeneousChains A).homologyπ (m + 2) := by
    rw [hw, hφ]
    exact homologyπ_truncHomHomologyToHomology A m
  -- **Eq2 (element level):** `w c` is the `reduceCycle` cycle. Prove via the mono
  -- `M.iCycles`, computing underlying chains on both sides.
  have hEq2 : w.hom c
      = reduceCycle A (m + 2) (xOfZ A (m + 2) z)
          (isCompleteResolutionCocycle_xOfZ A m z hz) := by
    -- Morphism-level: `M.iCycles ∘ w = K.iCycles ∘ φ.f (m+1) ∘ ψ.τ₂`, peeling the
    -- iso factors through the cycles-inclusion naturality lemmas.
    have hiC : w ≫ (groupHomology.inhomogeneousChains A).iCycles (m + 2)
        = (truncHomComplex A).iCycles (m + 1) ≫ φ.f (m + 1) := by
      rw [hw]
      slice_lhs 4 5 => rw [HomologicalComplex.cyclesIsoSc'_inv_iCycles]
      -- `erw` (both, upstream): `rw` finds no occurrence — Mathlib's
      -- `cyclesIsoSc'_inv_iCycles` leaves `(M.sc' _ _ _).iCycles` composed into the target
      -- `M.X (m+2)` rather than `(M.sc' _ _ _).X₂`, a mismatch only unfolding Mathlib's
      -- `HomologicalComplex.sc'` (`shortComplexFunctor'`) resolves.
      slice_lhs 3 4 => rw [ShortComplex.cyclesMap_i]
      slice_lhs 2 3 => rw [HomologicalComplex.cyclesIsoSc'_hom_iCycles]
      slice_lhs 1 2 => rw [HomologicalComplex.cyclesMap_i]
      -- Mathlib v4.35.0 made `HomologicalComplex.sc'` (`shortComplexFunctor'`) reducible, so
      -- `ShortComplex.cyclesMap_i` now leaves the short-complex iso's middle component
      -- `(shiftedSc'Iso A m).hom.τ₂` trailing.  It is `eqToHom` between the definitionally-equal
      -- objects `(shiftedInhomogeneousChains A).X (m+1)` and `(inhomogeneousChains A).X (m+2)`
      -- (`shiftedInhomogeneousChains_X`), hence the identity; absorb it.
      rw [Category.assoc, show (shiftedSc'Iso A m).hom.τ₂ = 𝟙 _ from rfl, Category.comp_id]
    apply (ModuleCat.mono_iff_injective (groupHomology.iCycles A (m + 2))).1 inferInstance
    rw [iCycles_reduceCycle]
    -- underlying chain of `w c`
    have happ := congrArg (fun ψ : (truncHomComplex A).cycles (m + 1) ⟶
        (groupHomology.inhomogeneousChains A).X (m + 2) => ψ.hom c) hiC
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
    rw [happ]
    -- `K.iCycles c = homNorm z`, `φ.f = truncHomTermIso.hom`.
    rw [hφ, truncHomComplexIso_hom_f, hc]
    -- `K.iCycles (m+1)` of the `cyclesMk` cycle is `homNorm z`.
    rw [show (HomologicalComplex.iCycles (truncHomComplex A) (m + 1)).hom
          (homNormCycle A m z hz) = homNorm (negTerm k G (m + 1 + 2)) A z from
        (truncHomComplex A).i_cyclesMk _ _ _ _]
    rw [truncHomTermIso_hom_apply]
    rw [← reduce_xOfZ]
  -- Assemble: strip the forget₂ to Ab on the LHS class, fold into the composite
  -- `homologyπ ≫ T`, rewrite by `hEq1`, then split off `homologyπ` and apply `hEq2`.
  rw [ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass]
  have e1 : (truncHomHomologyToHomology A m).hom.hom
        (((truncHomComplex A).homologyπ (m + 1)).hom c)
      = ((truncHomComplex A).homologyπ (m + 1)
          ≫ (truncHomHomologyToHomology A m).hom).hom c := by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [e1, hEq1]
  -- `erw` (upstream): after `rw [hEq1]` the `ModuleCat.Hom.hom` application still has the
  -- codomain `groupHomology A (m+2)` (of `truncHomHomologyToHomology`), while the composite
  -- `w ≫ M.homologyπ (m+2)` lands in `(inhomogeneousChains A).homology (m+2)`; matching
  -- `ModuleCat.hom_comp` needs Mathlib's plain `def groupHomology` unfolded. Restating
  -- `hEq1` with `groupHomology.π` only moves that unfolding into its `exact` (fails
  -- `with_implicit`).
  erw [ModuleCat.hom_comp]; rw [LinearMap.comp_apply, hEq2]

/-- **The bridge lemma** (`profinite-cup-1-1-1-4-1`), `n = m + 2 ≥ 2`.  The
`tateNegClass` of the norm-representative value function `x_z` equals the class
`homNormTruncClass` obtained from the truncated-Hom homology model on the same
representative. -/
-- blueprint.tex profinite-cohom:deflation-chain (tateNegClass = truncHom homNorm class, n ≥ 2)
theorem tateNegClass_eq_homNormTruncClass (m : ℕ) [DecidableEq G]
    (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V) (hz : IsTruncHomCycle A m z) :
    groupCohomology.tateNegClass A (m + 2) (xOfZ A (m + 2) z)
        (isCompleteResolutionCocycle_xOfZ A m z hz)
      = homNormTruncClass A m z hz := by
  rw [homNormTruncClass, truncHomHomologyIso_hom]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [homNormTruncClass_groupHomology]
  simp only [groupCohomology.tateNegClass, TateCohomology.tateNegClass]
  exact (tateNeg_recon A (m + 2) (a := -((m : ℤ) + 3)) (b := Int.negSucc (m + 2))
    (by omega) (by omega) (by omega) _).symm

/-! ### The `n = 1` (Tate `-2`) boundary bridge

The `n ≥ 2` right-hand side transports a truncated-Hom *homology* class through
`truncHomHomologyIso`; that route is unavailable at `n = 1` because the boundary
degree-`0` homology of `truncHomComplex A` is `X(1)/im(d 1)`, not `groupHomology A 1`
(the truncation `τ_{≤-2}` discards the boundary differential `X(1) → X(0)`; see the
module note in `HomologyDualityChainIso.lean`).

So the boundary right-hand side is built *directly on chains*: the norm
representative `homNorm (negTerm k G 2) A z` lives in
`truncHomTerm A 0 = Hom_G(negTerm k G 2, A)` and is carried by the degree-wise
duality equivalence `truncHomTermLEquiv A 0` into the genuine chain module
`(inhomogeneousChains A).X 1 = (Fin 1 → G) →₀ A`.  Under the boundary cocycle
hypothesis on `z` (which is exactly the `n = 1` complete-resolution cocycle
condition on `xOfZ A 1 z`, i.e. the kernel condition `d A 0 (⋯) = 0` that the
truncation drops), that chain is a genuine `1`-cycle, so its `groupHomology.π A 1`
class in `H₁(G, A)` transports to `Ĥ⁻²(G, A)` by
`tateCohomologyIsoGroupHomology`.

This is a genuinely different construction from `tateNegClass A 1 (xOfZ A 1 z)`:
the left side reaches `(inhomogeneousChains A).X 1` through the Foundations
`reduce` map (self-duality coinvariants of the *dual-standard* complex), the right
side through the ProfiniteCohomology `truncHomTermLEquiv` (duality of the diagonal
free module).  Their equality is the real content of the bridge and is isolated as
the chain identity `homNormOneChain_eq_reduce` below. -/

open scoped Classical in
/-- **Boundary chain identity** (`profinite-cup-1-1-1-4-1-3`).  The two chain-level
reductions of the `n = 1` norm representative agree in `(inhomogeneousChains A).X 1`:
the truncated-Hom duality equivalence `truncHomTermLEquiv A 0` applied to
`homNorm (negTerm k G 2) A z` equals the Foundations `reduce A 1` map applied to its
value function `xOfZ A 1 z`.

This is the genuine mathematical content of the boundary bridge: it compares the
two independently-defined duality reductions (diagonal-free duality vs.
dual-standard-complex self-duality coinvariants) on the same representative. -/
-- blueprint.tex profinite-cohom:deflation-chain (n=1 boundary: truncHom duality reduction
-- = Foundations reduce on the norm representative)
theorem homNormOneChain_eq_reduce (z : (negTerm k G 2).V →ₗ[k] A.V) :
    truncHomTermLEquiv A 0 (homNorm (negTerm k G 2) A z)
      = TateCohomology.reduce A 1 (xOfZ A 1 z) := by
  -- Mirror of `reduce_xOfZ` at the concrete boundary degree `n = 1`
  -- (`reduce A 1`, `truncHomTermLEquiv A 0`, `xOfZ A 1`).
  symm
  set f : negTerm k G 2 ⟶ A := homNorm (negTerm k G 2) A z with hf
  rw [reduce_apply_single_sum, truncHomTermLEquiv_apply]
  refine Finsupp.ext fun y => ?_
  rw [Finsupp.linearEquivFunOnFinite_symm_apply]
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' Finset.univ y
    (fun b => (xOfZ A 1 z : (Fin 2 → G) → A) (Fin.partialProd b))]
  simp only [Finset.mem_univ, ite_true]
  rw [diagonalHomEquiv_apply, xOfZ_apply]

/-- **The boundary `1`-cycle** (`profinite-cup-1-1-1-4-1-3`).  Under the boundary
cocycle hypothesis on `z`, the truncated-Hom duality reduction of
`homNorm (negTerm k G 2) A z` is a genuine `1`-cycle of the inhomogeneous chain
complex (its `d A 0` boundary vanishes), packaged through `cyclesMk`. -/
-- blueprint.tex profinite-cohom:deflation-chain (n=1 boundary cycle)
noncomputable def homNormOneCycle [DecidableEq G] (z : (negTerm k G 2).V →ₗ[k] A.V)
    (hz : TateCohomology.IsCompleteResolutionCocycle A 1 (xOfZ A 1 z)) :
    groupHomology.cycles A 1 :=
  groupHomology.cyclesMk 1 ((ComplexShape.down ℕ).next 1) rfl
    (truncHomTermLEquiv A 0 (homNorm (negTerm k G 2) A z))
    (by
      rw [homNormOneChain_eq_reduce]
      exact (TateCohomology.reduce_d_eq_zero_iff A 1 (xOfZ A 1 z)).mpr hz)

/-- The underlying chain of `homNormOneCycle` is the truncated-Hom duality
reduction of the norm representative. -/
lemma iCycles_homNormOneCycle [DecidableEq G] (z : (negTerm k G 2).V →ₗ[k] A.V)
    (hz : TateCohomology.IsCompleteResolutionCocycle A 1 (xOfZ A 1 z)) :
    groupHomology.iCycles A 1 (homNormOneCycle A z hz)
      = truncHomTermLEquiv A 0 (homNorm (negTerm k G 2) A z) :=
  groupHomology.iCycles_mk rfl (truncHomTermLEquiv A 0 (homNorm (negTerm k G 2) A z))
    (by
      rw [homNormOneChain_eq_reduce]
      exact (TateCohomology.reduce_d_eq_zero_iff A 1 (xOfZ A 1 z)).mpr hz)

/-- **Boundary right-hand-side class** (`profinite-cup-1-1-1-4-1-3`), `n = 1`.
The `Ĥ⁻²(G, A)` class obtained from the boundary `1`-cycle `homNormOneCycle` (the
truncated-Hom duality reduction of `homNorm (negTerm k G 2) A z`) by taking its
`groupHomology.π A 1` class in `H₁(G, A)` and transporting it back to Tate
cohomology through `tateCohomologyIsoGroupHomology A (Int.negSucc 1) 1`.

This is the boundary analogue of `homNormTruncClass`, phrased on chains rather than
through the truncated-Hom homology iso (which is undefined at the truncation
boundary). -/
-- blueprint.tex profinite-cohom:deflation-chain (RHS at n=1: truncHom duality chain class)
noncomputable def homNormTruncClassOne [DecidableEq G] (z : (negTerm k G 2).V →ₗ[k] A.V)
    (hz : TateCohomology.IsCompleteResolutionCocycle A 1 (xOfZ A 1 z)) :
    tateCohomology A (Int.negSucc 1) :=
  (TateCohomology.tateCohomologyIsoGroupHomology A (Int.negSucc 1) 1
      (by rw [Int.negSucc_eq])).inv.hom
    ((groupHomology.π A 1).hom (homNormOneCycle A z hz))

/-- **The boundary bridge lemma** (`profinite-cup-1-1-1-4-1-3`), `n = 1`
(Tate `-2`).  The `tateNegClass` of the norm-representative value function
`xOfZ A 1 z` equals the boundary right-hand-side class `homNormTruncClassOne` built
from the truncated-Hom duality reduction of the same representative.

The equality of the two Tate classes reduces to the chain identity
`homNormOneChain_eq_reduce`: both classes are built by the *same*
`π`/`tateCohomologyIsoGroupHomology` plumbing applied to `1`-cycles with equal
underlying chains, so equal chains give equal classes. -/
-- blueprint.tex profinite-cohom:deflation-chain (tateNegClass = truncHom duality class, n = 1)
theorem tateNegClass_eq_homNormTruncClassOne [DecidableEq G]
    (z : (negTerm k G 2).V →ₗ[k] A.V)
    (hz : TateCohomology.IsCompleteResolutionCocycle A 1 (xOfZ A 1 z)) :
    groupCohomology.tateNegClass A 1 (xOfZ A 1 z) hz = homNormTruncClassOne A z hz := by
  -- The two `1`-cycles have equal underlying chains, hence are equal (`iCycles`
  -- is mono), so their `π`/`iso.inv` transports agree.
  have hcyc : TateCohomology.reduceCycle A 1 (xOfZ A 1 z) hz = homNormOneCycle A z hz := by
    apply (ModuleCat.mono_iff_injective (groupHomology.iCycles A 1)).mp inferInstance
    rw [TateCohomology.iCycles_reduceCycle, iCycles_homNormOneCycle,
      homNormOneChain_eq_reduce]
  rw [groupCohomology.tateNegClass, TateCohomology.tateNegClass, homNormTruncClassOne, hcyc]

end ContinuousCohomology
