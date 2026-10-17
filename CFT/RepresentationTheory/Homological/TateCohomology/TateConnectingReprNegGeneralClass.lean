/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingReprNegGeneral

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupHomologyDelta


/-!
# Class-level Tate connecting-map identity at general negative degree

This module completes the general-negative-degree Tate connecting-map cochain
recipe (parent `profinite-cup-1-1-1-1-3-2-2-1`; blueprint `cup:tate-explicit`
Prop. 2.14 case `p ≤ -2`; `foundations:dim-shift`).

The seam-shifted complete-resolution cochain `x' = negDegSeamPullback hS n x hx`
on `S.X₁` and its cocycle proof
`hx' = negDegSeamPullback_isCocycle hS n x hx` were built in
`TateCohomology.TateConnectingReprNegGeneral`.  Here we prove the class-level
identity that the abstract Tate connecting homomorphism
`TateCohomology.δ hS (Int.negSucc (n+1))` sends the negative-degree Tate class
`tateNegClass S.X₃ (n+1) x hx` to `tateNegClass S.X₁ n x' hx'`.

This is the general-degree analogue of `groupCohomology.tateδ_tateNegOneClass` /
`TateCohomology.tateCohomologyNegOneIso_comp_tateNegSeamBottom`.

## Proof structure

`tateNegClass A m _ hx` is, by definition,
`(tateCohomologyIsoGroupHomology A (Int.negSucc m) m _).inv.hom
  ((groupHomology.π A m).hom (reduceCycle A m _ hx))`.

The comparison-iso intertwining square
`TateCohomology.tateδ_comp_isoGroupHomology`
identifies `TateCohomology.δ hS (Int.negSucc (n+1))`, transported through the
representative isomorphisms `tateCohomologyIsoGroupHomology`, with Mathlib's
ordinary group-homology connecting map `groupHomology.δ hS (n+1) n`.  Applying
that square to `tateNegClass S.X₃ (n+1) x hx` reduces the whole identity, after
transport through the (invertible) target comparison iso, to the
**homology-level** statement that `groupHomology.δ` sends the class of
`reduceCycle S.X₃ (n+1) x hx` to the class of `reduceCycle S.X₁ n x' hx'`
(`groupHomologyδ_π_reduceCycle`), which is the honest snake/dimension-shift
computation and is discharged in the child task
`profinite-cup-1-1-1-1-3-2-2-1-3-1`.

blueprint.tex `cup:tate-explicit` (Prop. 2.14, case `p ≤ -2`);
`foundations:dim-shift`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

open Rep

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binder [Fintype G]->[Finite G];
-- the enumeration required by the Tate APIs is supplied locally via
-- Fintype.ofFinite (proof-irrelevance defeq).

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

variable {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℕ)
  (x : Rep.EquivariantValueFun S.X₃ (Fin (n + 2) → G))

include hS

/-- **Homology-level connecting map on the explicit cycle** (blueprint.tex
`foundations:dim-shift`).  Mathlib's ordinary group-homology connecting map
`groupHomology.δ hS (n+1) n` sends the homology class of the explicit cycle
`reduceCycle S.X₃ (n+1) x hx` (the value-function model of the
degree-`(n+1)` representative `x`) to the homology class of the seam-shifted
cycle `reduceCycle S.X₁ n x' hx'`, where `x' = negDegSeamPullback hS n x hx` is
the seam-shifted complete-resolution cochain on `S.X₁`.

This is the honest snake/dimension-shift computation underlying the class-level
Tate identity `tateδ_tateNegClass`: it is the general-degree analogue of
`TateCohomology.tateδ_negTwo_bridge` (the `n = 1` case), phrased directly
against the complete-resolution value-function model.  Proved via Mathlib's
`ShortComplex.ShortExact.δ_eq`, with the seam lift `negDegSeamLift`, the seam
differential `negDegSeamDiff` and the pull-back `negDegSeamPullback` providing
the section-lift / boundary / preimage data of the snake chase. -/
theorem groupHomologyδ_π_reduceCycle
    (hx : IsCompleteResolutionCocycle S.X₃ (n + 1) x) :
    (groupHomology.δ hS (n + 1) n rfl).hom
        ((groupHomology.π S.X₃ (n + 1)).hom (reduceCycle S.X₃ (n + 1) x hx))
      = (groupHomology.π S.X₁ n).hom
          (reduceCycle S.X₁ n (negDegSeamPullback hS n x hx)
            (negDegSeamPullback_isCocycle hS n x hx)) := by
  classical
  have : Mono S.f := hS.mono_f
  -- `(down ℕ).next (n+1) = n`, matching the snake indices with the chain-map lemmas.
  have hnext : (ComplexShape.down ℕ).next (n + 1) = n :=
    ComplexShape.next_eq' (ComplexShape.down ℕ) rfl
  -- The equivariant `S.g`-section lift of the representative, as a value function on `S.X₂`.
  set xLift : Rep.EquivariantValueFun S.X₂ (Fin (n + 2) → G) :=
    ⟨negDegSeamLift hS n x, (mem_equivariantValueFun _ _).2 fun g τ =>
      negDegSeamLift_equivariant hS n x g τ⟩ with hxLift
  -- Source chain `z = reduce x` is a cycle (its inhomogeneous differential vanishes).
  have hz : (groupHomology.inhomogeneousChains S.X₃).d (n + 1) n (reduce S.X₃ (n + 1) x) = 0 := by
    have h := (reduce_d_eq_zero_iff S.X₃ (n + 1) x).mpr hx
    rwa [hnext] at h
  -- The lift covers the representative: `S.g ∘ xLift = x` as value functions.
  have hg_lift : Rep.mapValueFun S.g xLift = x := by
    refine Subtype.ext (funext fun τ => ?_)
    rw [mapValueFun_coe]
    exact negDegSeamLift_g hS n x τ
  -- `hy`: the chains map along `S.g` sends the lift chain to the source cycle chain.
  have hy : (groupHomology.chainsMap (MonoidHom.id G) S.g).f (n + 1)
        (reduce S.X₂ (n + 1) xLift) = reduce S.X₃ (n + 1) x := by
    have hcm := LinearMap.congr_fun
      (groupHomology.chainsMap_id_f_hom_eq_mapRange (n + 1) S.g) (reduce S.X₂ (n + 1) xLift)
    rw [show (groupHomology.chainsMap (MonoidHom.id G) S.g).f (n + 1) (reduce S.X₂ (n + 1) xLift)
          = ((groupHomology.chainsMap (MonoidHom.id G) S.g).f (n + 1)).hom
              (reduce S.X₂ (n + 1) xLift) from rfl]
    rw [hcm, ← reduce_mapValueFun, hg_lift]
  -- Value-level seam identity: `S.f ∘ x' = ` the incoming dual differential of `xLift`.
  have hval : Rep.mapValueFun S.f (negDegSeamPullback hS n x hx)
      = dualStandardComplexValueEquiv S.X₂ n
          ((dualStandardComplex k G).d n (n + 1) ≫
            (dualStandardComplexValueEquiv S.X₂ (n + 1)).symm xLift) := by
    refine Subtype.ext (funext fun c => ?_)
    rw [mapValueFun_coe, dualStandardComplexValueEquiv_d_apply, negDegSeamPullback_spec,
      negDegSeamDiff]
  -- The inhomogeneous differential of the lift chain, via the `reduce` chain-map lemma.
  have hd := reduce_chainMap S.X₂ (n + 1) xLift
  rw [hnext] at hd
  -- `hx_f`: `S.f ∘ x'` (as a chain) is the differential of the lift chain.
  have hx_f : Finsupp.mapRange.linearMap S.f.hom.toLinearMap
        (reduce S.X₁ n (negDegSeamPullback hS n x hx))
      = (groupHomology.inhomogeneousChains S.X₂).d (n + 1) n (reduce S.X₂ (n + 1) xLift) := by
    rw [← reduce_mapValueFun, hval, hd]
  -- Mathlib's snake / connecting-map formula on these explicit representatives.
  have hδ := groupHomology.δ_apply hS (i := n + 1) (j := n) rfl
    (reduce S.X₃ (n + 1) x) hz (reduce S.X₂ (n + 1) xLift) hy
    (reduce S.X₁ n (negDegSeamPullback hS n x hx)) hx_f
  -- Identify the ad-hoc `cyclesMk` representatives with the explicit `reduceCycle` cycles.
  have hsrc : reduceCycle S.X₃ (n + 1) x hx
      = groupHomology.cyclesMk (n + 1) n (by simp)
          (reduce S.X₃ (n + 1) x) (by simpa using hz) := by
    apply (ModuleCat.mono_iff_injective (groupHomology.iCycles S.X₃ (n + 1))).1 inferInstance
    rw [iCycles_reduceCycle, groupHomology.iCycles_mk]
  have htgt : reduceCycle S.X₁ n (negDegSeamPullback hS n x hx)
        (negDegSeamPullback_isCocycle hS n x hx)
      = groupHomology.cyclesMkOfCompEqD hS hx_f := by
    apply (ModuleCat.mono_iff_injective (groupHomology.iCycles S.X₁ n)).1 inferInstance
    rw [iCycles_reduceCycle, groupHomology.iCycles_mk]
  rw [hsrc, htgt]
  exact hδ

attribute [local instance] Fintype.ofFinite in
/-- **Class-level Tate connecting-map identity at general negative degree**
(blueprint.tex `cup:tate-explicit` Prop. 2.14 case `p ≤ -2`;
`foundations:dim-shift`).  The abstract Tate connecting homomorphism
`TateCohomology.δ hS (Int.negSucc (n+1))` sends the negative-degree Tate class of the
complete-resolution cocycle `x` on `S.X₃` to the negative-degree Tate class of
the seam-shifted cochain `x' = negDegSeamPullback hS n x hx` on `S.X₁`.

This completes the general-degree analogue of `groupCohomology.tateδ_tateNegOneClass` /
`TateCohomology.tateCohomologyNegOneIso_comp_tateNegSeamBottom` and is the
recipe consumed by `groupCohomology.tateδ_shiftDown_tateNegClass`. -/
theorem tateδ_tateNegClass [NeZero n]
    (hx : IsCompleteResolutionCocycle S.X₃ (n + 1) x) :
    (TateCohomology.δ hS (Int.negSucc (n + 1))).hom (tateNegClass S.X₃ (n + 1) x hx)
      = tateNegClass S.X₁ n (negDegSeamPullback hS n x hx)
          (negDegSeamPullback_isCocycle hS n x hx) := by
  have hi : (Int.negSucc (n + 1) : ℤ) = -((n : ℤ) + 2) := by
    rw [Int.negSucc_eq]; push_cast; ring
  -- the comparison-iso intertwining square, at `i = Int.negSucc (n+1) = -(n+2)`
  have hsq := tateδ_comp_isoGroupHomology hS n (Int.negSucc (n + 1)) hi
  -- the two representative isomorphisms appearing in the square
  set e₃ := tateCohomologyIsoGroupHomology S.X₃ (Int.negSucc (n + 1)) (n + 1)
    (by rw [hi]; push_cast; ring) with he₃
  set e₁ := tateCohomologyIsoGroupHomology S.X₁ (Int.negSucc (n + 1) + 1) n
    (by rw [hi]; ring) with he₁
  -- apply the square to the source class `tateNegClass S.X₃ (n+1) x hx`
  have happ := congrArg
    (fun m : (tateCohomology S.X₃ (Int.negSucc (n + 1))) ⟶ (groupHomology S.X₁ n) =>
      m.hom (tateNegClass S.X₃ (n + 1) x hx)) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- source column: `e₃.hom (tateNegClass S.X₃ (n+1) x hx) = π (reduceCycle …)`
  have hsrc : e₃.hom.hom (tateNegClass S.X₃ (n + 1) x hx)
      = (groupHomology.π S.X₃ (n + 1)).hom (reduceCycle S.X₃ (n + 1) x hx) := by
    change e₃.hom.hom (e₃.inv.hom ((groupHomology.π S.X₃ (n + 1)).hom
        (reduceCycle S.X₃ (n + 1) x hx))) = _
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  rw [hsrc, groupHomologyδ_π_reduceCycle hS n x hx] at happ
  -- target column: `e₁.hom (tateNegClass S.X₁ n x' hx') = π (reduceCycle …)`
  have htgt : e₁.hom.hom
        (tateNegClass S.X₁ n (negDegSeamPullback hS n x hx)
          (negDegSeamPullback_isCocycle hS n x hx))
      = (groupHomology.π S.X₁ n).hom
          (reduceCycle S.X₁ n (negDegSeamPullback hS n x hx)
            (negDegSeamPullback_isCocycle hS n x hx)) := by
    change e₁.hom.hom (e₁.inv.hom ((groupHomology.π S.X₁ n).hom
        (reduceCycle S.X₁ n (negDegSeamPullback hS n x hx)
          (negDegSeamPullback_isCocycle hS n x hx)))) = _
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  -- now `happ : π (reduceCycle X₁) = e₁.hom (TateCohomology.δ … (tateNegClass X₃))`; rewrite the
  -- LHS through `htgt` and cancel the iso `e₁`.
  rw [← htgt] at happ
  -- `happ : e₁.hom (tateNegClass X₁) = e₁.hom (TateCohomology.δ … (tateNegClass X₃))`; cancel `e₁`.
  set w := (TateCohomology.δ hS (Int.negSucc (n + 1))).hom (tateNegClass S.X₃ (n + 1) x hx) with hw
  set y := tateNegClass S.X₁ n (negDegSeamPullback hS n x hx)
    (negDegSeamPullback_isCocycle hS n x hx) with hy
  have hcancel : ∀ z, e₁.inv.hom (e₁.hom.hom z) = z := by
    intro z
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  have := congrArg e₁.inv.hom happ
  rw [hcancel, hcancel] at this
  exact this.symm

/-! ### Section-FREE (canonical-single) analogues for `shiftDownShortComplex A`

The route-(i) reformulation of the negative-degree seam descent
(`tasks/sources/PP-ROUTE-CANONICAL-DECISION.md`, `FACESUM-REFUTATION.md`) feeds
the PP cocycle the section-FREE canonical seam pullback
`negDegSeamPullbackCanon` (built in `TateConnectingReprNegGeneral`, section
`NegDegSeamCanon`) instead of the arbitrary-section `negDegSeamPullback`.  To
reconcile the canonical descent output with the blueprint-faithful cup-formula
RHS (which is phrased with the arbitrary-section pullback), we prove here the
canonical analogues of `groupHomologyδ_π_reduceCycle` and `tateδ_tateNegClass`,
specialised to the only complex where the canonical family lives,
`shiftDownShortComplex A`.  Both canonical classes equal the same
section-independent `TateCohomology.δ …`, giving the bridge equality downstream. -/

section NegDegSeamCanonClass

omit hS in
/-- **Section-FREE homology-level connecting map on the explicit cycle**
(blueprint.tex `foundations:dim-shift`; `cup:tate-explicit` Prop. 2.14 case
`p ≤ -2`; route-(i) decision `PP-ROUTE-CANONICAL-DECISION.md`,
`FACESUM-REFUTATION.md`).  The canonical (section-FREE) analogue of
`groupHomologyδ_π_reduceCycle`, specialised to `shiftDownShortComplex A`
(`S.X₃ = A`, `S.g = normHom A`, `S.X₁ = shiftDown A`): Mathlib's ordinary
group-homology connecting map sends the class of `reduceCycle A (n+1) x hx` to
the class of the *canonical* seam-shifted cycle
`reduceCycle (shiftDown A) n (negDegSeamPullbackCanon A n x hx) …`.  Mirror of
`groupHomologyδ_π_reduceCycle` with `negDegSeamLift → negDegSeamLiftCanon`,
`negDegSeamDiff → negDegSeamDiffCanon`,
`negDegSeamPullback → negDegSeamPullbackCanon` (the lift covers `x` via
`normHom_negDegSeamLiftCanon`, and the seam value via
`negDegSeamPullbackCanon_spec`). -/
theorem groupHomologyδ_π_reduceCycle_canon (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 2) → G))
    (hx : IsCompleteResolutionCocycle A (n + 1) x) :
    (groupHomology.δ (shiftDownShortComplex_shortExact A) (n + 1) n rfl).hom
        ((groupHomology.π (shiftDownShortComplex A).X₃ (n + 1)).hom
          (reduceCycle (shiftDownShortComplex A).X₃ (n + 1) x hx))
      = (groupHomology.π (shiftDownShortComplex A).X₁ n).hom
          (reduceCycle (shiftDownShortComplex A).X₁ n
            (negDegSeamPullbackCanon A n x hx)
            (negDegSeamPullbackCanon_isCocycle A n x hx)) := by
  classical
  have : Mono (shiftDownShortComplex A).f := (shiftDownShortComplex_shortExact A).mono_f
  have hnext : (ComplexShape.down ℕ).next (n + 1) = n :=
    ComplexShape.next_eq' (ComplexShape.down ℕ) rfl
  set xLift : Rep.EquivariantValueFun (shiftDownShortComplex A).X₂ (Fin (n + 2) → G) :=
    ⟨negDegSeamLiftCanon A n x, (mem_equivariantValueFun _ _).2 fun g τ =>
      negDegSeamLiftCanon_equivariant A n x g τ⟩
    with hxLift
  have hz : (groupHomology.inhomogeneousChains (shiftDownShortComplex A).X₃).d (n + 1) n
      (reduce (shiftDownShortComplex A).X₃ (n + 1) x) = 0 := by
    have h := (reduce_d_eq_zero_iff (shiftDownShortComplex A).X₃ (n + 1) x).mpr hx
    rwa [hnext] at h
  have hg_lift : Rep.mapValueFun (shiftDownShortComplex A).g xLift = x := by
    refine Subtype.ext (funext fun τ => ?_)
    rw [mapValueFun_coe]
    exact normHom_negDegSeamLiftCanon A n x τ
  have hy : (groupHomology.chainsMap (MonoidHom.id G) (shiftDownShortComplex A).g).f (n + 1)
        (reduce (shiftDownShortComplex A).X₂ (n + 1) xLift)
        = reduce (shiftDownShortComplex A).X₃ (n + 1) x := by
    have hcm := LinearMap.congr_fun
      (groupHomology.chainsMap_id_f_hom_eq_mapRange (n + 1) (shiftDownShortComplex A).g)
      (reduce (shiftDownShortComplex A).X₂ (n + 1) xLift)
    rw [← reduce_mapValueFun, hg_lift] at hcm
    exact hcm
  have hval : Rep.mapValueFun (shiftDownShortComplex A).f (negDegSeamPullbackCanon A n x hx)
      = dualStandardComplexValueEquiv (shiftDownShortComplex A).X₂ n
          ((dualStandardComplex k G).d n (n + 1) ≫
            (dualStandardComplexValueEquiv (shiftDownShortComplex A).X₂ (n + 1)).symm xLift) := by
    refine Subtype.ext (funext fun c => ?_)
    rw [mapValueFun_coe, dualStandardComplexValueEquiv_d_apply, negDegSeamPullbackCanon_spec,
      negDegSeamDiffCanon]
  have hd := reduce_chainMap (shiftDownShortComplex A).X₂ (n + 1) xLift
  rw [hnext] at hd
  have hx_f : Finsupp.mapRange.linearMap (shiftDownShortComplex A).f.hom.toLinearMap
        (reduce (shiftDownShortComplex A).X₁ n (negDegSeamPullbackCanon A n x hx))
      = (groupHomology.inhomogeneousChains (shiftDownShortComplex A).X₂).d (n + 1) n
          (reduce (shiftDownShortComplex A).X₂ (n + 1) xLift) := by
    rw [← reduce_mapValueFun, hval, hd]
  have hδ := groupHomology.δ_apply (shiftDownShortComplex_shortExact A) (i := n + 1) (j := n) rfl
    (reduce (shiftDownShortComplex A).X₃ (n + 1) x) hz
    (reduce (shiftDownShortComplex A).X₂ (n + 1) xLift) hy
    (reduce (shiftDownShortComplex A).X₁ n (negDegSeamPullbackCanon A n x hx)) hx_f
  have hsrc : reduceCycle (shiftDownShortComplex A).X₃ (n + 1) x hx
      = groupHomology.cyclesMk (n + 1) n (by simp)
          (reduce (shiftDownShortComplex A).X₃ (n + 1) x) (by simpa using hz) := by
    apply (ModuleCat.mono_iff_injective
      (groupHomology.iCycles (shiftDownShortComplex A).X₃ (n + 1))).1 inferInstance
    rw [iCycles_reduceCycle, groupHomology.iCycles_mk]
  have htgt : reduceCycle (shiftDownShortComplex A).X₁ n (negDegSeamPullbackCanon A n x hx)
        (negDegSeamPullbackCanon_isCocycle A n x hx)
      = groupHomology.cyclesMkOfCompEqD (shiftDownShortComplex_shortExact A) hx_f := by
    apply (ModuleCat.mono_iff_injective
      (groupHomology.iCycles (shiftDownShortComplex A).X₁ n)).1 inferInstance
    rw [iCycles_reduceCycle, groupHomology.iCycles_mk]
  rw [hsrc, htgt]
  exact hδ

set_option backward.isDefEq.respectTransparency false in
omit hS in
attribute [local instance] Fintype.ofFinite in
/-- **Section-FREE class-level Tate connecting-map identity at general negative
degree** (blueprint.tex `cup:tate-explicit` Prop. 2.14 case `p ≤ -2`;
`foundations:dim-shift`; route-(i) decision `PP-ROUTE-CANONICAL-DECISION.md`,
`FACESUM-REFUTATION.md`).  The canonical (section-FREE) analogue of
`tateδ_tateNegClass`, specialised to `shiftDownShortComplex A`: the abstract
Tate connecting homomorphism `TateCohomology.δ … (Int.negSucc (n+1))` sends the
negative-degree Tate class of `x` on `A` to the Tate class of the *canonical*
seam-shifted cochain `negDegSeamPullbackCanon A n x hx` on `shiftDown A`.  Mirror
of `tateδ_tateNegClass` using the canonical snake `groupHomologyδ_π_reduceCycle_canon`. -/
theorem tateδ_tateNegClass_canon (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 2) → G))
    (hx : IsCompleteResolutionCocycle A (n + 1) x) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact A) (Int.negSucc (n + 1))).hom
        (tateNegClass A (n + 1) x hx)
      = tateNegClass (shiftDownShortComplex A).X₁ n (negDegSeamPullbackCanon A n x hx)
          (negDegSeamPullbackCanon_isCocycle A n x hx) := by
  have hi : (Int.negSucc (n + 1) : ℤ) = -((n : ℤ) + 2) := by
    rw [Int.negSucc_eq]; push_cast; ring
  have hsq := tateδ_comp_isoGroupHomology (shiftDownShortComplex_shortExact A) n
    (Int.negSucc (n + 1)) hi
  set e₃ := tateCohomologyIsoGroupHomology (shiftDownShortComplex A).X₃ (Int.negSucc (n + 1))
    (n + 1) (by rw [hi]; push_cast; ring) with he₃
  set e₁ := tateCohomologyIsoGroupHomology (shiftDownShortComplex A).X₁ (Int.negSucc (n + 1) + 1) n
    (by rw [hi]; ring) with he₁
  have happ := congrArg
    (fun m : (tateCohomology (shiftDownShortComplex A).X₃ (Int.negSucc (n + 1))) ⟶
        (groupHomology (shiftDownShortComplex A).X₁ n) =>
      m.hom (tateNegClass A (n + 1) x hx)) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  have hsrc : e₃.hom.hom (tateNegClass A (n + 1) x hx)
      = (groupHomology.π (shiftDownShortComplex A).X₃ (n + 1)).hom
          (reduceCycle (shiftDownShortComplex A).X₃ (n + 1) x hx) := by
    change e₃.hom.hom (e₃.inv.hom ((groupHomology.π (shiftDownShortComplex A).X₃ (n + 1)).hom
        (reduceCycle (shiftDownShortComplex A).X₃ (n + 1) x hx))) = _
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  rw [hsrc, groupHomologyδ_π_reduceCycle_canon A n x hx] at happ
  have htgt : e₁.hom.hom
        (tateNegClass (shiftDownShortComplex A).X₁ n (negDegSeamPullbackCanon A n x hx)
          (negDegSeamPullbackCanon_isCocycle A n x hx))
      = (groupHomology.π (shiftDownShortComplex A).X₁ n).hom
          (reduceCycle (shiftDownShortComplex A).X₁ n (negDegSeamPullbackCanon A n x hx)
            (negDegSeamPullbackCanon_isCocycle A n x hx)) := by
    change e₁.hom.hom (e₁.inv.hom ((groupHomology.π (shiftDownShortComplex A).X₁ n).hom
        (reduceCycle (shiftDownShortComplex A).X₁ n (negDegSeamPullbackCanon A n x hx)
          (negDegSeamPullbackCanon_isCocycle A n x hx)))) = _
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  rw [← htgt] at happ
  set w := (TateCohomology.δ (shiftDownShortComplex_shortExact A) (Int.negSucc (n + 1))).hom
    (tateNegClass A (n + 1) x hx) with hw
  set y := tateNegClass (shiftDownShortComplex A).X₁ n (negDegSeamPullbackCanon A n x hx)
    (negDegSeamPullbackCanon_isCocycle A n x hx) with hy
  have hcancel : ∀ z, e₁.inv.hom (e₁.hom.hom z) = z := by
    intro z
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  have := congrArg e₁.inv.hom happ
  rw [hcancel, hcancel] at this
  exact this.symm

end NegDegSeamCanonClass

end TateCohomology
