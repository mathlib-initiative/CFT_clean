/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneSurjective

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms


/-!
# Part 9: degree-`(-1)` norm-kernel universal-norm representative of a coherent target thread

This module supplies the degree-`(-1)`/norm-kernel analogue of the sorry-free
degree-`0` covering lemma `exists_layerUniversalNorms_layerNorm_eq`
(`CFT/ClassFormations/UNMapSurjective.lean`).  It is the pure "cover the coherent
target by a universal-norm representative" step and is **about `A''` only** — no
map `j`, no divisibility hypothesis.

Given a coherent degree-`(-1)` target thread `z ∈ tateNegOneLimit A''` and any
open normal `W`, it produces a norm-kernel element `wW ∈ normKer A'' W` such that

* `Submodule.Quotient.mk wW = negOneTargetComp z W` (its class is the target
  component `z_W ∈ Θ⁻¹(G/W,(A'')^W)`), and
* `(wW : (A'')^W) ∈ layerUniversalNorms A'' W` (the value is a per-layer universal
  norm, i.e. an `N_{W/V}`-norm for every `V ⊆ W`), exactly the coherence conjunct
  consumed by the `\UN`-level lift step (`unNormImageMap` / `UNNormImageSurjAt`,
  the degree-`(-1)` analogue of the `hSsurj W` step in
  `relFibreSet_nonempty_unSurjHyp`).

## Route

The whole coherent thread `z` lifts through the degree-`(-1)` presentation:
`tateNegOneDiag_surjective` (`NegOneSurjective.lean`) gives a coherent norm-kernel
family `c ∈ negOneLimit A''` with `tateNegOneDiag A'' c = z`.  Its `W`-component
`c_W = c.val (toDual W)` lands in `normKer A'' W` (`c.2.2`), its class is
`negOneTargetComp z W` (by `tateNegOneDiag_val_apply`), and — because `c` is a
coherent norm family (`layerNormLimit`) — for every `V ≤ W` the transition
`N_{W/V}(c_V) = c_W`, so `c_W ∈ layerUniversalNorms A'' W`.  This is the exact
mirror of the degree-`0` `universalNorms_limit_surjective` + `mem_AddInvLim`
coherence extraction in `exists_layerUniversalNorms_layerNorm_eq`, transported to
the norm-kernel coefficient via the coherent-thread presentation.

Faithful to `cf:tate-les-lc`(i) / `cf:universal-norms-lc`(ii).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A'' : Rep.{u} k G}

omit [TotallyDisconnectedSpace G] in
/-- **Degree-`(-1)` norm-kernel universal-norm representative of a coherent target
thread.**  For a coherent degree-`(-1)` target family `z ∈ tateNegOneLimit A''`
and any open normal `W`, there is a norm-kernel element `wW ∈ normKer A'' W` whose
class is the target component `z_W = negOneTargetComp z W` and whose underlying
value is a per-layer universal norm `wW ∈ \UN_W(A'') = layerUniversalNorms A'' W`.

This is the degree-`(-1)`/norm-kernel analogue of the degree-`0`
`exists_layerUniversalNorms_layerNorm_eq` (`UNMapSurjective.lean`); it covers the
coherent Tate thread rather than a single group-level universal norm, lifting it
through the degree-`(-1)` presentation `tateNegOneDiag` instead of the
whole-group `universalNorms_limit_surjective`.  It is about `A''` only — no `j`,
no divisibility. -/
-- blueprint.tex cf:tate-les-lc(i) / cf:universal-norms-lc(ii)
--   (coherent Θ⁻¹ target covered layerwise by a norm-kernel \UN-representative)
theorem exists_layerUniversalNorms_negOneRep (hlcA'' : IsLevelCompact A'')
    (z : tateNegOneLimit A'') (W : OpenNormalSubgroup G) :
    ∃ wW : normKer A'' W,
      Submodule.Quotient.mk wW = negOneTargetComp z W ∧
      (wW : Rep.quotientToInvariants A'' W.toSubgroup) ∈ layerUniversalNorms A'' W := by
  -- Lift the coherent Tate thread `z` to a coherent norm-kernel thread `c`.
  obtain ⟨c, hc⟩ := tateNegOneDiag_surjective hlcA'' z
  -- The `W`-component of `c`, packaged as a norm-kernel element.
  refine ⟨⟨c.val (OrderDual.toDual W), c.property.2 (OrderDual.toDual W)⟩, ?_, ?_⟩
  · -- class equals the target component `z_W = z.val (toDual W)`
    have hval := congrArg (fun t => t.val (OrderDual.toDual W)) hc
    rw [tateNegOneDiag_val_apply] at hval
    exact hval
  · -- value is a per-layer universal norm: an `N_{W/V}`-norm for every `V ⊆ W`
    rw [mem_layerUniversalNorms]
    rintro ⟨V, hVW⟩
    -- coherence of `c` in `layerNormLimit`: `N_{W/V}(c_V) = c_W`
    have hcoh := ((mem_layerNormLimit A'').mp c.property.1)
      (i := OrderDual.toDual W) (j := OrderDual.toDual V)
      (OrderDual.toDual_le_toDual.mpr hVW)
    exact ⟨c.val (OrderDual.toDual V), hcoh⟩

omit [TotallyDisconnectedSpace G] in
/-- **Coherence-carrying degree-`(-1)` norm-kernel representative.**  Strengthening
of `exists_layerUniversalNorms_negOneRep` that additionally exposes the *whole*
coherent norm-kernel family `c ∈ negOneLimit A''` from which the `W`-component
`wW` is extracted.  Thus `wW = c_W` is not an arbitrary norm-kernel element: it is
the `W`-component of a family satisfying the full cross-layer coherence
`N_{W/V}(c_V) = c_W` for every `V ≤ W` (encoded by `c ∈ negOneLimit A''`, via
`layerNormLimit`/`mem_AddInvLim`), each `c_V ∈ normKer A'' V` (via `c.2.2`).

This cross-layer coherence is exactly the `varprojlim`-exact data the
divisibility/`lim¹` augmentation-coset correction `relNegOneFibre_augClose`
consumes to kill the finite-layer connecting map `δ_W` (which single-layer
divisibility alone cannot kill — see task
`dual-abstract-htate-flexibility-reroute-1-1-2-1-1-2-3-2-2-1-2-1`).  Same route as
`exists_layerUniversalNorms_negOneRep`: lift `z` through `tateNegOneDiag_surjective`
to the coherent family `c`, whose `W`-component is the representative. -/
-- blueprint.tex cf:tate-les-lc(i) / cf:universal-norms-lc(ii)
--   (coherent Θ⁻¹ target: representative EXPOSED WITH its coherent thread `c`)
theorem exists_layerUniversalNorms_negOneRep_coherent (hlcA'' : IsLevelCompact A'')
    (z : tateNegOneLimit A'') (W : OpenNormalSubgroup G) :
    ∃ (c : negOneLimit A'') (wW : normKer A'' W),
      (c : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
            Rep.quotientToInvariants A'' (OrderDual.ofDual U).toSubgroup)
          (OrderDual.toDual W) = (wW : Rep.quotientToInvariants A'' W.toSubgroup) ∧
      Submodule.Quotient.mk wW = negOneTargetComp z W ∧
      (wW : Rep.quotientToInvariants A'' W.toSubgroup) ∈ layerUniversalNorms A'' W := by
  -- Lift the coherent Tate thread `z` to a coherent norm-kernel thread `c`.
  obtain ⟨c, hc⟩ := tateNegOneDiag_surjective hlcA'' z
  -- The `W`-component of `c`, packaged as a norm-kernel element; `c_W = wW` is `rfl`.
  refine ⟨c, ⟨c.val (OrderDual.toDual W), c.property.2 (OrderDual.toDual W)⟩, rfl, ?_, ?_⟩
  · -- class equals the target component `z_W = z.val (toDual W)`
    have hval := congrArg (fun t => t.val (OrderDual.toDual W)) hc
    rw [tateNegOneDiag_val_apply] at hval
    exact hval
  · -- value is a per-layer universal norm: an `N_{W/V}`-norm for every `V ⊆ W`
    rw [mem_layerUniversalNorms]
    rintro ⟨V, hVW⟩
    have hcoh := ((mem_layerNormLimit A'').mp c.property.1)
      (i := OrderDual.toDual W) (j := OrderDual.toDual V)
      (OrderDual.toDual_le_toDual.mpr hVW)
    exact ⟨c.val (OrderDual.toDual V), hcoh⟩

end ClassFieldTheory
