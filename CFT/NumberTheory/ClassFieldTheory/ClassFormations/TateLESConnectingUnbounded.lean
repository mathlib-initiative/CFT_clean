/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESCompositeZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcreteGen

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESConnectingPosGen


/-!
# The unbounded two-sided Tate connecting family, general `k`

`\label{cf:tate-les-lc}`(ii).  This module assembles the three separately-built
pieces of the level-compact Tate connecting map into a *single* family
`tateδUnbounded n : Θⁿ(G,A'') ⟶ Θⁿ⁺¹(G,A')` for **all** `n : ℤ`, under exactly
the hypotheses of `tateLES_twoSided_unbounded` (general `CommRing k`, no
`IsDiscrete A`, no `k := ℤ`):

* `n ≤ -1` — the negative-range boundary map `tateδLES` (`TateLESBoundary.lean`);
* `n = 0`  — the degree-`0` seam `tateδ0Gen` (`TateDeltaZeroConcreteGen.lean`),
  reindexed by `eqToHom` to the ambient `n` / `n + 1`;
* `n ≥ 1`  — the positive map `tateδPosGen` (`TateLESConnectingPosGen.lean`),
  supplied with the (mathematically vacuous) discrete topology on `k` that the
  positive-range machinery lives under.

The positive component `tateδPosGen` is stated under `[TopologicalSpace k]
[DiscreteTopology k]`; as documented in `TateLESConnectingPosGen.lean` this is no
restriction (every ring carries its discrete topology and the Tate objects /
coefficient maps are topology-free).  We therefore wrap it in `tateδPosWrap`,
which fixes `TopologicalSpace k := ⊥` and `DiscreteTopology k := ⟨rfl⟩` once, so
the assembled family and its composite-zero certificates are statements about the
topology-free objects.

## Main results

* `tateδUnbounded` — the piecewise connecting family, genuine data (no `sorry`,
  no `Classical.choice` in the map).
* `tateδUnbounded_neg` — agreement with `tateδLES` for `n ≤ -1`.
* `tateLESMapj_comp_tateδUnbounded` — `hz2`: `Θⁿ(j) ≫ δⁿ = 0` for all `n : ℤ`.
* `tateδUnbounded_comp_tateLESMapι` — `hz3`: `δⁿ ≫ Θⁿ⁺¹(i) = 0` for all `n : ℤ`.

These are exactly the `δ`/`hz2`/`hz3` data the general assembly
`tateLES_twoSided_unbounded` must exhibit.

-- blueprint.tex cf:tate-les-lc (ii) (unbounded two-sided connecting family, general k)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
  (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
  (h : UNSurjHyp A A'' j)
  (hSE : (ShortComplex.mk i j hij).ShortExact)

/-- **Positive-range connecting map, topology-free wrapper** (`n ≥ 1`).  The
positive component `tateδPosGen` lives under `[TopologicalSpace k]
[DiscreteTopology k]`; we fix the discrete topology `⊥` on `k` (mathematically
vacuous — every ring carries it, and the Tate endpoints are topology-free) so the
resulting map is a statement about the topology-free objects. -/
-- blueprint.tex cf:tate-les-lc (ii) (positive connecting map, general k, discrete-topology wrapper)
-- `@[implicit_reducible]`: a transparent wrapper (`tateδPosGen` at the discrete topology `⊥`),
-- so `tateδUnbounded_pos` sees through it at `.implicit` transparency.
@[implicit_reducible]
noncomputable def tateδPosWrap (n : ℤ) (hn : 1 ≤ n) :
    tateProfinite A'' n ⟶ tateProfinite A' (n + 1) := by
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := ⟨rfl⟩
  exact tateδPosGen i j hij hA' hA hA'' hSE n hn

/-- Composite-zero at `Θⁿ(G,A'')` for the positive wrapper: `Θⁿ(j) ≫ δⁿ = 0`. -/
theorem tateLESMapj_comp_tateδPosWrap (n : ℤ) (hn : 1 ≤ n) :
    tateLESMapj A A'' j n ≫ tateδPosWrap i j hij hA' hA hA'' hSE n hn = 0 := by
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  exact tateLESMapj_comp_tateδPosGen i j hij hA' hA hA'' hSE n hn

/-- Composite-zero at `Θⁿ⁺¹(G,A')` for the positive wrapper: `δⁿ ≫ Θⁿ⁺¹(i) = 0`. -/
theorem tateδPosWrap_comp_tateLESMapι (n : ℤ) (hn : 1 ≤ n) :
    tateδPosWrap i j hij hA' hA hA'' hSE n hn ≫ tateLESMapι A' A i (n + 1) = 0 := by
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  exact tateδPosGen_comp_tateLESMapι i j hij hA' hA hA'' hSE n hn

/-- **The unbounded two-sided Tate connecting family** (blueprint
`cf:tate-les-lc`(ii)).  For every `n : ℤ`, a connecting map
`Θⁿ(G,A'') ⟶ Θⁿ⁺¹(G,A')`, assembled by cases:

* `n ≤ -1` — the negative-range boundary `tateδLES`;
* `n = 0`  — the degree-`0` seam `tateδ0Gen`, reindexed by `eqToHom`;
* `n ≥ 1`  — the positive map `tateδPosWrap` (`tateδPosGen` with discrete `k`).

Genuine data: no `sorry` and no `Classical.choice` in the map. -/
-- blueprint.tex cf:tate-les-lc (ii) (unbounded two-sided connecting family, general k)
noncomputable def tateδUnbounded (n : ℤ) :
    tateProfinite A'' n ⟶ tateProfinite A' (n + 1) :=
  if hn : n ≤ -1 then
    tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn
  else if h0 : n = 0 then
    eqToHom (by rw [h0]) ≫
      tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE ≫
      eqToHom (by rw [h0, zero_add])
  else
    tateδPosWrap i j hij hA' hA hA'' hSE n (by omega)

/-- **Agreement (negative range).** For `n ≤ -1`, `tateδUnbounded` is the
negative-range boundary map `tateδLES` of part (i). -/
-- blueprint.tex cf:tate-les-lc (ii) (agreement with the negative-range boundary map)
theorem tateδUnbounded_neg (n : ℤ) (hn : n ≤ -1) :
    tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n
      = tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn := by
  rw [tateδUnbounded, dite_eq_left hn]

/-- **Agreement (positive range).** For `n ≥ 1`, `tateδUnbounded` is the
positive-range connecting map `tateδPosGen` (under the mathematically vacuous
discrete topology `⊥` on `k` that the positive machinery lives under).  Stated
with a term-level `letI` fixing `TopologicalSpace k := ⊥` so the `tateδPosGen`
endpoint typechecks. -/
-- blueprint.tex cf:tate-les-lc (ii) (agreement with the positive-range connecting map)
theorem tateδUnbounded_pos (n : ℤ) (hn : 1 ≤ n) :
    letI : TopologicalSpace k := ⊥
    letI : DiscreteTopology k := ⟨rfl⟩
    tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n
      = tateδPosGen i j hij hA' hA hA'' hSE n hn := by
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  rw [tateδUnbounded, dite_eq_right (by omega), dite_eq_right (by omega)]
  rfl

/-- **Agreement (degree `0`).** `tateδUnbounded … 0` is the degree-`0` seam `tateδ0Gen`
post-composed with the degree cast `Θ¹(G,A') = Θ⁰⁺¹(G,A')`. -/
-- blueprint.tex cf:tate-les-lc (ii) (agreement with the degree-0 seam)
theorem tateδUnbounded_zero :
    tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE 0
      = tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE
        ≫ eqToHom (show tateProfinite A' 1 = tateProfinite A' (0 + 1) by norm_num) := by
  rw [tateδUnbounded, dite_eq_right (by norm_num : ¬ (0 : ℤ) ≤ -1), dite_eq_left rfl]
  simp only [eqToHom_refl, Category.id_comp]

/-- **Agreement (degree `0`), elementwise.** On elements, `tateδUnbounded … 0` *is* the
degree-`0` seam `tateδ0Gen` (the degree cast `Θ¹ = Θ⁰⁺¹` acts as the identity). The API
consumers use instead of unfolding `tateδUnbounded`. -/
-- blueprint.tex cf:tate-les-lc (ii) (agreement with the degree-0 seam, elementwise)
theorem tateδUnbounded_zero_apply (x : ↥(tateProfinite A'' 0)) :
    (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE 0).hom x
      = (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom x := by
  rw [tateδUnbounded_zero, ModuleCat.comp_apply]
  rfl

/-- **hz2: composite-zero at `Θⁿ(G,A'')`** for every `n : ℤ`.
`Θⁿ(G,A) →ʲ Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')` composes to zero, gluing the negative-range
(`tateLESMapj_comp_tateδLES`), degree-`0` seam (`tateLESMapj_comp_tateδ0Gen`) and
positive (`tateLESMapj_comp_tateδPosWrap`) certificates. -/
-- blueprint.tex cf:tate-les-lc (ii) (hz2, `j ≫ δ = 0`, all n, general k)
theorem tateLESMapj_comp_tateδUnbounded (n : ℤ) :
    tateLESMapj A A'' j n
        ≫ tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n = 0 := by
  by_cases hn : n ≤ -1
  · rw [tateδUnbounded_neg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn]
    exact tateLESMapj_comp_tateδLES i j hij hexact hmono hA' hA hA'' hi hj h n hn
  · by_cases h0 : n = 0
    · subst h0
      rw [tateδUnbounded, dite_eq_right hn, dite_eq_left rfl]
      simp only [eqToHom_refl, Category.id_comp]
      exact tateLESMapj_comp_tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE
    · rw [tateδUnbounded, dite_eq_right hn, dite_eq_right h0]
      exact tateLESMapj_comp_tateδPosWrap i j hij hA' hA hA'' hSE n (by omega)

/-- **hz3: composite-zero at `Θⁿ⁺¹(G,A')`** for every `n : ℤ`.
`Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') →ⁱ Θⁿ⁺¹(G,A)` composes to zero, gluing the negative-range
(`tateδLES_comp_tateLESMapι`), degree-`0` seam (`tateδ0Gen_comp_tateLESMapι`) and
positive (`tateδPosWrap_comp_tateLESMapι`) certificates. -/
-- blueprint.tex cf:tate-les-lc (ii) (hz3, `δ ≫ i = 0`, all n, general k)
theorem tateδUnbounded_comp_tateLESMapι (n : ℤ) :
    tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE n
        ≫ tateLESMapι A' A i (n + 1) = 0 := by
  by_cases hn : n ≤ -1
  · rw [tateδUnbounded_neg i j hij hexact hmono hA' hA hA'' hi hj h hSE n hn]
    exact tateδLES_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h n hn
  · by_cases h0 : n = 0
    · subst h0
      rw [tateδUnbounded, dite_eq_right hn, dite_eq_left rfl]
      simp only [eqToHom_refl, Category.id_comp]
      exact tateδ0Gen_comp_tateLESMapι i j hij hexact hmono hA' hA hA'' hi hj h hSE
    · rw [tateδUnbounded, dite_eq_right hn, dite_eq_right h0]
      exact tateδPosWrap_comp_tateLESMapι i j hij hA' hA hA'' hSE n (by omega)

/-! ## UD-free finite-layer / colimit representative of the seam connecting map

The seam (`n = 0`) component of the unbounded connecting family,
`tateδUnbounded … 0 : Θ⁰(G,A'') ⟶ Θ¹(G,A')`, is the UD-free (level-compact,
no *global* trivializing subgroup) analogue of the profinite seam boundary
`tateProfiniteδSeam`.  The `US`-version `tateProfiniteδSeam_peel`
(`CFT/ProfiniteCup/Compat.lean`) descends its seam class to a finite layer
`W ≤ US` in the `tateProfiniteπ … 0 W ≫ tateδ (layerShortExact … W) 0 ≫ (Ĥ¹ ≅ H¹).hom
≫ colimit.ι` shape — but that peel needs a *common* trivializing subgroup `US`
fixing **all three** objects of the SES (through `layerShortExact`), which the
level-compact consumer `S := groupCohomology.dualSC SA C` does not admit (see the header of
`CFT/ProfiniteCup/CompatEvalDeltaDivisibleSeamLC.lean`).

The UD-free replacement below is the element-wise `layerInfl`/`seamLayerClass`
representative of `TateDeltaZeroConcreteGen.lean`.  It does **not** descend to a
single `tateδ (layerShortExact) 0` form, precisely because no layer SES of `S` is
exact at a common finite layer (there is no `U₀` fixing all three objects), so
`seamLayerClass_eq_layerConnecting` — which needs such a `U₀` — is unavailable.
Instead we expose the faithful `layerInfl A' W (seamLayerClass … W m …)`
representative, valid at **any** open normal layer `W ≤ W₀` (the finer layer the
assembly picks to meet a common `W ≤ UT`), obtained from the surjectivity of the
compact-invariants coset map `q₀ = tateZeroFromInvariantsGen A''` and the
choice-independent seam value `seamGlobalVal`. -/

/-- **UD-free finite-layer / colimit representative of the seam connecting map**
(`cf:tate-les-lc`(ii), `n = 0`; blueprint.tex profinite-cohom:tate-les seam
`i = 0`).  The seam component `tateδUnbounded … 0` of the level-compact unbounded
connecting family, evaluated on any class `ahat : Θ⁰(G,A'')`, is represented at a
finite layer.  For every open normal lower bound `W₀`, there are an open normal
layer `W ≤ W₀`, a preimage `m ∈ A` of a `G`-fixed representative of `ahat` with
`m ∈ A^W`, and the `G`-fixedness datum `hfix`, such that

    (tateδUnbounded … 0).hom ahat
      = eqToHom (Θ¹ ≅ Θ^{0+1}) (layerInfl A' W (seamLayerClass … W m hmW hfix)).

This is the UD-free analogue of `tateProfiniteδSeam_peel` — the input the seam
δ-Leibniz assembly needs to read the first-factor seam class off at a common
finite layer `W` — but requiring only the level-compact bundle of the SES (no
trivializing subgroup fixing all three objects, hence no `layerShortExact` and no
`tateδ (layerSES) 0` form; see the section docstring).  The `layerInfl`/
`seamLayerClass` shape is the finite-layer incarnation the assembly consumes via
the `TateDeltaZeroConcreteGen.lean` API. -/
-- blueprint.tex cf:tate-les-lc (ii) (UD-free finite-layer representative of the seam δ⁰, n = 0)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: UD-free L1 peel analogue)
theorem tateδUnbounded_seam_finiteLayer_repr
    (ahat : tateProfinite A'' 0) (W₀ : OpenNormalSubgroup G) :
    ∃ (W : OpenNormalSubgroup G) (_hW : W ≤ W₀) (m : A.V)
      (hmW : m ∈ Representation.invariants (A.ρ.comp (W : Subgroup G).subtype))
      (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
      (m'' : A''.ρ.invariants),
      (m'' : A''.V) = j.hom m ∧
      ahat = tateZeroFromInvariantsGen A'' m'' ∧
      (tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE 0).hom ahat
        = (eqToHom (show tateProfinite A' 1 = tateProfinite A' (0 + 1) from by
              rw [show (0 : ℤ) + 1 = 1 from by norm_num])).hom
            (layerInfl A' W (seamLayerClass i j hexact hmono W m hmW hfix)) := by
  -- Every class in `Θ⁰(G,A'')` has a global (compact-invariants) representative.
  obtain ⟨m'', rfl⟩ := tateZeroFromInvariantsGen_surjective A'' hA'' ahat
  -- Lift the `G`-fixed representative `m''` to `m ∈ A` fixed by some open normal `U`.
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hA.isDiscrete hSE m''.val
  -- Refine to the common layer `W = U ⊓ W₀ ≤ W₀` (still fixes `m`, still lifts `m''`).
  have hmW : m ∈ Representation.invariants
      (A.ρ.comp ((U ⊓ W₀ : OpenNormalSubgroup G) : Subgroup G).subtype) :=
    fun g => hmU ⟨g.val, (inf_le_left : (U ⊓ W₀ : OpenNormalSubgroup G) ≤ U) g.property⟩
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by
    rw [hjm]; exact m''.property g
  refine ⟨U ⊓ W₀, inf_le_right, m, hmW, hfix, m'', hjm.symm, rfl, ?_⟩
  -- The seam component `tateδUnbounded … 0`, recast along `0 + 1 = 1`, is `tateδ0Gen`.
  have hmap : tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE 0 ≫
        eqToHom (show tateProfinite A' (0 + 1) = tateProfinite A' 1 from by
          rw [show (0 : ℤ) + 1 = 1 from by norm_num])
      = tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE := by
    rw [tateδUnbounded, dite_eq_right (by norm_num), dite_eq_left rfl]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  -- The seam value on `q₀ m''` is the choice-independent inflated finite-layer class.
  have hval : (tateδ0Gen i j hij hexact hmono hA' hA hA'' hi hj h hSE).hom
        (tateZeroFromInvariantsGen A'' m'')
      = layerInfl A' (U ⊓ W₀) (seamLayerClass i j hexact hmono (U ⊓ W₀) m hmW hfix) := by
    rw [tateδ0Gen_tateZeroFromInvariantsGen i j hij hexact hmono hA' hA hA'' hi hj h hSE m'',
      seamGlobal_apply,
      seamGlobalVal_eq i j hij hexact hmono hA.isDiscrete hSE m'' (U ⊓ W₀) m hmW hfix hjm]
  -- Transport `hval` across the degree cast `hmap`.
  have happ : (eqToHom (show tateProfinite A' (0 + 1) = tateProfinite A' 1 from by
          rw [show (0 : ℤ) + 1 = 1 from by norm_num])).hom
        ((tateδUnbounded i j hij hexact hmono hA' hA hA'' hi hj h hSE 0).hom
          (tateZeroFromInvariantsGen A'' m''))
      = layerInfl A' (U ⊓ W₀) (seamLayerClass i j hexact hmono (U ⊓ W₀) m hmW hfix) := by
    rw [← hval]
    exact congrArg (fun f : tateProfinite A'' 0 ⟶ tateProfinite A' 1 =>
      f.hom (tateZeroFromInvariantsGen A'' m'')) hmap
  -- Invert the degree cast.
  rw [← happ, ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

end ClassFieldTheory
