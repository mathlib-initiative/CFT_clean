/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerShortExactLC

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight


/-!
# Cofinal invariants-layer fixed-point SES producer for the contravariant dual

`\label{cf:tate-les-lc}`(ii) / `\label{cf:tate-les-lc-surj}`.  This module packages
the UD-free finite-layer fixed-point short-exactness producer
`ClassFieldTheory.layerShortExactLC` (`LayerShortExactLC.lean`) for the
**contravariant dual short complex**

  `S := groupCohomology.dualSC SA C : 0 → Hom(A″,C) → Hom(A,C) → Hom(A′,C) → 0`

of a short exact sequence `SA : 0 → A′ → A → A″ → 0` with a level-compact
coefficient module `C`.  It is the sole missing input for the seam assembly
`profiniteCup_delta_both_seamLC` (`dual-5-3-1-1-6-1-1-2`): that assembly threads,
at a suitably fine open normal `W`, the finite-layer fixed-point short-exactness

  `hSWe : ((groupCohomology.dualSC SA C).map (Rep.quotientToInvariantsFunctor W)).ShortExact`

into both `seamLayerClass_eq_layerConnectingLC` (seam class → `δ hSWe 0 1`) and
`profiniteLayerCup_delta_both_seam_pos_ses` (`tateδ hSWe 0`).

## The `H¹`-vanishing input is genuinely EXTRA (not derivable): negative result

After the design correction `dual-5-3-1-1-6-1-1-2-1-1-2` (established, merged),
`layerShortExactLC` requires an **explicit** cofinal *continuous* `H¹`-vanishing
datum

  `hH1 : ∀ W₀, ∃ W ≤ W₀, IsZero ((continuousCohomology ℤ ↥W 1).obj
            (discreteModel (Rep.res W.subtype S.X₁)))`

(re-spelled from abstract `groupCohomology` to CONTINUOUS cohomology by task
`dual-5-3-1-1-6-1-1-2-contepi`: `↥W` is infinite for infinite `G`, and the
abstract vanishing there is strictly stronger and generally false; the honest
obstruction is continuous `H¹_cont`)

because "invariants-layer epi from level-compact + `UNSurjHyp` alone" was refuted:
`(·)^W` is only left exact, and surjectivity of the invariants-layer map
`X₂^W → X₃^W` is *exactly* the vanishing of the connecting map into
`H¹(W, res X₁)` — a datum `UNSurjHyp` (surjectivity of the `\UN` column only) does
**not** supply.

For the dual, `S.X₁ = (groupCohomology.dualSC SA C).X₁ = (ihom SA.X₃).obj C = Hom(A″,C)`
(`dualSC_X₁`, `A″ = SA.X₃`).  This cofinal `H¹(W, res Hom(A″,C)) = 0` datum is
**NOT derivable** from the free-resolution + level-compactness + universal-norm
divisibility hypotheses threaded by
`profiniteCup_compat_evalDelta_divisibleSeamLC`.  Explicit refutation model:

* Take `A″ = SA.X₃ = ℤ` (trivial action) and the coefficient `C = ℝ/ℤ` (trivial
  action).  Then `C` is level-compact (compact Hausdorff layers) and
  `LayerUniversalNormsDivisible` (`ℝ/ℤ` is divisible, so every universal-norm
  submodule `\UN_U(ℝ/ℤ)` is divisible), i.e. it satisfies exactly the standing
  `hClc` + `hDiv` hypotheses of the consumer.
* Yet `Hom(A″,C) = Hom_ℤ(ℤ, ℝ/ℤ) = ℝ/ℤ` with trivial `G`-action, and for every
  open normal `W ⊆ G` the abstract group cohomology
  `H¹(W, ℝ/ℤ) = Hom(W, ℝ/ℤ) ≠ 0` (an infinite profinite `W` has nonzero abstract
  characters).  So cofinal `H¹(W, res Hom(A″,C)) = 0` **fails** for this model.

This matches the blueprint precisely: the level-compact surjectivity of
`cf:tate-les-lc`(ii) "is carried as an explicit assumption; it is *not* derived
from right-exactness of `U`-invariants, which fails" (`cf:tate-les-lc-surj`).  In
the duality application the blueprint discharges surjectivity on the `\UN` column
via `\UN_U(C)`-divisibility (`Ext¹_ℤ(A″, \UN_U C) = 0`), which is a *different*
sequence from the full invariants layer `0 → X₁^W → X₂^W → X₃^W → 0` that child 1
(`tateδUnbounded_seam_finiteLayer_repr`) baked the seam representation into.

## Consequence (faithful fix per `cf:tate-les-lc-surj`)

Because the datum is genuinely extra and the seam representation is committed to
the invariants layer, the honest fix is to **carry the cofinal `H¹`-vanishing
datum as an explicit hypothesis** and feed `layerShortExactLC`.  The producer here
does exactly that; it is sorry-free.  The consumer chain
(`profiniteCup_delta_both_seamLC` and `profiniteCup_compat_evalDelta_divisibleSeamLC`)
must gain the same minimal explicit input to instantiate this producer — that
signature addition is the assembly's coordination step (`dual-5-3-1-1-6-1-1-2`),
which is already `depends_on` this task.

-- blueprint.tex cf:tate-les-lc (ii) / cf:tate-les-lc-surj (dual cofinal layer SES producer)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation
open ContinuousCohomology ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Cofinal invariants-layer fixed-point short-exactness for the contravariant
dual `groupCohomology.dualSC SA C`.**

For a short exact sequence `SA : 0 → A′ → A → A″ → 0` and a coefficient module `C`
whose contravariant dual short complex `S := groupCohomology.dualSC SA C` is short exact
(`hSD`, the concrete content of `Ext¹_ℤ(A″,C)=0`), with the level-compact bundle
of `S` (level-compactness `hLCd₁/₂/₃`, continuous fixed maps `hcfd`/`hcgd`,
`\UN`-surjectivity `hUNd`) and the **explicit** cofinal `H¹(W, res S.X₁)`-vanishing
datum `hH1` (necessary and blueprint-sanctioned; see the module docstring's
negative result — this is *not* derivable from level-compactness + divisibility),
for any open normal lower bound `W₀` there is an open normal `W ≤ W₀` at which the
fixed-point layer short complex `S.map (Rep.quotientToInvariantsFunctor W)` is
short exact.

This is the exact `hSWe`-producing shape the seam assembly `dual-5-3-1-1-6-1-1-2`
consumes.  It is a thin dual-specialization of `layerShortExactLC`; all content of
the epi is carried by `hH1` (via `epi_invariantsMidMap_of_h1_isZero`), the
`mono_f`/exactness being the general left-exactness of `(·)^W`. -/
-- blueprint.tex cf:tate-les-lc(ii)/cf:tate-les-lc-surj (dual invariants-layer SES; explicit H¹)
theorem exists_dualLayerShortExact [TopologicalSpace k] [DiscreteTopology k]
    (SA : ShortComplex (Rep.{u} k G)) (C : Rep.{u} k G)
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hLCd₁ : IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hUNd : UNSurjHyp (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
      (groupCohomology.dualSC SA C).g)
    (hH1 : ∀ W₀ : OpenNormalSubgroup G, ∃ W : OpenNormalSubgroup G,
        (W : Subgroup G) ≤ (W₀ : Subgroup G) ∧
        IsZero (continuousCohomology 1
          (discreteModel (Rep.res (W : Subgroup G).subtype (groupCohomology.dualSC SA C).X₁))))
    (W₀ : OpenNormalSubgroup G) :
    ∃ W : OpenNormalSubgroup G, (W : Subgroup G) ≤ (W₀ : Subgroup G) ∧
      ((groupCohomology.dualSC SA C).map
        (Rep.quotientToInvariantsFunctor (k := k) (W : Subgroup G))).ShortExact :=
  layerShortExactLC hSD hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hUNd hH1 W₀

end ClassFieldTheory
