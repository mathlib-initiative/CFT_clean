/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatNegDiscRepr

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate


/-!
# Negative-factor profinite limit→layer bridge
(task `dual-5-2-2-4-3-compat-lc-3-3-1-2-2-2`)

This module is the **hard/new** half of the negative-factor representative
extraction (B-repr negative factor): it threads the profinite Tate limit through
its limit projection `tateProfiniteπ` onto a finite layer and identifies the
projected class with the finite-layer `deflFiberSumFun`/`tateNegClass`
representative produced by the finite-layer regime bundles
(`CompatNegDiscRepr.lean`, child `…-2-2-1`).

For `q - 1 ≤ 0` the profinite Tate group `tateProfinite A (q-1)` is by definition
the cofiltered **limit** of the deflation inverse system `tateProfiniteDiagram`
(`tateProfinite_of_nonpos`, `Tate.lean`), NOT a colimit; a limit element is a
compatible family, projected onto a layer `U` by the limit leg
`tateProfiniteπ A (q-1) hi U` (`Tate.lean`).  This is exactly the reconnaissance
recorded on the parent task `…-3-3-1-2-2`.

## Main results (`Int.negSucc N`, i.e. `q - 1 ≤ -2`, `deflFiberSumFun` regime)

* `tateProfinite_negDisc_layerRepr` — the **limit→layer class-identification
  bridge**: for any open normal layer `U` of the profinite group `G`, the
  `tateProfiniteπ`-projection of a class `α : tateProfinite T.X₃ (Int.negSucc N)`
  onto the finite layer `G ⧸ U` is the `groupCohomology.tateNegClass` of an explicit
  complete-standard-resolution cocycle value function on `Rep.quotientToInvariants T.X₃ U`.  This
  is `exists_tateNegClass` (finite-layer regime, child `…-2-2-1`) threaded through
  `tateProfiniteπ`.  It is the genuinely new content of this task: no prior
  lemma connects `tateProfinite` to the finite-layer `tateNegClass`
  representative.
* `tateProfinite_negDisc_deflFiberSum_deflation` — the **`deflFiberSumFun`-form
  packaging**: given the layer representative `(x, hx)` of
  `tateProfinite_negDisc_layerRepr` and any further open normal layer
  `V ◁ G ⧸ U`, the finite-layer deflation
  `deflation (Rep.quotientToInvariants T.X₃ U) V` of the projected class is the
  `tateNegClass` of the transversal fibre-sum value function
  `deflFiberSumFun (Rep.quotientToInvariants T.X₃ U) V N x` on
  `Rep.quotientToInvariants (Rep.quotientToInvariants T.X₃ U) V`.  This is
  `deflation_tateNegClass_deflFiberSumFun` (child `…-2-2-1`'s deflation identity)
  transported along the class identity — exactly the `deflFiberSumFun`-form
  representative + `deflation_tateNegClass_deflFiberSumFun` class-identification
  fact the common-layer combine child `…-3-3-1-2-3` consumes.

The `q - 1 = -1` (`tateProfinite_negOneDisc_layerRepr`) and `q - 1 = 0` seam
(`tateProfinite_zeroDisc_layerRepr`) analogues are the thin residual regimes; the
seam one is stated diamond-free through `exists_tateH0Class` (see its docstring).

Faithful to blueprint `cf:tate-les-lc` (negative range) and the deflation chain
(`profinite-cohom:deflation-chain`, `foundations:tate-def`).

## Note on scope

The class identity is stated in **raw `tateProfiniteπ`-projection** form (no
`tateProfiniteδ`-transport): this is the fundamental limit→layer bridge and is
independent of `T`'s short-exactness or a trivializing subgroup — only the
profinite structure of `G` is used.  A `tateProfiniteδ`-transported variant (if
the combine child ultimately requires it) is a thin follow-up over
`tateProfiniteδNeg_comp_π` and does not change this bridge.
-/

@[expose] public section

open CategoryTheory
open TateCohomology groupCohomology ContinuousCohomology

namespace ContinuousCohomology

-- Route P (p15-finite-refactor-7): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- `port-source` pinned `attribute [local instance] Fintype.ofFinite` file-wide; the port standard
-- (rule 1) forbids file-level `attribute [local instance]`, so a named local instance supplies the
-- same `Fintype.ofFinite` datum (idiom of `CFT/ProfiniteCup/DeflationFiberSum.lean`).
noncomputable local instance instFintypeOfFiniteCNDRB (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

-- Profinite ambient group (universe 0, matching the profinite `variable {G : Type}`
-- GOTCHA of the B-repr development).  No `IsDiscrete` on the coefficients is
-- needed for the limit→layer bridge.
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped Classical in
omit [TotallyDisconnectedSpace G] in
/-- **Limit→layer class-identification bridge** (`cf:tate-les-lc` negative range,
`profinite-cohom:tate-profinite` limit projection).

For a degree `q - 1 = Int.negSucc N ≤ -2`, the profinite Tate group
`tateProfinite T.X₃ (Int.negSucc N)` is the cofiltered limit of the deflation
inverse system.  Projecting a class `α` onto the finite layer `G ⧸ U` via the
limit leg `tateProfiniteπ` and applying the finite-layer regime extraction
`exists_tateNegClass` (child `…-2-2-1`) exhibits the projection as the
`groupCohomology.tateNegClass` of an explicit complete-standard-resolution cocycle value
function `x` on `Rep.quotientToInvariants T.X₃ U`.

This is the new limit→layer content requested by the parent task; the further
`deflFiberSumFun`-form packaging is `tateProfinite_negDisc_deflFiberSum_deflation`
below. -/
-- blueprint.tex cf:tate-les-lc (negative range) + profinite-cohom:tate-profinite (limit projection)
theorem tateProfinite_negDisc_layerRepr (T : ShortComplex (Rep ℤ G)) (N : ℕ) [NeZero N]
    (hi : (Int.negSucc N : ℤ) ≤ 0) (U : OpenNormalSubgroup G)
    (α : tateProfinite T.X₃ (Int.negSucc N)) :
    ∃ (x : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (U : Subgroup G))
              (Fin (N + 1) → G ⧸ (U : Subgroup G)))
      (hx : TateCohomology.IsCompleteResolutionCocycle
              (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) N x),
      (tateProfiniteπ T.X₃ (Int.negSucc N) hi U).hom α
        = groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) N x hx := by
  classical
  have : (U : Subgroup G).Normal := U.isNormal'
  -- `G ⧸ U` is a finite group (open subgroup of a compact group), so its Tate
  -- cohomology carries the finite-layer regime machinery.
  exact exists_tateNegClass (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) N
    ((tateProfiniteπ T.X₃ (Int.negSucc N) hi U).hom α)

set_option linter.unusedDecidableInType false in
open scoped Classical in
omit [TotallyDisconnectedSpace G] in
/-- **`deflFiberSumFun`-form deflation packaging** (`profinite-cohom:deflation-chain`,
`i ≤ -2`).

Given the layer representative `(x, hx)` from `tateProfinite_negDisc_layerRepr`
(so the `tateProfiniteπ`-projection of `α` onto `G ⧸ U` is
`groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ U) N x hx`), the finite-layer
deflation of
that projected class along any further open normal layer `V ◁ G ⧸ U` is the
`groupCohomology.tateNegClass` of the transversal fibre-sum value function
`deflFiberSumFun (Rep.quotientToInvariants T.X₃ U) V N x`.

This is `deflation_tateNegClass_deflFiberSumFun` (child `…-2-2-1`) transported
along the class identity `hclass`; it hands the combine child `…-3-3-1-2-3` the
`deflFiberSumFun`-form representative together with the deflation
class-identification fact it carries forward. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2) + cf:tate-les-lc (negative range)
theorem tateProfinite_negDisc_deflFiberSum_deflation (T : ShortComplex (Rep ℤ G))
    (N : ℕ) [NeZero N] (hi : (Int.negSucc N : ℤ) ≤ 0) (U : OpenNormalSubgroup G)
    (V : Subgroup (G ⧸ (U : Subgroup G))) [V.Normal] [DecidablePred (· ∈ V)]
    [Finite V] [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸ V)]
    (x : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (U : Subgroup G))
            (Fin (N + 1) → G ⧸ (U : Subgroup G)))
    (hx : TateCohomology.IsCompleteResolutionCocycle
            (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) N x)
    (α : tateProfinite T.X₃ (Int.negSucc N))
    (hclass : (tateProfiniteπ T.X₃ (Int.negSucc N) hi U).hom α
        = groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) N x hx) :
    (deflation (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) V (Int.negSucc N) hi).hom
        ((tateProfiniteπ T.X₃ (Int.negSucc N) hi U).hom α)
      = groupCohomology.tateNegClass
          (Rep.quotientToInvariants (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) V) N
          (deflFiberSumFun (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) V N x)
          (isCompleteResolutionCocycle_deflFiberSumFun
            (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) V N x hx) := by
  classical
  have : (U : Subgroup G).Normal := U.isNormal'
  rw [hclass]
  exact deflation_tateNegClass_deflFiberSumFun
    (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) V N x hx hi

open scoped Classical in
omit [TotallyDisconnectedSpace G] in
/-- **Limit→layer class-identification bridge, degree `q - 1 = -1`**
(`cf:tate-les-lc` negative range, `profinite-cohom:tate-profinite` limit
projection).

The `q - 1 = -1` analogue of `tateProfinite_negDisc_layerRepr`: the
`tateProfiniteπ`-projection of `α : tateProfinite T.X₃ (-1)` onto the finite layer
`G ⧸ U` is the `groupCohomology.tateNegOneClass` of a norm-kernel representative `a` on
`Rep.quotientToInvariants T.X₃ U`, via the finite-layer regime extraction `exists_tateNegOneClass`
(child `…-2-2-1`).  The `-1` regime uses the `tateNegOneClass` (coefficient-norm)
form, not `deflFiberSumFun`. -/
-- blueprint.tex cf:tate-les-lc (negative range, i = -1) + profinite-cohom:tate-profinite
theorem tateProfinite_negOneDisc_layerRepr (T : ShortComplex (Rep ℤ G))
    (hi : (-1 : ℤ) ≤ 0) (U : OpenNormalSubgroup G)
    (α : tateProfinite T.X₃ (-1)) :
    ∃ (a : Rep.quotientToInvariants T.X₃ (U : Subgroup G))
      (ha : (TateCohomology.normCoinvariantsToInvariants
                (Rep.quotientToInvariants T.X₃ (U : Subgroup G))).hom
              (((Rep.coinvariantsMk ℤ (G ⧸ (U : Subgroup G))).app
                  (Rep.quotientToInvariants T.X₃ (U : Subgroup G))).hom a) = 0),
      (tateProfiniteπ T.X₃ (-1) hi U).hom α
        = groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ (U : Subgroup G))
          a ha := by
  classical
  have : (U : Subgroup G).Normal := U.isNormal'
  exact exists_tateNegOneClass (Rep.quotientToInvariants T.X₃ (U : Subgroup G))
    ((tateProfiniteπ T.X₃ (-1) hi U).hom α)

open scoped Classical in
omit [TotallyDisconnectedSpace G] in
/-- **Limit→layer class-identification bridge, seam degree `q - 1 = 0`**
(`cf:tate-les-lc` seam, `profinite-cohom:tate-profinite` limit projection).

The `q - 1 = 0` (seam) analogue of `tateProfinite_negDisc_layerRepr`: the
`tateProfiniteπ`-projection of a class `α : tateProfinite T.X₃ 0` onto the finite
layer `G ⧸ U` is the `groupCohomology.tateH0Class` of an invariant representative `x` on
`Rep.quotientToInvariants T.X₃ U`, via the finite-layer regime extraction `exists_tateH0Class`
(child `…-2-2-1`).

**Diamond-free spelling.** The existential binder `x` is left *unannotated*: its
type `(Rep.quotientToInvariants T.X₃ U).ρ.invariants` is inferred from the
`groupCohomology.tateH0Class`
application (whose parameter carries the `Rep`'s bundled `Module ℤ` instance),
rather than being elaborated afresh in the statement — the latter is what
synthesizes `AddCommGroup.toIntModule` and trips the `Module ℤ` diamond over
literal `ℤ` coefficients.  This is exactly what makes `exists_tateH0Class`
(stated over a general coefficient ring, so diamond-free) close the goal directly,
mirroring the finite-layer bundle `finiteLayer_tateH0_bundle`. -/
-- blueprint.tex cf:tate-les-lc (seam, i = 0) + profinite-cohom:tate-profinite (limit projection)
theorem tateProfinite_zeroDisc_layerRepr (T : ShortComplex (Rep ℤ G))
    (hi : (0 : ℤ) ≤ 0) (U : OpenNormalSubgroup G)
    (α : tateProfinite T.X₃ 0) :
    ∃ x, (tateProfiniteπ T.X₃ 0 hi U).hom α
        = groupCohomology.tateH0Class (Rep.quotientToInvariants T.X₃ (U : Subgroup G)) x := by
  classical
  have : (U : Subgroup G).Normal := U.isNormal'
  exact exists_tateH0Class (Rep.quotientToInvariants T.X₃ (U : Subgroup G))
    ((tateProfiniteπ T.X₃ 0 hi U).hom α)

end ContinuousCohomology
