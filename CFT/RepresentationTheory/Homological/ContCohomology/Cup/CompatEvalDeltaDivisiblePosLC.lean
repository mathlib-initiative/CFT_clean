/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosDeltaReconcile

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatLayerDeltaBothPosLC

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDisc


/-!
# Part 8: UD-free (level-compact / discrete) positive coupled cup–δ identity

This module supplies a **UD-free, level-compact-native** positive-degree analog of
`ContinuousCohomology.profiniteCup_compat_evalDelta_divisiblePos`
(`CFT/ProfiniteCup/Compat.lean`), the seam+positive coupled cup–δ compatibility
node of `prop:profinite-cup-compat` (v'-β) / `dual:abstract` (ii) Step 3.

## Why a new node

The existing positive node states the first-factor (dual-side) connecting map as
the **whole-module** integral profinite Tate connecting map

    tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ m

which requires a *global* trivializing subgroup `UD : OpenNormalSubgroup G` with
`IsFixedBy ((ihom SA.Xⱼ).obj C) UD` on the three dual objects `Hom(-,C)`.  For a
general (merely level-compact, non-finite-level) formation module `C` **no such
`UD` exists**: ranging `φ` over all of `Hom(A,C)`, `u·φ = φ` forces `ρ_C(u)` to
fix all of `C`.  Hence the whole-module node — and every consumer that threads
`UD`/`hD` (the pos δ-rung engine `deltaRung_bridge_cup_identityPos`,
`thetaGeTwoDeltaLadderRung`, `ladderSquare2Pos`, and the F2/LHS bridges) — is
un-instantiable in the general `dual-5-2-2-4` assembly.

The negative branch has no such defect: its node
`profiniteCup_compat_evalDelta_divisible_neg` (`Compat.lean`) states the
dual-side connecting map with the *level-compact universal-norm snake map*
`ClassFieldTheory.tateδLES …`, needing only level-compactness +
continuous-fixed-map + UN-surjectivity data, **no global `UD`**.

Here we give the positive-degree mirror: the dual-side connecting map is the
**UD-free positive-degree discrete connecting map**
`ContinuousCohomology.tateProfiniteδPosDisc`
(`CFT/ProfiniteCohomology/TatePositiveExact.lean`), which needs only
*discreteness* of the three dual objects — derived here from level-compactness of
those objects via `ClassFieldTheory.IsLevelCompact.isDiscrete`
(`CFT/ClassFormations/LevelCompact.lean`).  This is exactly the connecting map
the nonpos engine consumes (definitionally `tateδUnbounded` of the dual
`LevelCompactSES` at positive degree, cf.
`CFT/Duality/GeneralBijectivityPosPrimaryDeltaF2.lean`).

## Degree restriction

`tateProfiniteδPosDisc` lives in the ordinary positive range `n ≥ 1`, so this node
is stated for `1 ≤ m`.  The pos δ-rung consumes `m = i - 1` with `i ≥ 3`, hence
`m ≥ 2 ≥ 1`; the seam `m = 0` / `i = 2` corner is a different corner handled
separately and is **not** covered here.

## Resolution of the `hExt` scope

The whole-module positive node carries a blanket hypothesis

    hExt : ∀ a : SA.X₃.V, 0 < addOrderOf a → Surjective ((addOrderOf a) • · : C.V → C.V)

over ALL torsion orders (including prime-to-`p`).  Inspecting that node's proof,
`hExt` is **never consumed** — it appears only as documentary provenance for the
global dual short-exactness `hSD : (groupCohomology.dualSC SA C).ShortExact` (the concrete
content of `Ext¹_ℤ(A'',C)=0`), which is itself a *direct* hypothesis fed to the
two-sided combinator.  Since the blanket `hExt` is **not** derivable from the
blueprint positive hypotheses (`C` only `p`-divisible via `IsPDivisible C p`),
we drop it here entirely: `hSD` is taken directly, and the consumer
(`dual-5-2-2-4-3`) supplies `hSD` from `IsPDivisible C p` on the `p`-primary
component.  This is faithful — the identity's content is unchanged — and removes
the unsatisfiable blanket hypothesis.
-/

@[expose] public section

namespace ContinuousCohomology

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TateCohomology groupCohomology ContinuousCohomology

namespace CompatEvalDeltaDivisiblePosLC

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
open ClassFieldTheory in
/-- **Common open normal layer + level-compact layer bundle** for the positive-lc
final assembly `profiniteCup_compat_evalDelta_divisiblePos_lc`
(`prop:profinite-cup-compat` (v'-β), UD-free LAYER route, STEP (1)).

This is the positive/seam analog of the negative-route helper
`ContinuousCohomology.exists_common_layer_repr_divisible_neg` (`Compat.lean`).

### Why the *representative* clause of the neg template is DROPPED here

In the neg node the second factor `α ∈ Ĥ^{q-1}(G, A'')` sits at a **positive**
degree `q-1 = 1 - m ≥ 2` (since `m ≤ -1`), so `tateProfinite SA.X₃ (q-1)` is the
filtered inflation **colimit** and `α` is *colimit-represented* on a single
finite layer `V` via `tateProfiniteι SA.X₃ (q-1) …` (`Concrete.colimit_exists_rep`).

In the positive-lc regime `1 ≤ m` with `m + q = 2` the second-factor degree is
`q - 1 = 1 - m ≤ 0` (`= 0` at the seam `m = 1`, `≤ -1` for `m ≥ 2`).  For a
**non-positive** degree `tateProfinite SA.X₃ (q-1)` is by definition the cofiltered
**limit** of the deflation system (`tateProfinite_of_nonpos`), NOT a colimit.  A
limit element is *not* the `tateProfiniteι`-image of any single-layer class — and
`tateProfiniteι SA.X₃ (q-1) (h : ¬ (q-1) ≤ 0) V` does not even type-check, because
its proof obligation `¬ (q-1) ≤ 0` is FALSE for `1 ≤ m`.  Moreover the layer
object at a non-positive degree is `tateCohomology (Rep.quotientToInvariants SA.X₃ V) (q-1)`, not
`groupCohomology (Rep.quotientToInvariants SA.X₃ V) (q-1).toNat` as in the neg helper.  So the
neg template's existential `α_V` + `α = tateProfiniteι … V α_V` clause is
unstatable here.  The honest layer datum of `α` at a chosen `V` is instead the
limit **projection** `tateProfiniteπ SA.X₃ (q-1) (by omega) V α`, which is
available at *every* `V` without any existence claim (it is just the leg of the
limit cone) — so it need not be produced by this helper.

### What this helper produces (degree-independent bundle)

Everything the positive-lc peels/assembly consume that is *not* the (derivable)
projection of `α`: a common open normal `V ≤ UA` in the cofinal
`UNNormImageSurjAt` subsystem of the dual sequence
(`exists_cofinal_unNormImageSurj`, `cf:tate-les-lc-surj`), together with the
`UNNormImageSurjAt` refinement at `V`, the elementwise-fixed forms of `SA.X₁`,
`SA.X₂` below `V` (from `hA₁, hA₂` via `IsFixedBy.mono`), and the finite layer
SES `(SA.map (quotientToInvariantsFunctor V)).ShortExact` (`layerShortExact`
below the trivializing `UA`).  Unlike the neg helper, `V` need not be refined
below any representative layer — since `α` is a limit element there is no such
layer — so `V` is taken directly below `UA` in the cofinal system. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) (STEP (1), UD-free LAYER route, positive-lc)
-- blueprint.tex cf:tate-les-lc-surj (cofinal `UNNormImageSurjAt` index for the peels)
-- blueprint.tex profinite-cohom:tate-profinite (non-positive degree = deflation limit;
--   the second factor `α` has no single-layer colimit representative)
private lemma exists_common_layer_divisiblePos_lc
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hLCsurj : UNSurjHyp (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
      (groupCohomology.dualSC SA C).g) :
    ∃ V : OpenNormalSubgroup G,
      V ≤ UA ∧
      UNNormImageSurjAt (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
        (groupCohomology.dualSC SA C).g V ∧
      (∀ (x : SA.X₁) (g : (V.toSubgroup : Subgroup G)), SA.X₁.ρ g x = x) ∧
      (∀ (x : SA.X₂) (g : (V.toSubgroup : Subgroup G)), SA.X₂.ρ g x = x) ∧
      (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
        (V.toSubgroup : Subgroup G))).ShortExact := by
  classical
  -- REFINE into the cofinal `UNNormImageSurjAt` subsystem below the trivializing `UA`.
  obtain ⟨S, hcof, hsurj⟩ := exists_cofinal_unNormImageSurj _ _ _ hLCsurj
  obtain ⟨V, hVS, hVle⟩ := hcof UA
  have hVUA : V ≤ UA := hVle
  have hVUAsub : (V : Subgroup G) ≤ (UA : Subgroup G) := hVUA
  refine ⟨V, hVUA, hsurj V hVS, ?_, ?_, ?_⟩
  · exact fun x g => (hA₁.mono hVUAsub) x g g.property
  · exact fun x g => (hA₂.mono hVUAsub) x g g.property
  · exact layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hVUAsub

/-- **First-cup layer peel (`cupHat`), POSITIVE-lc branch (`1 ≤ m`).**

The positive analog of `ContinuousCohomology.cupHat_layer_peel_divisible_neg`
(`CFT/ProfiniteCup/Compat.lean`).  In the positive-lc regime the FIRST factor
`cupHat` sits at bidegree `(m+1, q-1)` with `m + 1 ≥ 2 ≥ 1` (positive) and
`q - 1 ≤ 0` (non-positive, since `m + q = 2`, `1 ≤ m` forces `q ≤ 1`).  Hence
`cupHat` falls under **clause 2** of `IsProfiniteEvalCupPairing`
(`prop:profinite-cup-compat` (v)/(v′)): it equals the swapped cup
`profiniteCupSwapped` (`cor:profinite-cup-pairing-swapped`), NOT the Tate-first
finite-layer characterization `IsProfiniteCupPairing` used by the neg peel.

So the first (positive) factor is *colimit*-represented via `tateProfiniteι` at the
layer `V` — as `x_V` — and the second (non-positive Tate) factor `α` is
*limit*-projected via `tateProfiniteπ`.  Peeling proceeds through the
graded-commutativity characterization `profiniteCupSwapped_graded_comm`: `cupHat`
is `(-1)^{(m+1)(q-1)}` times the braided Tate-first cup `bsw` (from
`exists_profiniteCupPairing` for the braided pairing
`ψ = (β_ SA.X₃ (dualSC).X₁).hom ≫ evalPairing`), whose clause-1 finite-layer peel
at `V` produces the swapped finite-layer cup `profiniteLayerCup` of
`π_V(α) ⊗ x_V`.  The braiding `(β_).hom (ι x_V ⊗ α) = α ⊗ ι x_V` swaps the factors
so the peel of `bsw` applies verbatim (`braiding_hom_apply`).

The target degree `(q-1)+(m+1)` of the swapped cup is transported to the
`cupHat` codomain `(m+1)+(q-1)` by the `eqToHom` of
`profiniteCupSwapped_graded_comm`.

lc-3 instantiates this with `x_V := groupCohomology.δ hSQ …` and the first factor
`ι x_V = δâ = tateProfiniteδPosDisc(dualSC).hom â` via the reconciliation lemma
`tateProfiniteι_comp_δPosDisc_layer` (landed in `TatePosDeltaReconcile.lean`). -/
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β) (first-cup layer peel, positive-lc)
-- blueprint.tex cor:profinite-cup-pairing-swapped (swapped-cup characterization)
-- blueprint.tex profinite-cohom:tate-profinite (positive factor = inflation colimit)
private lemma cupHat_layer_peel_divisiblePos_lc
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (m q : ℤ) (hmq : m + q = 2) (hm : 1 ≤ m)
    (cupHat : tateProfinite (groupCohomology.dualSC SA C).X₁ (m + 1) ⊗ tateProfinite SA.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (hcupHat : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C) (m + 1) (q - 1) cupHat)
    (V : OpenNormalSubgroup G)
    (x_V : groupCohomology
        (Rep.quotientToInvariants (groupCohomology.dualSC SA C).X₁ (V : Subgroup G)) (m + 1).toNat)
    (α : tateProfinite SA.X₃ (q - 1)) :
    cupHat.hom
        ((tateProfiniteι (groupCohomology.dualSC SA C).X₁ (m + 1) (by omega) V).hom x_V ⊗ₜ[ℤ] α)
      = ((-1 : ℤ) ^ ((m + 1) * (q - 1)).natAbs) •
          (eqToHom (show tateProfinite C ((q - 1) + (m + 1))
                = tateProfinite C ((m + 1) + (q - 1)) from by
              rw [show (q - 1) + (m + 1) = (m + 1) + (q - 1) from by ring])).hom
            ((tateProfiniteι C ((q - 1) + (m + 1)) (by omega) V).hom
              ((profiniteLayerCup SA.X₃ (groupCohomology.dualSC SA C).X₁ C
                  ((β_ SA.X₃ (groupCohomology.dualSC SA C).X₁).hom ≫
                    (groupCohomology.evalPairing SA.X₃ C))
                  (q - 1) (m + 1) (by omega) (by omega) V).hom
                ((tateProfiniteπ SA.X₃ (q - 1) (by omega) V).hom α ⊗ₜ[ℤ] x_V))) := by
  classical
  -- `cupHat` is the swapped cup (clause 2 of the evaluation-cup characterization).
  have hswap := hcupHat.2.1 (by omega) (by omega) (by omega)
  -- Braided Tate-first cup for `ψ = (β).hom ≫ eval` (first factor Tate `q-1 ≤ 0`).
  obtain ⟨bsw, hbsw⟩ := exists_profiniteCupPairing SA.X₃ (groupCohomology.dualSC SA C).X₁ C
      ((β_ SA.X₃ (groupCohomology.dualSC SA C).X₁).hom ≫ (groupCohomology.evalPairing SA.X₃ C))
      (q - 1) (m + 1) (by omega) (by omega) (by omega)
  -- Graded-commutativity: `cupHat = (-1)^{(m+1)(q-1)} · (β ≫ bsw ≫ eqToHom)`.
  have hgc := profiniteCupSwapped_graded_comm (groupCohomology.dualSC SA C).X₁ SA.X₃ C
      (groupCohomology.evalPairing SA.X₃ C) (m + 1) (q - 1) (by omega) (by omega) (by omega)
      bsw hbsw
  -- Clause-1 peel of `bsw` at `V`, evaluated element-wise at `α ⊗ₜ x_V`.
  have hbev := congrArg (fun f => ModuleCat.Hom.hom f (α ⊗ₜ[ℤ] x_V)) (hbsw V)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at hbev
  rw [hswap, hgc]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply]
  rw [hbev]
  -- The morphism `•` (module `ℤ`-action) coincides with the statement's `zsmul`.
  exact int_smul_eq_zsmul _ _ _

omit [TotallyDisconnectedSpace G] in
/-- **Negative-degree Tate connecting map, layer reconciliation with a degree cast.**

Arrow-level form of `tateProfiniteδNeg_comp_π` (`TateConnecting.lean`) carrying the
`i + 1 = j` degree bridge on both the source-object and the target-cohomology
degree, so it can be consumed where the negative connecting map is transported to
the `cupAlpha` second-factor degree `q` (with `i = q - 1`).  Projecting the target
of the integral connecting map `tateProfiniteδ` (which reduces to the negative
branch `tateProfiniteδNeg` for `i ≤ -1`, `tateProfiniteδ_neg`) to the layer `V`
equals the finite-layer Tate boundary `tateδ (layerShortExact … V)` after projecting
the source to `V`. -/
-- blueprint.tex profinite-cohom:tate-les (`δ` compatible with the layer projections `π`, i ≤ -1)
private lemma tateProfiniteδ_neg_reconcile
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (i j : ℤ) (hij : i + 1 = j) (hi : i ≤ -1) (hj : j ≤ 0)
    (V : OpenNormalSubgroup G) (hV : V ≤ UA) :
    tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ i
          ≫ eqToHom (show tateProfinite SA.X₁ (i + 1) = tateProfinite SA.X₁ j from by rw [hij])
          ≫ tateProfiniteπ SA.X₁ j hj V
        = tateProfiniteπ SA.X₃ i (by omega) V
          ≫ TateCohomology.δ (layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hV) i
          ≫ eqToHom (show tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) (i + 1)
                = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) j from by
              rw [hij]) := by
  subst hij
  rw [tateProfiniteδ_neg SA hSA UA hA₁ hA₂ hA₃ i hi]
  simp only [eqToHom_refl]
  exact tateProfiniteδNeg_comp_π SA hSA UA hA₁ hA₂ hA₃ i hi ⟨V, hV⟩

/-- **Second-cup layer peel (`cupAlpha`) core, POSITIVE-lc NEGATIVE branch (`2 ≤ m`).**

The `cupAlpha` mirror of `cupHat_layer_peel_divisiblePos_lc`.  For `2 ≤ m` with
`m + q = 2` the FIRST factor sits at degree `m ≥ 2` (positive, colimit-represented
via `tateProfiniteι` by `ahat_V`) and the SECOND factor `SA.X₁` at degree `q ≤ 0`
(non-positive Tate, limit-projected via `tateProfiniteπ`).  So `cupAlpha` falls
under **clause 2** of `IsProfiniteEvalCupPairing` (the swapped cup
`profiniteCupSwapped`, `cor:profinite-cup-pairing-swapped`), exactly as `cupHat`
does — NOT clause 1 used by the negative-regime `cupAlpha_layer_peel`.

The peel is verbatim the `cupHat_layer_peel_divisiblePos_lc` route: `cupAlpha` is
`(-1)^{(m·q)}` times the braided Tate-first cup `bsw` (from
`exists_profiniteCupPairing` for `ψ = (β_ SA.X₁ (dualSC).X₃).hom ≫ evalPairing`,
Tate factor `SA.X₁` at `q ≤ 0` first), whose clause-1 finite-layer peel at `V`
produces the swapped finite-layer cup `profiniteLayerCup` of `π_V(β) ⊗ ahat_V`; the
braiding `(β_).hom (ι ahat_V ⊗ β) = β ⊗ ι ahat_V` swaps the factors
(`braiding_hom_apply`).  This states the peel for a GENERIC second factor `β`; the
main neg-branch lemma instantiates `β = (eqToHom)(tateProfiniteδ SA … (q-1) α)` and
reconciles `π_V(β)` via `tateProfiniteδ_neg_reconcile`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β) (second-cup layer peel, 2 ≤ m)
-- blueprint.tex cor:profinite-cup-pairing-swapped (swapped-cup characterization)
-- blueprint.tex profinite-cohom:tate-profinite (positive first factor = inflation colimit)
private lemma cupAlpha_layer_peel_divisiblePos_lc_neg_core
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (m q : ℤ) (hmq : m + q = 2) (hm : 2 ≤ m)
    (cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ q ⟶
        tateProfinite C (m + q))
    (hcupAlpha : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) m q cupAlpha)
    (V : OpenNormalSubgroup G)
    (ahat_V : groupCohomology
        (Rep.quotientToInvariants (groupCohomology.dualSC SA C).X₃ (V : Subgroup G)) m.toNat)
    (β : tateProfinite SA.X₁ q) :
    cupAlpha.hom
        ((tateProfiniteι (groupCohomology.dualSC SA C).X₃ m (by omega) V).hom ahat_V ⊗ₜ[ℤ] β)
      = ((-1 : ℤ) ^ (m * q).natAbs) •
          (eqToHom (show tateProfinite C (q + m) = tateProfinite C (m + q) from by
              rw [show q + m = m + q from by ring])).hom
            ((tateProfiniteι C (q + m) (by omega) V).hom
              ((profiniteLayerCup SA.X₁ (groupCohomology.dualSC SA C).X₃ C
                  ((β_ SA.X₁ (groupCohomology.dualSC SA C).X₃).hom ≫
                    (groupCohomology.evalPairing SA.X₁ C))
                  q m (by omega) (by omega) V).hom
                ((tateProfiniteπ SA.X₁ q (by omega) V).hom β ⊗ₜ[ℤ] ahat_V))) := by
  classical
  -- `cupAlpha` is the swapped cup (clause 2 of the evaluation-cup characterization).
  have hswap := hcupAlpha.2.1 (by omega) (by omega) (by omega)
  -- Braided Tate-first cup for `ψ = (β).hom ≫ eval` (first factor Tate `q ≤ 0`).
  obtain ⟨bsw, hbsw⟩ := exists_profiniteCupPairing SA.X₁ (groupCohomology.dualSC SA C).X₃ C
      ((β_ SA.X₁ (groupCohomology.dualSC SA C).X₃).hom ≫ (groupCohomology.evalPairing SA.X₁ C))
      q m (by omega) (by omega) (by omega)
  -- Graded-commutativity: `cupAlpha = (-1)^{m·q} · (β ≫ bsw ≫ eqToHom)`.
  have hgc := profiniteCupSwapped_graded_comm (groupCohomology.dualSC SA C).X₃ SA.X₁ C
      (groupCohomology.evalPairing SA.X₁ C) m q (by omega) (by omega) (by omega) bsw hbsw
  -- Clause-1 peel of `bsw` at `V`, evaluated element-wise at `β ⊗ₜ ahat_V`.
  have hbev := congrArg (fun f => ModuleCat.Hom.hom f (β ⊗ₜ[ℤ] ahat_V)) (hbsw V)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at hbev
  rw [hswap, hgc]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply]
  rw [hbev]
  exact int_smul_eq_zsmul _ _ _

/-- **Second-cup layer peel (`cupAlpha`), POSITIVE-lc NEGATIVE branch (`2 ≤ m`).**

The `cupAlpha` analog of `cupHat_layer_peel_divisiblePos_lc` for the NEGATIVE
sub-regime `2 ≤ m` (so `q = 2 - m ≤ 0`, second factor NON-positive).  It peels the
second evaluation cup `cupAlpha` at the common layer `V`, with the first factor
`ahat` colimit-represented by `ahat_V` (`ahat = tateProfiniteι (dualSC).X₃ m … V`)
and the second factor the NEGATIVE connecting value `(eqToHom)(tateProfiniteδ SA …
(q-1) α)` (degree `q-1 ≤ -1`).

Route: peel the swapped cup with `cupAlpha_layer_peel_divisiblePos_lc_neg_core`
(clause 2 / `profiniteCupSwapped_graded_comm`), then reconcile the layer projection
of the connecting factor `π_V(δα)` to the finite-layer Tate boundary
`tateδ (layerShortExact … V) (q-1)` of `π_V(α)` via `tateProfiniteδ_neg_reconcile`
(`tateProfiniteδNeg_comp_π` + `tateProfiniteδ_neg`), with the `(q-1)+1 = q` degree
`eqToHom`s.  This is the mirror of the `cupHat`-side treatment; the connecting map
is `tateProfiniteδNeg`, NOT the seam `tateProfiniteδSeam` used by the `m = 1`
sibling. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β) (second-cup layer peel, 2 ≤ m)
-- blueprint.tex profinite-cohom:tate-les (negative connecting map `tateProfiniteδNeg`, i ≤ -1)
-- blueprint.tex cor:profinite-cup-pairing-swapped (swapped-cup characterization)
-- blueprint.tex dual:abstract (ii) Step 3 / cup:delta-both-tate (a)
private lemma cupAlpha_layer_peel_divisiblePos_lc_neg
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hm : 2 ≤ m)
    (cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ q ⟶
        tateProfinite C (m + q))
    (hcupAlpha : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) m q cupAlpha)
    (ahat : tateProfinite (groupCohomology.dualSC SA C).X₃ m)
    (V : OpenNormalSubgroup G) (hV : V ≤ UA)
    (ahat_V : groupCohomology
        (Rep.quotientToInvariants (groupCohomology.dualSC SA C).X₃ (V : Subgroup G)) m.toNat)
    (hahat : ahat = (tateProfiniteι (groupCohomology.dualSC SA C).X₃ m (by omega) V).hom ahat_V)
    (α : tateProfinite SA.X₃ (q - 1)) :
    cupAlpha.hom
        (ahat ⊗ₜ[ℤ]
          (eqToHom (show tateProfinite SA.X₁ ((q - 1) + 1) = tateProfinite SA.X₁ q from by
                rw [show (q - 1) + 1 = q from by ring])).hom
            ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α))
      = ((-1 : ℤ) ^ (m * q).natAbs) •
          (eqToHom (show tateProfinite C (q + m) = tateProfinite C (m + q) from by
              rw [show q + m = m + q from by ring])).hom
            ((tateProfiniteι C (q + m) (by omega) V).hom
              ((profiniteLayerCup SA.X₁ (groupCohomology.dualSC SA C).X₃ C
                  ((β_ SA.X₁ (groupCohomology.dualSC SA C).X₃).hom ≫
                    (groupCohomology.evalPairing SA.X₁ C))
                  q m (by omega) (by omega) V).hom
                ((eqToHom (show
                      tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((q - 1) + 1)
                        = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) q from by
                    rw [show ((q - 1) + 1 : ℤ) = q from by ring])).hom
                    ((TateCohomology.δ
                        (layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hV) (q - 1)).hom
                      ((tateProfiniteπ SA.X₃ (q - 1) (by omega) V).hom α))
                  ⊗ₜ[ℤ] ahat_V))) := by
  classical
  -- The `(q-1)+1 = q` degree bridges, on `tateProfinite SA.X₁` and on the finite layer.
  have hcast : tateProfinite SA.X₁ ((q - 1) + 1) = tateProfinite SA.X₁ q := by
    rw [show (q - 1) + 1 = q from by ring]
  have hdeg : tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((q - 1) + 1)
      = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) q := by
    rw [show ((q - 1) + 1 : ℤ) = q from by ring]
  -- Layer reconciliation of the connecting second factor `π_V(δα)`.
  have hπδ : (tateProfiniteπ SA.X₁ q (by omega) V).hom
        ((eqToHom hcast).hom ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α))
      = (eqToHom hdeg).hom
          ((TateCohomology.δ (layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hV) (q - 1)).hom
            ((tateProfiniteπ SA.X₃ (q - 1) (by omega) V).hom α)) := by
    have h := ConcreteCategory.congr_hom
      (tateProfiniteδ_neg_reconcile SA hSA UA hA₁ hA₂ hA₃ (q - 1) q (by ring) (by omega) (by omega)
        V hV) α
    simp only [ModuleCat.comp_apply] at h
    exact h
  -- Peel the swapped cup (core lemma) with the connecting second factor, then
  -- substitute the finite reconciliation of `π_V(δα)`.
  subst hahat
  have hcore := cupAlpha_layer_peel_divisiblePos_lc_neg_core SA C m q hmq hm cupAlpha hcupAlpha
    V ahat_V ((eqToHom hcast).hom ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α))
  rw [hπδ] at hcore
  exact hcore

omit [TotallyDisconnectedSpace G] in
/-- **First-factor degree reshape for `profiniteLayerCup` on a pure tensor.**
Moves the first (Tate) factor degree `i` to a definitionally-distinct but equal
index `i'` (here `(q-1)+1 → q`), transporting the source class along the
`eqToHom` comparison and reconciling the two target-degree `eqToHom`s to the
common degree `t`.  Both `profiniteLayerCup i` and `profiniteLayerCup i'` compute
the same finite cup once the index is normalised, so this is a pure `eqToHom`
transport (proved by `subst`).  Used to reshape the cupAlpha summand produced by
the combinator `profiniteLayerCup_delta_both_pos_neg_ses` (index `(q-1)+1`) into
the `q`-indexed shape produced by the cupAlpha layer peel `cupAlpha_layer_peel_*`. -/
-- blueprint.tex profinite-cup:deflation-cup (finite-layer cup index normalisation)
private lemma profiniteLayerCup_fst_degree_reshape
    (A B Cc : Rep ℤ G) (φ : A ⊗ B ⟶ Cc)
    (i i' m t : ℤ) (h : i = i') (hm : 1 ≤ m) (hq : 1 ≤ i + m) (hq' : 1 ≤ i' + m)
    (ht : i + m = t) (ht' : i' + m = t)
    (V : OpenNormalSubgroup G)
    (s : tateCohomology (Rep.quotientToInvariants A (V : Subgroup G)) i)
    (b : groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat) :
    (eqToHom (congrArg (fun d : ℤ => groupCohomology
        (Rep.quotientToInvariants Cc (V : Subgroup G)) d.toNat)
          ht)).hom
        ((profiniteLayerCup A B Cc φ i m hm hq V).hom (s ⊗ₜ[ℤ] b))
      = (eqToHom (congrArg (fun d : ℤ => groupCohomology
          (Rep.quotientToInvariants Cc (V : Subgroup G)) d.toNat)
            ht')).hom
          ((profiniteLayerCup A B Cc φ i' m hm hq' V).hom
            ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants A (V : Subgroup G)))
                h)).hom s ⊗ₜ[ℤ] b)) := by
  subst h
  simp

omit [TotallyDisconnectedSpace G] in
/-- **UD-free positive-lc finite per-layer two-cup identity** (the named deliverable of
`dual-5-2-2-4-3-compat-lc-3-1`; analog of
`ContinuousCohomology.profiniteLayerCup_evalDelta_two_term_sum_eq_zero`).

At a common open normal layer `V ≤ UA` (with `SA` trivialised below `UA` by
`hA₁/₂/₃` and the dual finite-layer SES `hSD_V`), under `1 ≤ m`, `m + q = 2`, the
two finite `profiniteLayerCup` evaluation summands sum to `0` in
`groupCohomology (Rep.quotientToInvariants C V) (m+q).toNat = H²(G⧸V, C^V)`:

* **cupAlpha side**, bidegree `(m, q)`: the cup
  `profiniteLayerCup SA.X₁ (dualSC).X₃ C ((β_ …).hom ≫ evalPairing SA.X₁ C) q m … V`
  whose `SA.X₁` first factor carries the SA-side finite Tate connecting map at the
  non-positive degree `q-1 = 1-m ≤ 0` (`tateδ (layerShortExact SA … V) (q-1)`,
  transported along `(q-1)+1 = q`) — the exact shape
  `cupAlpha_layer_peel_divisiblePos_lc_neg` produces (its finite cup, inside `ι`);
* **cupHat side**, bidegree `(m+1, q-1)`: the cup
  `profiniteLayerCup SA.X₃ (dualSC).X₁ C ((β_ …).hom ≫ evalPairing SA.X₃ C) (q-1) (m+1) … V`
  whose `(dualSC).X₁` factor carries the dual-side finite ordinary connecting map
  `groupCohomology.δ hSD_V m.toNat (m+1).toNat` — the exact shape
  `cupHat_layer_peel_divisiblePos_lc` produces (with `x_V := δ ahat_V`).

The sign `(-1)^(q-1).natAbs` on the cupHat summand is the native two-sided
δ-Leibniz sign of the swapped driver (`profiniteLayerCup_delta_both_pos_neg_ses`,
role map `S := dualSC SA C`, `T := SA`); with `m + q = 2` its parity is
`(q-1).natAbs = m-1 ≡ m+1 (mod 2)`, and `lc-3` reconciles it against the
blueprint main-theorem sign `(-1)^m` using the two graded-commutativity signs
`(-1)^((m+1)(q-1))` / `(-1)^(m·q)` the peels `lc-2`/`lc-3-2` carry (both `≡ 0`
mod 2, so the raw relation `cupAlpha + (-1)^(q-1)·cupHat = 0` here is exactly the
relation the peeled `lc-3` goal reduces to under `ι`-linearity).

Proved by instantiating `profiniteLayerCup_delta_both_pos_neg_ses` at
`S := groupCohomology.dualSC SA C`, `T := SA`, the evaluation pairings `evalPairing SA.X₂/₃/₁ C`
(the `hann`/`hleft`/`hright` commuting squares discharged from `evalPairing_pre`
and `(dualSC).zero`, exactly as in `Compat.lean`), evaluating at `αV ⊗ ahat_V`, and
reshaping the cupAlpha summand's first-factor index `(q-1)+1 → q` via
`profiniteLayerCup_fst_degree_reshape`.  Uniform in `1 ≤ m` (the combinator is
widened to `1 ≤ m`), so no `m`-case-split is needed for the identity itself. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / dual:abstract (ii) Step 3
-- blueprint.tex cup:delta-both-tate (a) (finite-layer two-sided δ-Leibniz)
lemma profiniteLayerCup_evalDelta_two_term_sum_eq_zero_divisiblePos_lc
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hm : 1 ≤ m)
    (V : OpenNormalSubgroup G) (hV : V ≤ UA)
    (hSD_V : ((groupCohomology.dualSC SA C).map
        (Rep.quotientToInvariantsFunctor (k := ℤ) (V : Subgroup G))).ShortExact)
    (αV : tateCohomology (Rep.quotientToInvariants SA.X₃ (V : Subgroup G)) (q - 1))
    (ahat_V : groupCohomology
        (Rep.quotientToInvariants (groupCohomology.dualSC SA C).X₃ (V : Subgroup G)) m.toNat) :
    (eqToHom (congrArg (fun d : ℤ => groupCohomology
        (Rep.quotientToInvariants C (V : Subgroup G)) d.toNat)
          (show q + m = m + q from by ring))).hom
        ((profiniteLayerCup SA.X₁ (groupCohomology.dualSC SA C).X₃ C
            ((β_ SA.X₁ (groupCohomology.dualSC SA C).X₃).hom ≫ groupCohomology.evalPairing SA.X₁ C)
            q m (by omega) (by omega) V).hom
          ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)))
                (show ((q - 1) + 1 : ℤ) = q from by ring))).hom
              ((TateCohomology.δ (layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hV) (q - 1)).hom αV)
            ⊗ₜ[ℤ] ahat_V))
      + ((-1 : ℤ) ^ (q - 1).natAbs) •
          (eqToHom (congrArg (fun d : ℤ => groupCohomology
              (Rep.quotientToInvariants C (V : Subgroup G)) d.toNat)
              (show (q - 1) + (m + 1) = m + q from by ring))).hom
            ((profiniteLayerCup SA.X₃ (groupCohomology.dualSC SA C).X₁ C
                ((β_ SA.X₃ (groupCohomology.dualSC SA C).X₁).hom ≫
                  groupCohomology.evalPairing SA.X₃ C)
                (q - 1) (m + 1) (by omega) (by omega) V).hom
              (αV ⊗ₜ[ℤ]
                (groupCohomology.δ hSD_V m.toNat (m + 1).toNat (by omega)).hom ahat_V))
      = 0 := by
  -- The three evaluation-pairing commuting squares for `S := dualSC SA C`, `T := SA`,
  -- discharged from `evalPairing_pre` and the dual-complex identity `(dualSC).zero`
  -- (verbatim the discharge in `Compat.lean`'s `profiniteCup_delta_both` specialisation).
  have hann : MonoidalCategory.tensorHom (groupCohomology.dualSC SA C).f SA.f
      ≫ groupCohomology.evalPairing SA.X₂ C = 0 := by
    have hz : (MonoidalClosed.pre SA.g).app C ≫ (MonoidalClosed.pre SA.f).app C = 0 :=
      (groupCohomology.dualSC SA C).zero
    calc MonoidalCategory.tensorHom (groupCohomology.dualSC SA C).f SA.f ≫
          groupCohomology.evalPairing SA.X₂ C
        = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom (𝟙 ((ihom SA.X₂).obj C)) SA.f
              ≫ groupCohomology.evalPairing SA.X₂ C) := by
          rw [← Category.assoc,
            MonoidalCategory.tensorHom_comp_tensorHom]; simp [groupCohomology.dualSC]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
              ≫ groupCohomology.evalPairing SA.X₁ C) := by rw [groupCohomology.evalPairing_pre]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C
              ≫ (MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
                ≫ groupCohomology.evalPairing SA.X₁ C := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      _ = 0 := by rw [hz]; simp
  have hleft := groupCohomology.evalPairing_pre C SA.f
  have hright := (groupCohomology.evalPairing_pre C SA.g).symm
  -- The UD-free positive/seam two-sided δ-Leibniz combinator (lc-3-1-1) at the dual layer.
  have key := profiniteLayerCup_delta_both_pos_neg_ses (groupCohomology.dualSC SA C) SA hSA C
    (groupCohomology.evalPairing SA.X₂ C) (groupCohomology.evalPairing SA.X₃ C)
    (groupCohomology.evalPairing SA.X₁ C)
    hann hleft hright UA hA₁ hA₂ hA₃ m q hmq hm V hV hSD_V
  have kel := ConcreteCategory.congr_hom key (αV ⊗ₜ[ℤ] ahat_V)
  simp only [ModuleCat.hom_add, ModuleCat.hom_smul, LinearMap.add_apply, LinearMap.smul_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.comp_apply] at kel
  -- Reshape the cupAlpha (first) summand's first-factor index `q → (q-1)+1`, matching
  -- the combinator's `((q-1)+1)`-indexed cup, then the goal is literally `kel`.
  rw [← profiniteLayerCup_fst_degree_reshape SA.X₁ (groupCohomology.dualSC SA C).X₃ C
      ((β_ SA.X₁ (groupCohomology.dualSC SA C).X₃).hom ≫ groupCohomology.evalPairing SA.X₁ C)
      ((q - 1) + 1) q m (m + q) (by ring) (by omega) (by omega) (by omega)
      (by ring) (by ring) V
      ((TateCohomology.δ (layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hV) (q - 1)).hom αV)
      ahat_V]
  exact kel

/-- **Second-cup layer peel (`cupAlpha`), SEAM branch (`m = 1`, both factors positive).**

The `m = 1` leaf of the positive-lc `cupAlpha` peel (child
`dual-5-2-2-4-3-compat-lc-3-2-1`).  Here `m + q = 2` with `m = 1` forces `q = 1`,
so `cupAlpha` sits at bidegree `(m, q) = (1, 1)` with BOTH factors positive: it
falls under **clause 3** of `IsProfiniteEvalCupPairing` (the both-positive
finite-layer characterization via `profiniteLayerCupPos` with the colimit
coprojection `tateProfiniteι` on BOTH factors).

The first factor `ahat` is colimit-represented on the common layer `V` by `ahat_V`
(`ahat = tateProfiniteι (dualSC).X₃ 1 V ahat_V`, taken as a hypothesis exactly as
the neg `cupAlpha_layer_peel` takes `α_V`).  The second factor value is
`δα` where `δ = tateProfiniteδ SA … (q-1)` at `q - 1 = 0`, i.e. the SEAM connecting
map `tateProfiniteδSeam` (degree `0 → 1`), reconciled to a finite-layer seam
connecting map `tateδ (layerShortExact SA … V) 0` (composed with the `Ĥ¹ ≅ H¹`
comparison iso) applied to the limit projection `tateProfiniteπ SA.X₃ 0 V α`, via
`tateProfiniteδ_seam` + `tateProfiniteδSeam_peel`.  Both peeled factors are
`tateProfiniteι`-images, so clause 3 applies verbatim.

The output shape matches the `cupAlpha`-side summand of the finite per-layer
identity `dual-5-2-2-4-3-compat-lc-3-1` in the `m = 1` seam branch, so `lc-3` can
chain them. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) (second-cup layer peel, SEAM m=1, both positive)
-- blueprint.tex cup:delta-both-tate (a) (seam connecting map δSeam, degree 0→1)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: L1 peel of `tateProfiniteδSeam`)
-- Length (~50 lines): necessary -- the seam-branch cup peel: the swapped-cup characterization,
-- the seam connecting-map peel and the degree reshape are cited lemmas; the remaining lines are
-- the explicit arrow identity `harrow` the `simp`/`rw` chain needs. No reusable lemma; direct.
private lemma cupAlpha_layer_peel_seam
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hm : m = 1)
    (cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ q ⟶
        tateProfinite C (m + q))
    (hcupAlpha : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) m q cupAlpha)
    (ahat : tateProfinite (groupCohomology.dualSC SA C).X₃ m)
    (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (UA : Subgroup G))
    (ahat_V : groupCohomology
        (Rep.quotientToInvariants (groupCohomology.dualSC SA C).X₃ (V : Subgroup G)) m.toNat)
    (hahat : ahat = (tateProfiniteι (groupCohomology.dualSC SA C).X₃ m (by omega) V).hom ahat_V)
    (α : tateProfinite SA.X₃ (q - 1)) :
    cupAlpha.hom
        (ahat ⊗ₜ[ℤ]
          (eqToHom (show tateProfinite SA.X₁ ((q - 1) + 1) = tateProfinite SA.X₁ q from by
                rw [show (q - 1) + 1 = q from by ring])).hom
            ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α))
      = (tateProfiniteι C (m + q) (by omega) V).hom
          ((profiniteLayerCupPos (groupCohomology.dualSC SA C).X₃ SA.X₁ C
              (groupCohomology.evalPairing SA.X₁ C)
              m q (by omega) (by omega) V).hom
            (ahat_V ⊗ₜ[ℤ]
              (eqToHom (show
                    groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) 1
                      = groupCohomology
                          (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) q.toNat from by
                  rw [show (1 : ℕ) = q.toNat from by omega])).hom
                ((TateCohomology.tateCohomologyIsoGroupCohomology
                      (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) 1).hom
                  ((TateCohomology.δ
                        (layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hV) 0).hom
                    ((tateProfiniteπ SA.X₃ 0 (le_refl (0 : ℤ)) V).hom
                      ((eqToHom (show tateProfinite SA.X₃ (q - 1) = tateProfinite SA.X₃ 0 from by
                            rw [show q - 1 = 0 from by omega])).hom α)))))) := by
  classical
  subst hm
  obtain rfl : q = 1 := by omega
  have : (UA : Subgroup G).Normal := UA.isNormal'
  have : (V : Subgroup G).Normal := V.isNormal'
  have hn1 : ¬ (1 : ℤ) ≤ 0 := by norm_num
  -- Degree bridges, matching the statement's inline `show`s (proof-irrelevant).
  have hbridge : tateProfinite SA.X₃ (1 - 1) = tateProfinite SA.X₃ 0 := by
    rw [show (1 : ℤ) - 1 = 0 from by ring]
  have hcast : tateProfinite SA.X₁ ((1 - 1) + 1) = tateProfinite SA.X₁ 1 := by
    rw [show (1 : ℤ) - 1 + 1 = 1 from by ring]
  have hgc : groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) 1
      = groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) (1 : ℤ).toNat := by
    rw [Int.toNat_one]
  -- ARROW-level colimit peel of the second (seam) factor `δ` at layer `V`:
  -- resolve `tateProfiniteδ → tateProfiniteδSeam` (`tateProfiniteδ_seam`, since
  -- `q - 1 = 0`), peel with `tateProfiniteδSeam_peel`, and fold the degree casts.
  -- The leading `eqToHom hbridge` transports `α` from degree `q-1` to the literal
  -- seam degree `0` (collapses to `𝟙` after `q = 1`).
  have harrow :
      tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (1 - 1) ≫ eqToHom hcast
        = eqToHom hbridge
          ≫ tateProfiniteπ SA.X₃ 0 (le_refl (0 : ℤ)) V
          ≫ TateCohomology.δ (layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hV) 0
          ≫ (TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) 1).hom
          ≫ eqToHom hgc
          ≫ tateProfiniteι SA.X₁ 1 (by norm_num) V := by
    simp only [Int.reduceSub]
    rw [tateProfiniteδ_seam SA hSA UA hA₁ hA₂ hA₃,
      tateProfiniteδSeam_peel SA hSA UA hA₁ hA₂ hA₃ V hV,
      show colimit.ι (finiteLayerSystem SA.X₁ 1) (Opposite.op V) ≫
          eqToHom (tateProfinite_of_pos SA.X₁ 1 (by norm_num)).symm
          = tateProfiniteι SA.X₁ 1 (by norm_num) V from rfl]
    simp only [Int.reduceAdd, Int.toNat_one, eqToHom_refl,
      Category.comp_id, Category.id_comp]
  -- Element form of the second-factor peel.
  have hδelt := ConcreteCategory.congr_hom harrow α
  simp only [ModuleCat.comp_apply] at hδelt
  -- Clause-3 finite-layer characterization of `cupAlpha` at `V` (both factors positive).
  have hp := ConcreteCategory.congr_hom
    (hcupAlpha.2.2 (by norm_num) (by norm_num) V)
    (ahat_V ⊗ₜ[ℤ]
      (eqToHom hgc).hom
        ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) 1).hom
          ((TateCohomology.δ (layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hV) 0).hom
            ((tateProfiniteπ SA.X₃ 0 (le_refl (0 : ℤ)) V).hom
              ((eqToHom hbridge).hom α)))))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at hp
  rw [hahat, hδelt]
  exact hp


/-- **`prop:profinite-cup-compat` (v'-β), UD-free level-compact form** — two-sided
δ-compatibility for the evaluation pairing, free-resolution / torsion-`A''`
branch, POSITIVE regime `1 ≤ m`, with the dual-side connecting map stated
**without any global trivializing subgroup `UD`**.

`SA : 0 → A' → A → A'' → 0` is a free resolution: `A = SA.X₂` and `A' = SA.X₁`
are finitely generated `ℤ`-free and only the kernel-end term `A'' = SA.X₃` is
possibly torsion (finitely generated).  The `C`-hypotheses are level-compactness
(`hClc`) and per-layer universal-norm divisibility (`hDiv`), mirroring the neg
node; the dual objects `(groupCohomology.dualSC SA C).Xₖ = Hom(-,C)` carry their own
level-compactness (`hLCd₁/₂/₃`) plus the continuous-fixed-map (`hcfd`/`hcgd`) and
UN-surjectivity (`hLCsurj`) data of the dual sequence — the exact level-compact
bundle the nonpos engine `thetaDeltaLadderRung` already threads (so
`dual-5-2-2-4-3` can consume this node with no `UD`).  The global dual
short-exactness `hSD : (groupCohomology.dualSC SA C).ShortExact` (concrete content of
`Ext¹_ℤ(A'',C)=0`) is taken directly.

The first-factor connecting map is the UD-free positive-degree discrete
connecting map `tateProfiniteδPosDisc (groupCohomology.dualSC SA C) hSD (…isDiscrete) m hm`
(`1 ≤ m`); the second-factor map is the ordinary integral profinite Tate
connecting map `tateProfiniteδ` of `SA`.  For `1 ≤ m` with `m + q = 2` and all
`α̂ ∈ Ĥ^m(G, Hom(A',C))`, `α ∈ Ĥ^{q-1}(G, A'')`,

  `(δα̂) ∪ α + (-1)^m · (α̂ ∪ (δα)) = 0   in H^{m+q}(G, C) = H²(G, C)`.

The degree bridge `(m+1)+(q-1) = m+q` on the first cup is carried by `eqToHom`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β), UD-free level-compact form
-- (two-sided δ-compatibility, evaluation pairing, free-resolution/torsion-A'' branch,
--  positive regime 1 ≤ m; UD-free discrete dual-side connecting map; target m+q=2)
-- blueprint.tex cf:tate-les-lc (ii)/(iii) / profinite-cohom:tate-les (i ≥ 1)
--  (UD-free discrete positive connecting map of the level-compact dual sequence)
-- blueprint.tex dual:abstract (ii) Step 3 (pos δ-rung coupled cup identity)
-- Length (~47 lines, 33 of code): one `refine` of `profiniteCup_delta_both_posDisc_neg` and the
-- three commuting squares from `evalPairing_pre`, as in `Compat.lean`'s Z-free sibling; the
-- unused port-source hypotheses are marked used. Necessary; not circular.
theorem profiniteCup_compat_evalDelta_divisiblePos_lc
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    -- global dual SES exactness (concrete content of `Ext¹_ℤ(A'',C)=0`; the consumer
    -- `dual-5-2-2-4-3` derives it from `IsPDivisible C p` on the p-primary component)
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    -- free resolution: A = SA.X₂ and A' = SA.X₁ finitely generated ℤ-free; A'' = SA.X₃
    -- finitely generated but only the kernel-end term, possibly torsion (NOT ℤ-free)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    -- C-hypotheses: C level-compact and N_U C divisible for every open normal U
    (hClc : ClassFieldTheory.IsLevelCompact C)
    (hDiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    -- level-compactness / surjectivity data of the DUAL sequence: the exact bundle
    -- the nonpos engine threads.  `hLCd₁/₂/₃` provide the discreteness the UD-free
    -- positive connecting map `tateProfiniteδPosDisc` needs.
    (hLCd₁ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : ClassFieldTheory.IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : ClassFieldTheory.IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : ClassFieldTheory.UNSurjHyp
        (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
          (groupCohomology.dualSC SA C).g)
    -- connecting-map data for the second (original-sequence) factor: trivializing
    -- subgroup fixing SA.
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    -- POSITIVE regime: `1 ≤ m` (the pos δ-rung consumes `m = i-1 ≥ 2`), m + q = 2
    (m q : ℤ) (hmq : m + q = 2) (hm : 1 ≤ m)
    -- the two evaluation cups, at bidegrees (m+1, q-1) and (m, q)
    (cupHat : tateProfinite (groupCohomology.dualSC SA C).X₁ (m + 1) ⊗ tateProfinite SA.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupAlpha : tateProfinite (groupCohomology.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ q ⟶
        tateProfinite C (m + q))
    (hcupHat : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C) (m + 1) (q - 1) cupHat)
    (hcupAlpha : IsProfiniteEvalCupPairing (groupCohomology.dualSC SA C).X₃ SA.X₁ C
        (groupCohomology.evalPairing SA.X₁ C) m q cupAlpha)
    (ahat : tateProfinite (groupCohomology.dualSC SA C).X₃ m)
    (α : tateProfinite SA.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupHat.hom
          (((tateProfiniteδPosDisc (groupCohomology.dualSC SA C) hSD
                hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete m hm).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupAlpha.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite SA.X₁ ((q - 1) + 1) = tateProfinite SA.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α)) = 0 := by
  -- Standing hypotheses of the port-source statement that this proof does not use;
  -- binder names are statement text, so they are kept and marked used here.
  have _ := hX₁free
  have _ := hX₁fin
  have _ := hX₂free
  have _ := hX₂fin
  have _ := hX₃fin
  have _ := hClc
  have _ := hDiv
  have _ := hcfd
  have _ := hcgd
  have _ := hLCsurj
  -- Route-(1) descent (blueprint `dual:abstract` (ii) Step 3 / `prop:profinite-cup-compat`
  -- (v'-β)): instantiate the UD-free whole-module continuous-cochain δ-Leibniz identity
  -- `profiniteCup_delta_both_posDisc_neg` (lc-3-3-1) at `S := groupCohomology.dualSC SA C`,
  -- `T := SA`,
  -- the evaluation pairings `groupCohomology.evalPairing SA.X₂/X₃/X₁ C`, the discreteness data
  -- `hLCd₁/₂/₃.isDiscrete` (in place of a trivializing `US`), the trivializing subgroup
  -- `UA` for `SA`, and the lc-3 cups `cupHat`/`cupAlpha`.  The first-factor connecting
  -- map is thereby the UD-free `tateProfiniteδPosDisc (groupCohomology.dualSC SA C)` — no `UD`, no
  -- dual layer SES.  This mirrors verbatim how the Z-free node
  -- `profiniteCup_compat_evalDelta_divisiblePos` (`Compat.lean`) consumes
  -- `profiniteCup_delta_both`; the three commuting squares are discharged identically
  -- from `evalPairing_pre` and `(dualSC SA C).zero`.
  refine profiniteCup_delta_both_posDisc_neg (groupCohomology.dualSC SA C) SA hSD hSA C
    (groupCohomology.evalPairing SA.X₂ C) (groupCohomology.evalPairing SA.X₃ C)
    (groupCohomology.evalPairing SA.X₁ C)
    ?_ ?_ ?_ hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete UA hA₁ hA₂ hA₃
    m q hmq hm cupHat cupAlpha hcupHat hcupAlpha ahat α
  · -- hann: `((pre SA.g).app C ⊗ SA.f) ≫ evalPairing SA.X₂ C = 0`, from the
    -- complex identity of the dual short complex.
    have hz : (MonoidalClosed.pre SA.g).app C ≫ (MonoidalClosed.pre SA.f).app C = 0 :=
      (groupCohomology.dualSC SA C).zero
    calc MonoidalCategory.tensorHom (groupCohomology.dualSC SA C).f SA.f ≫
          groupCohomology.evalPairing SA.X₂ C
        = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom (𝟙 ((ihom SA.X₂).obj C)) SA.f
              ≫ groupCohomology.evalPairing SA.X₂ C) := by
          rw [← Category.assoc,
            MonoidalCategory.tensorHom_comp_tensorHom]; simp [groupCohomology.dualSC]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
              ≫ groupCohomology.evalPairing SA.X₁ C) := by rw [groupCohomology.evalPairing_pre]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C
              ≫ (MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
                ≫ groupCohomology.evalPairing SA.X₁ C := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      _ = 0 := by rw [hz]; simp
  · -- hleft
    exact groupCohomology.evalPairing_pre C SA.f
  · -- hright
    exact (groupCohomology.evalPairing_pre C SA.g).symm

end CompatEvalDeltaDivisiblePosLC

end ContinuousCohomology
