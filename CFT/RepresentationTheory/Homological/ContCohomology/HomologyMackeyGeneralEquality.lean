/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyBaseEquality

-- `HomologyMackeySides` was de-entangled from `CorLayerCoeffTransport` (it now imports
-- `TransportTailNormalForm`); this file uses `corLayerCoeff_homology_transport_tail`
-- (and siblings) directly, so it must import `CorLayerCoeffTransport` explicitly rather
-- than relying on the (removed) transitive edge.  Acyclic: `CorLayerCoeffTransport`
-- does not import this module.
public import CFT.RepresentationTheory.Homological.ContCohomology.CorLayerCoeffTransport


/-!
# General-`n` equality of the two homology Mackey sides (assembly)

FINAL ASSEMBLY of the general-degree homology dimension-shift, the homology
**dual** of `TateCohomology.res_cor_eq_sum_dcTerm`
(`Foundations/ChangeCompat.lean:1236`).

Fix a finite group `G`, `A : Rep k G`, a normal subgroup `U ⊴ G`, and a subgroup
`K ≤ G`; write `C := Rep.res K.subtype A`, `U' := U.subgroupOf K`, and
`T := fixedRep C U' = C^{U'}`.  This module delivers the general-degree equality of
the two homology-level Mackey morphisms

```
homologyMackeyInvariantsSide A U K n = homologyMackeyCoinvariantsSide A U K n
```

on `Hₙ(K⧸U', C^{U'})`.

## Corrected assembly route (EXACT iso transport — no dimension shift through `F`)

The old target-δ apparatus is GONE: the connecting map that the previous route
attached on the right of the two goal morphisms would have had to be the
connecting map of a shiftDown short exact sequence *pushed through the non-exact
functor* `F = res_K ⋙ invariants^{U'}` — which does not exist (route decision
`profinite-cohom-homology-mackey-assembly-honest-ses-5`).  The four
`shiftDownIter_map_*_shortExact` families and the target-δ mono
`mono_homologyTargetShiftDownIter_δ` that rested on that nonexistent map are all
DELETED.

Instead the equality is proved **degree-uniformly** by transporting across the
EXACT isomorphisms that already occur inside the two Mackey-side definitions
(`HomologyMackeySides.lean`).  Both sides are composites of an iso/degree-uniform
natural factors; the homology-level coefficient transport
`corLayerCoeff_homology_transport` (`CorLayerCoeffTransport.lean`) equates
them for every `n ≠ 0`, and the base-degree instance
`homologyMackeyInvariantsSide_zero_eq_coinvariantsSide`
(`HomologyMackeyBaseEquality.lean`) closes `n = 0`:

* `homologyMackeyInvariantsSide` unfolds *definitionally* to the LHS of
  `corLayerCoeff_homology_transport` (`deflationHomology ≫ homologyRes ≫
  (groupHomologyIsoOfCompatiblePair …).inv ≫ map fixedInclRes`);
* `homologyMackeyCoinvariantsSide = coinvTransportPrefix ≫
  corLayerCoeffHomologyTransport`, whose prefix
  `coinflationHomology A U n ≫ transportTailPrefix A U K n ≫ indIso.hom`
  becomes, after the coefficient naturality `coinflationHomology_naturality`
  (`Deflation.lean`), *exactly* the four leading factors of the RHS of
  `corLayerCoeff_homology_transport`.

Every transport factor here is a Shapiro/base-change/relabel **iso** or an
already-degree-uniform natural map (`coinflationHomology`, `groupHomology.map`,
`groupHomology.indIso`); none requires a shiftDown SES to remain exact under a
non-exact functor.  So the two sides become equal in *every* degree.

FAITHFULNESS (binding): the double-coset/Mackey correction is carried inside the
two Mackey sides throughout; it is **not** collapsed to a `Rep`-level / norm-iso
identity (all such collapses are refuted — parent chain notes, sessions 12–13).

## Reuse

`homologyMackeyInvariantsSide` / `homologyMackeyCoinvariantsSide` /
`coinvTransportPrefix` (`HomologyMackeySides.lean`);
`corLayerCoeff_homology_transport` / `transportTailPrefix`
(`CorLayerCoeffTransport.lean`); `coinflationHomology_naturality`
(`Deflation.lean`); the base equality
`homologyMackeyInvariantsSide_zero_eq_coinvariantsSide`
(`HomologyMackeyBaseEquality.lean`).

-- blueprint.tex profinite-cohom:functor-limit (b) (general-`n` Mackey side equality)
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-6-4): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied locally via Fintype.ofFinite (the proof-internal
-- letI Fintype.ofFinite instances remain compatible).  The source's file-level
-- `attribute [local instance] Fintype.ofFinite` is forbidden by the port standard (rule 1);
-- this named `local instance` replaces it.
noncomputable local instance instFintypeOfFiniteHomologyMackeyGeneralEquality (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U] (K : Subgroup G) [Finite K]

/-! ### The general-`n` equality (EXACT iso transport) -/

-- blueprint.tex profinite-cohom:functor-limit (b) — nonzero-degree Mackey side equality
/-- **Nonzero-degree equality of the two homology Mackey sides.**  The genuinely
homological instance of the equality, deferred as a strictly-smaller obligation.

INTENDED ROUTE (paper-verified, high confidence — see child task
`profinite-cohom-homology-mackey-assembly-honest-ses-4-1`): `homologyMackeyInvariantsSide`
unfolds (delta only, `functor.map` form) to the LHS of `corLayerCoeff_homology_transport`,
whose RHS matches `homologyMackeyCoinvariantsSide` after sliding the coinflation norm
across the adjunction unit `indUnitCoeff A K` (`coinflationHomology_naturality`) and
folding the `transportTailPrefix` factors (`transportTailPrefix_eq_functor_map`).

OBSTRUCTION (recorded so the child does not rediscover it): every Lean formulation of
that slide that mentions the *split* transport RHS composite —
`map(id G)(indUnit) ≫ coinflation(ind) ≫ map(id)(quotIndIso) ≫ indIso ≫ corLayer` —
re-derives the `transportTailPrefix` base-change `Functor.map_comp`/`whnf` seam over the
induced/coinvariants coefficient objects, which exceeds the 800000-heartbeat ceiling
*even to elaborate the statement*.  This is a formulation refactor (ELABORATION.md), NOT
a heartbeat bump.  The statement here is stated purely via the two Mackey sides (cheap)
so the residual obstruction is isolated to the child's proof. -/
theorem homologyMackeyInvariantsSide_eq_coinvariantsSide_ne_zero (n : ℕ) [NeZero n] :
    homologyMackeyInvariantsSide A U K n = homologyMackeyCoinvariantsSide A U K n := by
  -- Supply the instances `corLayerCoeff_homology_transport_tail` /
  -- `coinvTransportPrefix` require, with the SAME witnesses those declarations bake in
  -- (`Classical.decEq`/`Classical.decRel`, `Fintype.ofFinite`).  Use `letI` (NOT `haveI`):
  -- `haveI` forgets its body, so the `groupHomology.indIso` `DecidableEq (G⧸U)` argument
  -- would be an opaque local, not defeq to the `Classical.decEq (G⧸U)` that
  -- `coinvTransportPrefix` inlines — forcing an expensive whnf on the closing `rfl`.
  let : DecidableEq G := Classical.decEq _
  let : DecidableEq (G ⧸ U) := Classical.decEq _
  let : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
  let : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  let : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
  -- Unfold the invariants side by its equation lemma (delta only, `functor.map` form kept);
  -- the goal is thereby stated between the RAW transport composites, NEVER the split RHS of
  -- `corLayerCoeff_homology_transport` (which re-derives the expensive
  -- `transportTailPrefix` base-change seam over the induced/coinvariants objects).
  rw [homologyMackeyInvariantsSide]
  -- Unfold the coinvariants side by simp-delta (cheap; a `rfl` conversion here forces an
  -- expensive `transportTailPrefix` whnf over the induced/coinvariants objects and times
  -- out).  `simp only` uses the definitional equation lemmas, no full defeq check.
  simp only [homologyMackeyCoinvariantsSide, coinvTransportPrefix]
  -- `deflationHomology A U n` is `coinflation ≫ map (coeffNorm)` (`deflationHomology_eq`,
  -- then `functor_map` on that first factor only), exposing the shared coinflation prefix.
  -- Slide the invariants coefficient chain (past the shared coinflation) onto the
  -- coinvariants-side `transportTailPrefix ≫ indIso ≫ corLayer` normal form via the
  -- already-proved tail identity — this MENTIONS only `transportTailPrefix`, never the
  -- split `map(id)(indUnit) ≫ coinflation(ind) ≫ map(id)(quotIndIso)` composite.
  rw [deflationHomology_eq, groupHomology.functor_map]
  exact (Category.assoc _ _ _).trans <|
    (congrArg (coinflationHomology A U n ≫ ·)
      (corLayerCoeff_homology_transport_tail A U K n)).trans (Category.assoc _ _ _).symm

-- blueprint.tex profinite-cohom:functor-limit (b) — general-`n` Mackey side equality
/-- **General-`n` equality of the two homology Mackey sides.**  The
restriction-of-`G⧸U`-norm side and the `U'`-norm-of-restriction side agree in every
homological degree `n` on `Hₙ(K⧸U', C^{U'})`.

Proved by EXACT iso transport (NOT by a dimension shift through the non-exact
functor `F = res_K ⋙ invariants^{U'}`): the base degree `n = 0` is the module-level
Mackey-matching instance `homologyMackeyInvariantsSide_zero_eq_coinvariantsSide`, and
every `n ≠ 0` is `homologyMackeyInvariantsSide_eq_coinvariantsSide_ne_zero` (the
coinflation-norm slide across the coefficient transport `corLayerCoeff_homology_transport`).
This assembly consumes NO shiftDown SES pushed through a non-exact functor — the refuted
target-δ apparatus is gone.  No hypotheses beyond the finite ambient group and
`[U.Normal]`. -/
theorem homologyMackeyInvariantsSide_eq_coinvariantsSide (n : ℕ) :
    homologyMackeyInvariantsSide A U K n = homologyMackeyCoinvariantsSide A U K n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- Base degree: the `H0Iso`/module-level Mackey matching instance.
    exact homologyMackeyInvariantsSide_zero_eq_coinvariantsSide A U K
  · -- `n ≠ 0`: the coinflation-norm slide across the exact coefficient transport.
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    exact homologyMackeyInvariantsSide_eq_coinvariantsSide_ne_zero A U K n

end ContinuousCohomology
