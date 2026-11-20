/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageInjective


/-!
# General-degree (`n ≥ 1`) kernel-side Mittag-Leffler exactness core

This module states the kernel-side (injective-half, `R¹lim = 0`) Mittag-Leffler
exactness core `layerUniversalNormsRep_homology_toTower_injective` on the
norm-image homology tower.

The statement lives here — rather than in
`ClassFieldTheory.GeneralDegreeNormKernelThread`, where the tower scaffolding
(`layerNormImage_tower_le`, `layerUniversalNorms_le_normImage`,
`layerNormImageTowerIncl`, `layerUniversalNormsToNormImage`) is proved — so that
its intended proof (`class-formations-5-2-2-2-1-1-1-2-1-2-2-1-1`) can consume the
kernel-side fibre-system infrastructure (`normImageHomologyDiagram`,
`layerUniversalNormsCone`, `layerUniversalNormsToLimit`) in
`ClassFieldTheory.NormImageHomologyFibreSystem`, which imports the thread
module.  Declaring the theorem in the thread module would make the cone/diagram
unavailable to the proof (import cycle); this module sits downstream of the fibre
system and so can see them.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Kernel-side Mittag-Leffler exactness on the norm-image homology tower**
(`\label{cf:flexibility}`, varprojlim exactness on compact groups, injective half
`R¹lim = 0`, `i ≤ -2`; `\label{cf:universal-norms-lc}`).

For `A` level-compact, `U : OpenNormalSubgroup G`, and `n ≥ 1`: the induced map
from the limit-level homology carrier `Hₙ(G/U, UN_U A)` into the norm-image
homology tower `V ↦ Hₙ(G/U, N_{U/V} A^V)` has trivial kernel.  Concretely, a class
`z ∈ Hₙ(G/U, UN_U A)` whose image under every tower inclusion
`Hₙ(𝟙, UN_U A ↪ N_{U/V} A^V)` (`layerUniversalNormsToNormImage hVU`) vanishes is
`z = 0`.

This is the exactness twin of the RANGE-side surjectivity core
`layerNormTransitionHomology_thread_descends` and the injective half of the
Mittag-Leffler exactness of the inverse system `V ↦ Hₙ(G/U, N_{U/V} A^V)` indexed
by the cofiltered poset of open normal `V ≤ U`.  It is the genuine analytic
content consumed by the assembly of
`layerUniversalNormsTransitionHomology_ker_descent`.

Proof deferred to `class-formations-5-2-2-2-1-1-1-2-1-2-2-1-1`, which attempts the
formal explicit-limit computation (the degree-`(-1)` `tateNegOneDiag_ker` template)
before invoking `IsLevelCompact A`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem layerUniversalNormsRep_homology_toTower_injective
    [TotallyDisconnectedSpace G] (_hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (z : groupHomology (layerUniversalNormsRep A U) n)
    (_hz : ∀ V : {V : OpenNormalSubgroup G // V ≤ U},
        ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsToNormImage V.property) n :
              groupHomology (layerUniversalNormsRep A U) n ⟶
                groupHomology (layerNormImageRep (A := A) V.property) n)).hom z = 0) :
    z = 0 := by
  -- The comparison map `layerUniversalNormsToLimit U n` into the inverse limit is
  -- injective (the genuine `R¹lim = 0` content, furnished by
  -- `layerUniversalNormsToLimit_injective`).  So it suffices to show the image of
  -- `z` in the limit is `0`, i.e. every projection `limit.π _ V` of it vanishes.
  -- The `V`-leg projection of `layerUniversalNormsToLimit U n` is exactly the tower
  -- inclusion `groupHomology.map (𝟙) (layerUniversalNormsToNormImage V.2) n`
  -- (`limit.lift_π`), whose value at `z` is `_hz V = 0`.
  have hz0 : (layerUniversalNormsToLimit (A := A) U n).hom z = 0 := by
    apply Limits.Concrete.limit_ext (normImageHomologyDiagram (A := A) U n)
    intro V
    have ha :
        layerUniversalNormsToLimit (A := A) U n
            ≫ Limits.limit.π (normImageHomologyDiagram (A := A) U n) V
          = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (layerUniversalNormsToNormImage (A := A) V.property) n := by
      rw [layerUniversalNormsToLimit]
      exact Limits.limit.lift_π (layerUniversalNormsCone (A := A) U n) V
    rw [map_zero]
    change (layerUniversalNormsToLimit (A := A) U n
          ≫ Limits.limit.π (normImageHomologyDiagram (A := A) U n) V).hom z = 0
    rw [ha]
    exact _hz V
  apply layerUniversalNormsToLimit_injective (A := A) _hlc U n
  rw [hz0, map_zero]

end ClassFieldTheory
