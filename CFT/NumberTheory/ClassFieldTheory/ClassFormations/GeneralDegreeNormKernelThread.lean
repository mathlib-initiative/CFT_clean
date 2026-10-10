/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeNormImageFactor

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompact


/-!
# General-degree (`n ≥ 1`) kernel-side Mittag-Leffler exactness on the norm-image
homology tower

This module is the **kernel-side (injective-half, `R¹lim = 0`) analytical core**
on the decreasing norm-image coefficient filtration `V ↦ N_{U/V} A^V ⊆ A^U`, the
exactness twin of the RANGE-side surjectivity core
`layerNormTransitionHomology_thread_descends`
(`GeneralDegreeHomologyDescent.lean`), for `n ≥ 1` (`[NeZero n]`, Tate degree
`i = Int.negSucc n ≤ -2`).

It is phrased *purely on the norm-image tower* over a fixed `U`:

* the decreasing coefficient filtration `V ↦ N_{U/V} A^V = LinearMap.range
  (layerNormTransition hVU)` of `G/U`-subrepresentations of `A^U`
  (`layerNormImageRep hVU`, `GeneralDegreeNormImageFactor.lean`), whose
  intersection over `V ≤ U` is `layerUniversalNorms A U = ⋂_{V≤U} N_{U/V} A^V`
  (`mem_layerUniversalNorms`);
* the limit-carrier inclusions `UN_U(A) ↪ N_{U/V} A^V`
  (`layerUniversalNormsToNormImage`), induced by the containment
  `layerUniversalNorms A U ≤ N_{U/V} A^V`;
* and the tower transition inclusions `N_{U/W} A^W ↪ N_{U/V} A^V` for `W ≤ V`
  (`layerNormImageTowerIncl`), induced by norm transitivity
  `N_{U/W} = N_{U/V} ∘ N_{V/W}` (`layerNormImage_tower_le`).

The genuinely non-formal deliverable is `layerUniversalNormsRep_homology_toTower_injective`:
for level-compact `A`, the induced map from the limit-level homology carrier
`Hₙ(G/U, UN_U A)` into the norm-image homology tower `V ↦ Hₙ(G/U, N_{U/V} A^V)`
has trivial kernel — a class in `Hₙ(G/U, UN_U A)` that dies in every tower level
`Hₙ(G/U, N_{U/V} A^V)` is `0`.  This is the `R¹lim = 0` / "varprojlim is exact on
compact groups" half of `\label{cf:flexibility}` (`i ≤ -2`), transported to the
degree-`n` homology carrier, and is consumed (via the inclusion-compatibility
square `layerUniversalNormsSubtype_transition_square` and the range per-`V`
factorisation) by the assembly task discharging
`layerUniversalNormsTransitionHomology_ker_descent`.

Per the degree-`(-1)` template (`tateNegOneDiag_ker`, `UniversalNormLimits.lean`,
where the KERNEL is computed FORMALLY on the explicit inverse-limit objects while
König enters only in the surjectivity), the proof may be substantially formal once
the tower is in place — hence its proof is deferred to its own child task, which
is to attempt the formal explicit-limit computation before invoking compactness.
The *statement* of that core (`layerUniversalNormsRep_homology_toTower_injective`)
now lives DOWNSTREAM in `ClassFieldTheory.GeneralDegreeNormKernelInjective`, so
that its proof can consume the kernel-side fibre-system cone/diagram
(`NormImageHomologyFibreSystem.lean`, which imports this module).

## Status

This file *proves* the tower scaffolding (`layerNormImage_tower_le`,
`layerUniversalNorms_le_normImage`, and the two inclusion morphisms). The kernel
ML core is stated (proof deferred) in `GeneralDegreeNormKernelInjective.lean`.

## Reuse

`layerNormImageRep`, `layerNormImageSubtype`, `layerNormImage_le_comap`
(`GeneralDegreeNormImageFactor.lean`); `layerNormTransition`,
`layerNormTransition_comp` (`UniversalNormLimits.lean`); `layerUniversalNorms`,
`mem_layerUniversalNorms`, `layerUniversalNormsRep`, `layerUniversalNormsSubtype`
(`LayerUniversalNorms.lean`); `IsLevelCompact` (`LevelCompact.lean`);
`Rep.subrepresentation`, `Rep.ofHom`, `Submodule.inclusion`, `groupHomology.map`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Norm-image tower monotonicity** (`\label{cf:flexibility}`, `i ≤ -2`).  For a
tower `W ≤ V ≤ U` of open normal subgroups, the finite norm images decrease:
`N_{U/W} A^W ⊆ N_{U/V} A^V`.  This is norm transitivity
`N_{U/W} = N_{U/V} ∘ N_{V/W}` (`layerNormTransition_comp`): a class `N_{U/W} b`
is `N_{U/V}` of `N_{V/W} b`. -/
-- blueprint.tex cf:flexibility (norm-image tower is decreasing, i ≤ -2)
theorem layerNormImage_tower_le {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    LinearMap.range (layerNormTransition (A := A) (hWV.trans hVU)) ≤
      LinearMap.range (layerNormTransition (A := A) hVU) := by
  rintro _ ⟨b, rfl⟩
  exact ⟨layerNormTransition (A := A) hWV b, layerNormTransition_comp hWV hVU b⟩

/-- **The limit carrier lies inside every norm-image tower level**
(`\label{cf:universal-norms-lc}`, `i ≤ -2`).  For `V ≤ U` open normal,
`UN_U(A) = layerUniversalNorms A U ⊆ N_{U/V} A^V`, since `UN_U(A)` is by
definition the intersection of the `N_{U/V} A^V` over `V ≤ U`
(`mem_layerUniversalNorms`). -/
-- blueprint.tex cf:universal-norms-lc (`UN_U(A) ⊆ N_{U/V} A^V`)
theorem layerUniversalNorms_le_normImage {V U : OpenNormalSubgroup G} (hVU : V ≤ U) :
    layerUniversalNorms A U ≤ LinearMap.range (layerNormTransition (A := A) hVU) := by
  intro a ha
  exact (mem_layerUniversalNorms.mp ha) ⟨V, hVU⟩

/-- **The norm-image tower transition inclusion** (`\label{cf:flexibility}`,
`i ≤ -2`): the `G/U`-subrepresentation inclusion `N_{U/W} A^W ↪ N_{U/V} A^V` for
`W ≤ V ≤ U`, induced by `layerNormImage_tower_le`. -/
-- blueprint.tex cf:flexibility (norm-image tower transition inclusion, i ≤ -2)
noncomputable def layerNormImageTowerIncl {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    layerNormImageRep (A := A) (hWV.trans hVU) ⟶ layerNormImageRep (A := A) hVU :=
  Rep.ofHom ⟨Submodule.inclusion (layerNormImage_tower_le hWV hVU), fun _ => rfl⟩

attribute [implicit_reducible] layerNormImageTowerIncl

/-- **The limit-carrier-to-tower inclusion** (`\label{cf:universal-norms-lc}`,
`i ≤ -2`): the `G/U`-subrepresentation inclusion `UN_U(A) ↪ N_{U/V} A^V` for
`V ≤ U`, induced by `layerUniversalNorms_le_normImage`. -/
-- blueprint.tex cf:universal-norms-lc (`UN_U(A) ↪ N_{U/V} A^V` as `G/U`-modules)
noncomputable def layerUniversalNormsToNormImage {V U : OpenNormalSubgroup G} (hVU : V ≤ U) :
    layerUniversalNormsRep A U ⟶ layerNormImageRep (A := A) hVU :=
  Rep.ofHom ⟨Submodule.inclusion (layerUniversalNorms_le_normImage hVU), fun _ => rfl⟩

attribute [implicit_reducible] layerUniversalNormsToNormImage

end ClassFieldTheory
