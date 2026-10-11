/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.Topology.Algebra.OpenSubgroup
public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompact


/-!
# Part 9: Universal norms

This module introduces the universal-norm subgroups of Part 9 of the blueprint
(`\label{cf:universal-norms}`): for a discrete `G`-module `C` over a profinite
group `G`, the finite-layer norm images / kernels / augmentation submodules and
their limits, the group of **universal norms** `N_G C` chief among them.

Throughout `G` is a profinite group (`IsTopologicalGroup G`, `CompactSpace G`,
`T2Space G`, `TotallyDisconnectedSpace G` are the usual axioms; here we only need
`IsTopologicalGroup` + `CompactSpace` to know each `G ⧸ U` is finite) and
`C : Rep k G` a discrete `G`-module; `U, V` range over the *open normal*
subgroups `OpenNormalSubgroup G`.

## Main definitions

* `ClassFieldTheory.layerNorm A U` — the finite-layer norm
  `N_{G/U} : C^U → C^U`, i.e. `Representation.norm` of the `G ⧸ U`-representation
  `C^U = Rep.quotientToInvariants A U`. Its image lies in `C^G`.
  -- blueprint.tex cf:universal-norms (the norms `N_{G/U}`)

* `ClassFieldTheory.normImage A U : Submodule k C` — the norm image
  `N_{G/U} C^U ⊆ C^G ⊆ C`.
  -- blueprint.tex cf:universal-norms (`N_{G/U}C^U`)

* `ClassFieldTheory.normKer A U`, `ClassFieldTheory.augSub A U` — the norm
  kernel `{}_{N_{G/U}}C^U = ker N_{G/U}` and the augmentation submodule
  `I_{G/U}C^U = ⟨σ·a - a⟩`, both `⊆ C^U`, with `augSub ≤ normKer`
  (`augSub_le_normKer`).
  -- blueprint.tex cf:universal-norms (`{}_{N_{G/U}}C^U`, `I_{G/U}C^U`)

* `ClassFieldTheory.universalNorms A : Submodule k C` — the group of
  **universal norms** `N_G C = ⋂_U N_{G/U}C^U`.
  -- blueprint.tex cf:universal-norms (`N_G C`)

## Deferred

The degree-`(-1)` limits `𝔫_G C = varprojlim_U {}_{N_{G/U}}C^U`,
`I_G C = varprojlim_U I_{G/U}C^U` (inverse limits along the *norm* transition maps
`N_{U/V}`, not inclusions), and the level-compact identifications
`Θ⁰(G,C) ≅ C^G/N_G C`, `Θ⁻¹(G,C) ≅ 𝔫_G C/I_G C`, and surjectivity of
`varprojlim_{U,N} C^U → N_G C` (`cf:universal-norms-lc`) require the
norm-transition inverse-limit infrastructure and the profinite Tate object
`Θ^i(G,C)` (`profinite-cohom:tate-profinite`); these are scaffolded in the
follow-up task `class-formations-1-1`.

## Reuse

`skeleton.md` tags `cf:universal-norms` as `build`. We reuse
`Representation.norm` (`Mathlib/RepresentationTheory/Basic.lean`) for the layer
norm, `Rep.quotientToInvariants` for `C^U` as a `G ⧸ U`-representation,
`Representation.Coinvariants.ker` for the augmentation submodule (the same
`I_G` used elsewhere in the project), and the finiteness of `G ⧸ U`
(`OpenSubgroup`'s `Finite (G ⧸ U.toSubgroup)` instance for compact `G`).
-/

@[expose] public section

open Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- `G ⧸ U` is finite for an open subgroup `U` of a compact topological group,
hence carries a (noncomputable) `Fintype` instance used to form the norm. -/
noncomputable instance fintypeQuotient (U : OpenNormalSubgroup G) :
    Fintype (G ⧸ U.toSubgroup) :=
  Fintype.ofFinite _

/-- The finite-layer **norm** `N_{G/U} : C^U → C^U`, the `Representation.norm` of
the finite `G ⧸ U`-representation `C^U = Rep.quotientToInvariants A U`. Its image consists of
`G`-invariants (elements of `C^G`). -/
-- blueprint.tex cf:universal-norms (the norm `N_{G/U} : C^U → C^G`)
@[implicit_reducible]
noncomputable def layerNorm (A : Rep k G) (U : OpenNormalSubgroup G) :
    Module.End k (Rep.quotientToInvariants A U.toSubgroup) :=
  Representation.norm (Rep.quotientToInvariants A U.toSubgroup).ρ

/-- The norm image `N_{G/U} C^U`, as a submodule of the ambient module `C` (it
lies in `C^G ⊆ C`). -/
-- blueprint.tex cf:universal-norms (`N_{G/U}C^U ⊆ C^G`)
@[implicit_reducible]
noncomputable def normImage (A : Rep k G) (U : OpenNormalSubgroup G) : Submodule k A :=
  (LinearMap.range (layerNorm A U)).map
    (invariants (A.ρ.comp U.toSubgroup.subtype)).subtype

/-- The norm kernel `{}_{N_{G/U}}C^U = ker N_{G/U}`, as a submodule of `C^U`. -/
-- blueprint.tex cf:universal-norms (`{}_{N_{G/U}}C^U`)
noncomputable def normKer (A : Rep k G) (U : OpenNormalSubgroup G) :
    Submodule k (Rep.quotientToInvariants A U.toSubgroup) :=
  LinearMap.ker (layerNorm A U)

attribute [implicit_reducible] normKer

-- Transparent wrapper (`Representation.Coinvariants.ker` of the layer action).
/-- The augmentation submodule `I_{G/U}C^U = ⟨σ·a - a⟩`, as a submodule of `C^U`.
This is `Representation.Coinvariants.ker` of the `G ⧸ U`-representation `C^U`,
the same object used for the coinvariants `(C^U)_{G/U}`. -/
-- blueprint.tex cf:universal-norms (`I_{G/U}C^U = ∑_σ (σ-1)C^U`)
@[implicit_reducible]
noncomputable def augSub (A : Rep k G) (U : OpenNormalSubgroup G) :
    Submodule k (Rep.quotientToInvariants A U.toSubgroup) :=
  Representation.Coinvariants.ker (Rep.quotientToInvariants A U.toSubgroup).ρ

/-- The augmentation submodule sits inside the norm kernel: `N_{G/U}(σ·a - a) = 0`.
-- blueprint.tex cf:universal-norms (`I_{G/U}C^U ⊆ {}_{N_{G/U}}C^U`) -/
theorem augSub_le_normKer (A : Rep k G) (U : OpenNormalSubgroup G) :
    augSub A U ≤ normKer A U := by
  rw [augSub, normKer, layerNorm, Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨g, a, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Representation.norm_self_apply,
    sub_self]

/-- The group of **universal norms** `N_G C = ⋂_U N_{G/U}C^U`, the intersection
(equivalently the inverse limit along the inclusions `N_{G/V}C^V ⊆ N_{G/U}C^U`
for `V ⊆ U`) of the norm images over all open normal `U ⊴ G`. It is a submodule
of `C` contained in `C^G`. -/
-- blueprint.tex cf:universal-norms (`N_G C = ⋂_U N_{G/U}C^U = varprojlim_U N_{G/U}C^U`)
@[implicit_reducible]
noncomputable def universalNorms (A : Rep k G) : Submodule k A :=
  ⨅ U : OpenNormalSubgroup G, normImage A U

/-- Membership in the universal norms: `a ∈ N_G C` iff `a` is a norm from every
finite layer. -/
theorem mem_universalNorms {A : Rep k G} {a : A} :
    a ∈ universalNorms A ↔ ∀ U : OpenNormalSubgroup G, a ∈ normImage A U := by
  simp [universalNorms, Submodule.mem_iInf]

/-- **Finite-layer Tate group in degree `0`.** `Θ⁰(G/U, C^U) = C^G / N_{G/U}C^U`,
rendered as the quotient of `C^G = invariants A.ρ` by the norm image. The
finite-layer short exact sequence
`0 → N_{G/U}C^U → C^G → Θ⁰(G/U,C^U) → 0` is the defining quotient sequence of
`layerTateZero`; its limit over `U` gives `Θ⁰(G,C)` (see `class-formations-1-1`).
-- blueprint.tex cf:universal-norms-limit (SES `0 → N_{G/U}C^U → C^G → Θ⁰ → 0`) -/
noncomputable abbrev layerTateZero (A : Rep k G) (U : OpenNormalSubgroup G) : Type u :=
  (invariants A.ρ) ⧸
    (normImage A U).comap (invariants A.ρ).subtype

/-- **Finite-layer Tate group in degree `-1`.**
`Θ⁻¹(G/U, C^U) = {}_{N_{G/U}}C^U / I_{G/U}C^U`, the quotient of the norm kernel by
the augmentation submodule (well defined by `augSub_le_normKer`). The finite-layer
short exact sequence `0 → I_{G/U}C^U → {}_{N_{G/U}}C^U → Θ⁻¹(G/U,C^U) → 0` is the
defining quotient sequence; its limit over `U` gives `Θ⁻¹(G,C)`.
-- blueprint.tex cf:universal-norms-limit (SES `0 → I_{G/U}C^U → {}_{N_{G/U}}C^U → Θ⁻¹ → 0`) -/
noncomputable abbrev layerTateNegOne (A : Rep k G) (U : OpenNormalSubgroup G) : Type u :=
  (normKer A U) ⧸ (augSub A U).comap (normKer A U).subtype

/-- The finite-layer norm `N_{G/U} : C^U → C^U` is continuous for the
level-compact topology on `C^U`.  It is a finite sum of the action maps
`σ·(-) : C^U → C^U` (`sigmaMap`), each continuous by `continuous_sigmaMap`, and a
finite sum of continuous maps is continuous.  Stated here in the low shared
module so both `UNFibreSystem` (via `flexFactorTopology`, which is
`@[reducible]`-defeq to `hlc.topology`) and `InvariantsCompact` reuse one copy. -/
-- blueprint.tex cf:universal-norms-lc (continuity of the layer norm N_{G/U})
theorem layerNorm_continuous {A : Rep k G} (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (hlc.topology U.toOpenSubgroup) (hlc.topology U.toOpenSubgroup)
      (layerNorm A U) := by
  let := hlc.topology U.toOpenSubgroup
  have := hlc.topologicalAddGroup U.toOpenSubgroup
  have hfun : (⇑(layerNorm A U)) =
      fun a => ∑ g : G ⧸ U.toSubgroup, (Rep.quotientToInvariants A U.toSubgroup).ρ g a := by
    funext a
    simp [layerNorm, Representation.norm, LinearMap.sum_apply]
  rw [hfun]
  refine continuous_finsetSum _ (fun g _ => ?_)
  -- pick a representative `σ` of `g` and identify the action with `sigmaMap A σ`
  obtain ⟨σ, hg⟩ : ∃ σ : G, (σ : G ⧸ U.toSubgroup) = g := ⟨g.out, g.out_eq⟩
  have hσ : ∀ v : G, v ∈ U.toOpenSubgroup → σ⁻¹ * v * σ ∈ U.toOpenSubgroup := by
    intro v hv
    have := (inferInstance : U.toSubgroup.Normal).conj_mem v hv σ⁻¹
    simpa using this
  have hcont := hlc.continuous_sigmaMap U.toOpenSubgroup U.toOpenSubgroup σ hσ
  refine hcont.congr (fun a => ?_)
  apply Subtype.ext
  rw [← hg, sigmaMap_apply]
  rfl

end ClassFieldTheory
