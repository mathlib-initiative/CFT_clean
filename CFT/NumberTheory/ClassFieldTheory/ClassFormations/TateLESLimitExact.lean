/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: the cofiltered-limit exactness engine for the finite-layer Tate LES

This module provides the reusable **abstract exactness combinator** consumed by
the three level-compact Tate LES exactness theorems (`tateLES_exact_at_A` /
`_at_A''` / `_at_A'`, tasks `class-formations-6-2-2`, `-6-2-3`, `-6-2-4`) of
`\label{cf:tate-les-lc}`(i).

## Abstract combinator

`ClassFieldTheory.shortComplex_limit_exact_of_finite` : a cofiltered limit of
short complexes of `ModuleCat.{u} R` whose left-hand diagram is termwise
**finite** and which are exact at the middle, has an exact limit short complex.

For the level-compact Tate application the layer objects are the **finite** Tate
groups `Θⁱ(G/U, ·(U))` — each `tateProfiniteDiagram` object is `Finite` (see
`CFT/ProfiniteCohomology/Tate.lean`, `finite_tateProfiniteLayer`) — so the
Mittag-Leffler / topological Kőnig condition is automatic and the combinator is
stated with the compactness/Hausdorffness/continuity hypotheses discharged from
that layer finiteness.

The proof reduces the finite case to the general compact-Hausdorff engine
`ContinuousCohomology.shortComplex_limit_exact_of_compact`
(`CFT/ProfiniteCohomology/CompactTateLimitExact.lean`): equip each layer with the
**discrete** topology `⊥`, under which a finite type is compact
(`Finite.compactSpace`), Hausdorff (`DiscreteTopology.toT2Space`), and every map
out of it is continuous (`continuous_bot`).

The finite-layer input assembly (packaging the residual `unSurjColumn` short exact
sequences + the ordinary Tate LES `foundations:tate-les` into a cofiltered system
of exact short complexes over the `NormImageSurjAt` cofinal subcategory) is the
deliverable of the follow-up task `class-formations-6-2-1-1`.

-- blueprint.tex cf:tate-les-lc (i) (cofiltered-limit exactness engine)
-- blueprint.tex cf:universal-norms-lean (Mittag-Leffler via finiteness)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

variable {J : Type u} [SmallCategory J] [IsCofiltered J]
variable {R : Type u} [Ring R]
variable {F₁ F₂ F₃ : J ⥤ ModuleCat.{u} R}
variable (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃)

/-- **Finite-layer cofiltered-limit exactness** (blueprint.tex `cf:tate-les-lc`(i),
the exactness engine).

Given natural transformations `α : F₁ ⟶ F₂`, `β : F₂ ⟶ F₃` between diagrams of
`R`-modules over a cofiltered index category `J`, with `α ≫ β = 0`, if

* each left term `F₁.obj V` is **finite** (`[∀ V, Finite (F₁.obj V)]`); and
* each short complex `ShortComplex.mk (α.app V) (β.app V) …` is exact at the
  middle,

then the limit short complex `ShortComplex.mk (limMap α) (limMap β) …` is exact
at the middle.

This is the finiteness-discharged specialization of
`ContinuousCohomology.shortComplex_limit_exact_of_compact`: the
compactness / Hausdorffness / continuity hypotheses of the compact engine are all
supplied from the discrete topology `⊥` on the (finite) layers.  It is the form
consumed by the level-compact Tate LES, whose layer objects `Θⁱ(G/U, ·(U))` are
finite. -/
-- blueprint.tex cf:tate-les-lc (i) (cofiltered-limit exactness engine)
theorem shortComplex_limit_exact_of_finite
    [∀ V : J, Finite (F₁.obj V)]
    (hαβ : α ≫ β = 0)
    (hexact : ∀ V : J,
      (ShortComplex.mk (α.app V) (β.app V)
        (by rw [← NatTrans.comp_app, hαβ, zero_app])).Exact) :
    (ShortComplex.mk (limMap α) (limMap β)
      (ContinuousCohomology.limMap_comp_eq_zero' α β hαβ)).Exact := by
  refine ContinuousCohomology.shortComplex_limit_exact_of_compact α β
    (fun _ => (⊥ : TopologicalSpace _)) (fun _ => (⊥ : TopologicalSpace _))
    ?_ ?_ ?_ ?_ ?_ hαβ hexact
  · intro V
    let : TopologicalSpace ↑(F₁.obj V) := ⊥
    exact Finite.compactSpace
  · intro V
    let : TopologicalSpace ↑(F₁.obj V) := ⊥
    have : DiscreteTopology ↑(F₁.obj V) := ⟨rfl⟩
    exact DiscreteTopology.toT2Space
  · intro V
    let : TopologicalSpace ↑(F₂.obj V) := ⊥
    have : DiscreteTopology ↑(F₂.obj V) := ⟨rfl⟩
    exact DiscreteTopology.toT2Space
  · intro V W f; exact continuous_bot
  · intro V; exact continuous_bot

end ClassFieldTheory
