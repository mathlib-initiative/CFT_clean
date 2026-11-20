/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate


/-!
# Part 9: Definitional infrastructure for the level-compact Tate LES / flexibility

This module packages the *flexible submodule family* of the flexibility lemma
(`\label{cf:flexibility}`, blueprint.tex ~7358–7368) as a residual quotient
representation.

For a level-compact `G`-module `A` (over a profinite group `G`) the flexibility
lemma allows the Tate groups `Θ^i(G,A)` (`i ≤ -1`) to be computed as an inverse
limit `varprojlim_U Θ^i(G/U, A(U))` over any *flexible family* of closed
`G`-submodules `A(U) ⊆ A^U` satisfying

* `A(U)` is a closed `G`-submodule of `A^U` — encoded here as `G/U`-invariance
  of `A(U) ⊆ A^U` (the `invt` field), which is exactly what lets the residual
  `G/U`-action restrict to `A(U)`;
* `\UN_U(A) ⊆ A(U)`, i.e. the per-layer universal norms `layerUniversalNorms A U`
  lie in `A(U)` (`layerUniversalNorms_le`);
* `Norm_{U/V}(A(V)) ⊆ A(U)` for `V ⊆ U`, i.e. the norm transition map
  `layerNormTransition` carries `A(V)` into `A(U)` (`transition_le`).

## Main definitions

* `ClassFieldTheory.FlexibleFamily A` — a bundled flexible family of closed
  `G`-submodules `A(U) ⊆ A^U` as above.
  -- blueprint.tex cf:flexibility (the family `A(U)`)

* `ClassFieldTheory.FlexibleFamily.residualRep F U : Rep k (G ⧸ U)` — the
  submodule `A(U)` packaged as the residual `G/U`-representation obtained by
  restricting the `G/U`-action on `A^U = Rep.quotientToInvariants A U` to `A(U)`.
  -- blueprint.tex cf:flexibility (`A(U)` as a `G/U`-module)

## Reuse

`skeleton.md` tags the flexibility node as `build`. We reuse
`Representation.subrepresentation` / `Rep.subrepresentation`
(`Mathlib/RepresentationTheory/…`) for the residual representation, together with
`Representation.mem_invtSubmodule` and `Module.End.mem_invtSubmodule` to convert
the `G/U`-invariance field into the `le_comap` hypothesis. The layer objects
`Rep.quotientToInvariants`, `layerNorm`, `layerNormTransition` come from Part 9's existing
`UniversalNorms` / `UniversalNormLimits`.
-/

@[expose] public section

open Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- A **flexible family** of closed `G`-submodules `A(U) ⊆ A^U` for a
level-compact `G`-module `A`, as in the flexibility lemma
`\label{cf:flexibility}`.

The four fields encode, faithfully:
* `sub U` — the submodule `A(U) ⊆ A^U` (`A^U = Rep.quotientToInvariants A U`);
* `invt U` — `A(U)` is a closed `G`-submodule of `A^U`, i.e. it is invariant
  under the residual `G/U`-action, so that action restricts to `A(U)`;
* `layerUniversalNorms_le U` — `\UN_U(A) ⊆ A(U)`: the per-layer universal norms
  `layerUniversalNorms A U` lie in `A(U)` (the blueprint-faithful flexibility
  hypothesis, blueprint.tex ~7358–7361 "\UN{U}{A} ⊆ A(U)");
* `transition_le h` — `Norm_{U/V}(A(V)) ⊆ A(U)` for `V ⊆ U`: the norm transition
  `layerNormTransition h` carries `A(V)` into `A(U)`. -/
-- blueprint.tex cf:flexibility (Prop, blueprint.tex ~7358–7368)
structure FlexibleFamily (A : Rep k G) where
  /-- The closed `G`-submodule `A(U) ⊆ A^U` at each open normal `U`. -/
  sub : ∀ U : OpenNormalSubgroup G, Submodule k (Rep.quotientToInvariants A U.toSubgroup)
  /-- `A(U)` is invariant under the residual `G/U`-action (a closed
  `G`-submodule of `A^U`). -/
  invt : ∀ U : OpenNormalSubgroup G,
    sub U ∈ (Rep.quotientToInvariants A U.toSubgroup).ρ.invtSubmodule
  /-- `\UN_U(A) ⊆ A(U)`: the per-layer universal norms lie in `A(U)`.
  -- blueprint.tex cf:flexibility (\UN{U}{A} ⊆ A(U)) -/
  layerUniversalNorms_le : ∀ U : OpenNormalSubgroup G,
    ClassFieldTheory.layerUniversalNorms A U ≤ sub U
  /-- `Norm_{U/V}(A(V)) ⊆ A(U)` for `V ⊆ U`. -/
  transition_le : ∀ {V U : OpenNormalSubgroup G} (h : V ≤ U),
    (sub V).map (layerNormTransition (A := A) h) ≤ sub U

namespace FlexibleFamily

variable {A : Rep k G} (F : FlexibleFamily A)

/-- The `le_comap` hypothesis for `A(U) ⊆ A^U`, extracted from the invariance
field `invt`: the residual `G/U`-action maps `A(U)` into itself. -/
theorem sub_le_comap (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup) :
    F.sub U ≤ (F.sub U).comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g) :=
  -- membership in `Module.End.invtSubmodule (ρ g)` is *definitionally* `≤ comap`.
  (Rep.quotientToInvariants A U.toSubgroup).ρ.mem_invtSubmodule.mp (F.invt U) g

/-- The submodule `A(U) ⊆ A^U` packaged as the residual `G/U`-representation,
restricting the `G/U`-action on `A^U = Rep.quotientToInvariants A U` to `A(U)`. -/
-- blueprint.tex cf:flexibility (`A(U)` as a `G/U`-module)
noncomputable def residualRep (U : OpenNormalSubgroup G) : Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (F.sub U) (F.sub_le_comap U)

-- A transparent wrapper: `Rep.subrepresentation` of the known layer `A^U` and submodule
-- `A(U)`.  Tagged post hoc so the declaration header stays `port-source`'s.
attribute [implicit_reducible] residualRep

/-- The carrier of `residualRep` is (defeq to) the submodule `A(U)`. -/
@[simp]
theorem residualRep_V (U : OpenNormalSubgroup G) :
    (F.residualRep U).V = ModuleCat.of k (F.sub U) :=
  rfl

/-- The residual `G/U`-action on `A(U)` is the restriction of the `G/U`-action on
`A^U`; its underlying value is the ambient action. -/
@[simp]
theorem residualRep_ρ_coe (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup)
    (x : F.residualRep U) :
    (((F.residualRep U).ρ g x).val : Rep.quotientToInvariants A U.toSubgroup)
      = (Rep.quotientToInvariants A U.toSubgroup).ρ g
          (x.val : Rep.quotientToInvariants A U.toSubgroup) :=
  rfl

/-!
## The flexibility inverse system `Θⁱ(G/U, A(U))` and its limit (`i ≤ -1`)

The next definitional layer of `\label{cf:flexibility}` (blueprint.tex
~7358–7368) is the inverse system

  `flexibilityDiagram F i hi : OpenNormalSubgroup G ⥤ ModuleCat k`,
  `U ↦ Θⁱ(G/U, A(U)) = (tateCohomologyFunctor i).obj (F.residualRep U)`,

with transition maps `Θⁱ(G/V,A(V)) ⟶ Θⁱ(G/U,A(U))` given by the **modified
deflation** — the corestriction of `ContinuousCohomology.tateProfiniteTransition`
to the residual subrepresentations, available by the `transition_le` field of
`F` (the norm `Norm_{U/V}` carries `A(V)` into `A(U)`). The limit
`flexibilityLimit F i hi := limit (flexibilityDiagram F i hi)` and its projection
API `flexibilityLimitπ` complete the package.

This is deferred to follow-up tasks because the modified-deflation transition
map is a substantial thread-level construction (see the flexibility proof in
blueprint.tex ~7368–7405), not a one-liner, and must be built honestly rather
than stubbed:

* `class-formations-2-1-2-1` — `FlexibleFamily.transition`, the modified
  deflation `Θⁱ(G/V,A(V)) ⟶ Θⁱ(G/U,A(U))`, plus its identity/`map_comp`
  compatibility lemmas;
* `class-formations-2-1-2-2` — `flexibilityDiagram` / `flexibilityLimit` /
  `flexibilityLimitπ` assembled from that transition.
-/

end FlexibleFamily

/-!
## The level-compact Tate long exact sequence: maps and boundary

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules
(`i` injective, `im i = ker j`, `j` **not** assumed surjective), blueprint
`\label{cf:tate-les-lc}` produces a long exact Tate sequence in the negative
range, provided the explicit *level-compact surjectivity hypothesis*
(`\label{cf:tate-les-lc-surj}`) holds. That hypothesis is carried as an honest
assumption — per `cf:tate-les-lc-surj` it is **not** automatic and **not** derived
from right-exactness of `U`-invariants (which fails).
-/

open CategoryTheory CategoryTheory.Limits ContinuousCohomology TateCohomology

section LES

variable [TotallyDisconnectedSpace G]

/-- The **level-compact surjectivity hypothesis** of `\label{cf:tate-les-lc-surj}`
for a map `j : A ⟶ A''` of level-compact `G`-modules: there is a cofinal system
`S` of open normal subgroups `U` for which the induced map on finite-layer norm
images `N_U A = range (layerNorm A U) → N_U A'' = range (layerNorm A'' U)`
(the restriction of the layer coefficient map `fixedRepMap A A'' j U`) is
surjective.

This is packaged as an honest `Prop` over the sequence data and is carried as an
**explicit assumption** in `cf:tate-les-lc`; per `cf:tate-les-lc-surj` it is not
derivable. The cofinal-system form is used verbatim (blueprint proves it is then
equivalent to holding for *all* `U`, but that equivalence is a theorem, not part
of the definition, so we do not bake it in). -/
-- blueprint.tex cf:tate-les-lc-surj (level-compact surjectivity hypothesis)
@[implicit_reducible]
def LevelCompactSurjHyp (A A'' : Rep k G) (j : A ⟶ A'') : Prop :=
  ∃ S : Set (OpenNormalSubgroup G),
    (∀ U : OpenNormalSubgroup G, ∃ V ∈ S, V ≤ U) ∧
      ∀ U ∈ S, ∀ y ∈ LinearMap.range (layerNorm A'' U),
        ∃ x ∈ LinearMap.range (layerNorm A U),
          (fixedRepMap A A'' j U.toSubgroup).hom x = y

/-- The induced map on the profinite Tate object at the injection `A' →ⁱ A` of the
left-exact sequence, obtained by reusing the coefficient functoriality
`ContinuousCohomology.tateProfiniteMap` (`profinite-cohom-4-1-2`). -/
-- blueprint.tex cf:tate-les-lc (the map `Θⁱ(G,A') → Θⁱ(G,A)`)
noncomputable def tateLESMapι (A' A : Rep k G) (i : A' ⟶ A) (n : ℤ) :
    tateProfinite A' n ⟶ tateProfinite A n :=
  tateProfiniteMap A' A i n

attribute [implicit_reducible] tateLESMapι

/-- The induced map on the profinite Tate object at the (not-necessarily-surjective)
quotient map `A →ʲ A''` of the left-exact sequence, reusing
`ContinuousCohomology.tateProfiniteMap` (`profinite-cohom-4-1-2`). -/
-- blueprint.tex cf:tate-les-lc (the map `Θⁱ(G,A) → Θⁱ(G,A'')`)
@[implicit_reducible]
noncomputable def tateLESMapj (A A'' : Rep k G) (j : A ⟶ A'') (n : ℤ) :
    tateProfinite A n ⟶ tateProfinite A'' n :=
  tateProfiniteMap A A'' j n

end LES

end ClassFieldTheory
