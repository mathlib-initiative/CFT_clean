/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundary

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnLayerIso


/-!
# Part 9: the transported finite-layer boundary leg over `\UN` (`unSurjColumnδFlex`)

This module is the blueprint-faithful (`\UN`-based) replacement for the
transported boundary leg `surjColumnδFlex`
(`CFT/ClassFormations/SurjectivityColumnTransitionSquare.lean`), which is built on
the OBSOLETE whole-group `normImage` column `surjColumn` and the (trivial-action)
`univNormFamily.residualRep`.

Applying the finite-group Tate connecting homomorphism to the faithful
`\UN`-surjectivity SES yields the layerwise boundary
`unSurjColumnδ A A'' j U h n : Θⁿ(\UN_U(A'')) ⟶ Θⁿ⁺¹(A'(U))`
(`CFT/ClassFormations/UNSurjectivityColumnBoundary.lean`).  Here we transport its
target through the faithful `A'(U)` layer iso `unSurjColumnResidualLayerIso`
(`class-formations-2-flexfamily-hyp-3-2`) onto the faithful residual flexibility
object `unResidualRepFaithful = A'(U) ⊆ (A')^U`.

## Source iso is the identity

Unlike the `normImage` version — where the source `X₃ = normImage A'' U` sits in
`(A'')^G` with the *trivial* `G/U`-action and had to be transported by the
non-trivial `univNormSourceIso` onto `range (layerNorm)` — the faithful column's
source term is *already* the honest universal-norm residual object:

  `(unSurjColumn A A'' j U).X₃ = unLayerRep A'' U`
    `= Rep.subrepresentation (fixedRep A'' U) (layerUniversalNorms A'' U) …`

(`unSurjColumn_X₃`, definitionally).  This is exactly the residual
`G/U`-representation of the faithful universal-norm family
(`\UN_U(A'')` with its nontrivial residual action), so the source layer iso is the
identity `Iso.refl` and there is *nothing to transport on the source*.  Hence
`unSurjColumnδFlex` is `unSurjColumnδ` post-composed with the target layer iso
only.

## Main definitions

* `ClassFieldTheory.unSurjColumnδFlex` — the transported finite-layer boundary
  leg at level `U`, the faithful analogue of `surjColumnδFlex`.
  -- blueprint.tex cf:tate-les-lc(i) (transported finite-layer boundary over `\UN`)

## Reuse

`unSurjColumnδ`, `unSurjColumnResidualLayerIso`, `unLayerRep`,
`unResidualRepFaithful`, `tateCohomology`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Transported finite-layer boundary leg over `\UN`.**  The layerwise boundary
`unSurjColumnδ A A'' j U h n : Θⁿ((unSurjColumn A A'' j U).X₃) ⟶ Θⁿ⁺¹((unSurjColumn
A A'' j U).X₁)` of the faithful `\UN`-surjectivity SES
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`, transported through the faithful target
layer iso `unSurjColumnResidualLayerIso` onto the residual flexibility object

  `Θⁿ((unSurjColumn A A'' j U).X₃) ⟶ Θⁿ⁺¹(A'(U) ⊆ (A')^U)`,

where the source `(unSurjColumn A A'' j U).X₃ = unLayerRep A'' U` is *already* the
faithful universal-norm residual object (nontrivial residual `G/U`-action), so the
source layer iso is the identity `Iso.refl` (see the module docstring) and only
the target is transported.  This is the leg of the faithful `δⁿ` cone at level
`U`, the blueprint-faithful analogue of `surjColumnδFlex`.  The load-bearing
left-exact hypotheses `hij`, `hexact`, `hmono` and the surjectivity hypothesis
`UNNormImageSurjAt` are carried exactly. -/
-- blueprint.tex cf:tate-les-lc(i) (transported finite-layer boundary over `\UN`)
@[implicit_reducible]
noncomputable def unSurjColumnδFlex (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) (n : ℤ) :
    tateCohomology (unSurjColumn A A'' j U).X₃ n ⟶
      tateCohomology
        (unResidualRepFaithful A' A A'' i j U) (n + 1) :=
  unSurjColumnδ A A'' j U h n
    ≫ (unSurjColumnResidualLayerIso A' A A'' i j hij hexact hmono U (n + 1)).hom

end ClassFieldTheory
