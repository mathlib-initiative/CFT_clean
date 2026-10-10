/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnake

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnakeDeflation


/-!
# Restricted norm SES snake input (V → U, `(G/V)/Q` change of group)

This module supplies the restricted-layer analogue of the whole-layer norm SES
snake input of `CFT/ProfiniteCohomology/NormSnake.lean`
(`ContinuousCohomology.normVert` / `normSnakeInput`), for a
`ClassFieldTheory.CompatibleRestrictedSES D` (the morphism of short exact
sequences of restricted submodule layers over the quotient map `G/V → G/U`,
`RestrictedDeflationTransition.lean`).

The parent task's three deliverables (the coinvariants/invariants deflation ROW
morphisms — analogues of `ContinuousCohomology.coinvDeflHom` / `invDeflHom` —
and the compatibility-with-`normVert` piece) are all
`ShortComplex.homMk` / morphisms of short complexes between the `L₁` / `L₂`
objects of two restricted norm snake inputs.  Those two snake-input objects do
not exist anywhere under `CFT/ClassFormations`, so this module builds them.

## Pure reuse, no redefinition

`ContinuousCohomology.normVert` and `ContinuousCohomology.normSnakeInput`
are defined for an *arbitrary* `ShortComplex (Rep k H)` with `[Fintype H]`.  We do
**not** redefine them: we merely instantiate them at the two finite quotient
groups arising in `CompatibleRestrictedSES`:

* the source layer group `G ⧸ V.toSubgroup` (with the ambient
  `[Fintype (G ⧸ V.toSubgroup)]`), fed the source SES `D.shortExactV`, and
* the intermediate `subrepUD` layer group `(G ⧸ V.toSubgroup) ⧸ Q`
  (`Q := quotOfQuot V.toSubgroup U.toSubgroup`, with the ambient
  `[Fintype ((G ⧸ V.toSubgroup) ⧸ Q)]`), fed the intermediate SES
  `D.subrepUDShortComplex_shortExact`.

We provide thin wrapper definitions naming the two `normVert` vertical maps
(`restrictedNormVertV`, `restrictedNormVertUD`) and the two `normSnakeInput`
objects (`restrictedNormSnakeInputV`, `restrictedNormSnakeInputUD`), together with
`@[simp]` lemmas exposing their `L₁` / `L₂` middle rows so the parent can name the
objects between which its ROW morphisms live.

This module does **not** attempt the parent's compatibility square; that is the
parent's job and is subject to the documented `|Q| = [U:V]` obstruction (see the
header of `RestrictedNormSnakeDeflation.lean`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Representation
open ContinuousCohomology TateCohomology

namespace ClassFieldTheory

section RestrictedNormSnake

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]

/-! ### The source SES over `G ⧸ V` -/

/-- **The restricted `normVert` over `G ⧸ V`.** The tying norm
`N : X_{G/V} ⟶ X^{G/V}` (`ContinuousCohomology.normVert`) applied objectwise to
the source SES `D.shortExactV` of restricted `V`-layer subrepresentations.  This
is `ContinuousCohomology.normVert` instantiated at the finite group
`G ⧸ V.toSubgroup`; it is not redefined. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (norm vertical, source layer G/V)
noncomputable def restrictedNormVertV (D : CompatibleRestrictedSES (A := A) h) :
    (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup)) ⟶
      (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)) :=
  normVert (ShortComplex.mk D.fV D.gV D.zeroV)

/-- **The restricted norm SES snake input over `G ⧸ V`.**  The
`ShortComplex.SnakeInput` of the tying norm on the source SES `D.shortExactV`,
i.e. `ContinuousCohomology.normSnakeInput` at the finite group `G ⧸ V`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (norm SES snake input, source layer G/V)
noncomputable def restrictedNormSnakeInputV (D : CompatibleRestrictedSES (A := A) h) :
    ShortComplex.SnakeInput (ModuleCat.{u} k) :=
  normSnakeInput D.shortExactV

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputV_L₁ (D : CompatibleRestrictedSES (A := A) h) :
    (restrictedNormSnakeInputV D).L₁
      = (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup)) :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputV_L₂ (D : CompatibleRestrictedSES (A := A) h) :
    (restrictedNormSnakeInputV D).L₂
      = (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)) :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputV_v₁₂ (D : CompatibleRestrictedSES (A := A) h) :
    (restrictedNormSnakeInputV D).v₁₂ = restrictedNormVertV D :=
  rfl

/-! ### The intermediate `subrepUD` SES over `(G ⧸ V) ⧸ Q` -/

/-- **The restricted `normVert` over `(G ⧸ V) ⧸ Q`.** The tying norm applied
objectwise to the intermediate `subrepUD` SES `D.subrepUDShortComplex`.  This is
`ContinuousCohomology.normVert` instantiated at the finite group
`(G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup`; it is not
redefined. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (norm vertical, layer (G/V)/Q)
noncomputable def restrictedNormVertUD (D : CompatibleRestrictedSES (A := A) h) :
    D.subrepUDShortComplex.map
        (Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) ⟶
      D.subrepUDShortComplex.map
        (Rep.invariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  normVert D.subrepUDShortComplex

/-- **The restricted norm SES snake input over `(G ⧸ V) ⧸ Q`.**  The
`ShortComplex.SnakeInput` of the tying norm on the intermediate `subrepUD` SES,
i.e. `ContinuousCohomology.normSnakeInput` at the finite group `(G ⧸ V) ⧸ Q`,
fed `D.subrepUDShortComplex_shortExact`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (norm snake input, layer (G/V)/Q)
noncomputable def restrictedNormSnakeInputUD (D : CompatibleRestrictedSES (A := A) h) :
    ShortComplex.SnakeInput (ModuleCat.{u} k) :=
  normSnakeInput D.subrepUDShortComplex_shortExact

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputUD_L₁ (D : CompatibleRestrictedSES (A := A) h) :
    (restrictedNormSnakeInputUD D).L₁
      = D.subrepUDShortComplex.map
        (Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputUD_L₂ (D : CompatibleRestrictedSES (A := A) h) :
    (restrictedNormSnakeInputUD D).L₂
      = D.subrepUDShortComplex.map
        (Rep.invariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputUD_v₁₂ (D : CompatibleRestrictedSES (A := A) h) :
    (restrictedNormSnakeInputUD D).v₁₂ = restrictedNormVertUD D :=
  rfl

/-! ### The reuse-based norm-snake `SnakeInput.Hom` into the un-conjugated
`Q`-invariants target -/

/-- **Reuse-based restricted norm-snake `SnakeInput.Hom` into the un-conjugated
`Q`-invariants target.**  Given the short-exactness `hT'` of the source SES
`ShortComplex.mk D.fV D.gV D.zeroV` after taking `Q`-invariants
(`Q := quotOfQuot V.toSubgroup U.toSubgroup`), this is the whole-layer
`ContinuousCohomology.normSnakeHom` of `D.shortExactV` at the finite group
`G ⧸ V.toSubgroup`, subgroup `Q`.  It is PURE REUSE: no new middle square is
proved, its `comm₁₂` is the valid whole-layer `coinvDeflHom_comp_normVert` (the
identity right leg `invariantsInclToFixed` into the honest `Q`-invariants target
`fixedRep subrep_V Q` is well defined there, unlike the `|Q| = [U:V]`-obstructed
middle square against the conjugated `subrepUD` target).

The target coefficient representation of `normSnakeInput hT'` is the `Q`-invariants
of the `subrep_V` layers, matching the whole-layer template exactly; the
reconciliation with the conjugated `subrepUD` target (sibling `…-1-3-2`, via
`restrictedInfTransCoeffIso`) is handled downstream.

`hT'` is carried as an explicit hypothesis exactly as in the whole-layer
`normSnakeHom` — its concrete construction for `D.shortExactV` is deferred to the
follow-up child `…-1-3-1-1`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (reuse whole-layer normSnakeHom at G/V, subgroup Q, identity right leg valid)
noncomputable def restrictedNormSnakeHomQ (D : CompatibleRestrictedSES (A := A) h)
    (hT' : ((ShortComplex.mk D.fV D.gV D.zeroV).map
        (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).ShortExact) :=
  -- Return type is left inferred (defeq to
  -- `restrictedNormSnakeInputV D ⟶ normSnakeInput hT'`) so that the `Fintype ↥Q`
  -- instance agrees with the one `normSnakeHom` resolves internally.
  normSnakeHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup) hT'

attribute [implicit_reducible] restrictedNormSnakeHomQ

/-! ### The concrete `Q`-invariants short-exactness term feeding `restrictedNormSnakeHomQ` -/

-- Kept suppression (TechDebt.md Part I §12): `linter.defProp` asks for `theorem`, which changes
-- the `port-source` signature the textual sigdiff compares (precedent: `port-cup-l16-1`,
-- `TateAssocShiftUpA`); the proof-valued `def` is kept verbatim.
set_option linter.defProp false in
/-- **Concrete short-exactness of the source SES after `Q`-invariants.**  This is
the explicit term `hT'` required by `restrictedNormSnakeHomQ`: short-exactness of
`ShortComplex.mk D.fV D.gV D.zeroV` after applying
`Rep.quotientToInvariantsFunctor Q` (`Q := quotOfQuot V.toSubgroup U.toSubgroup`).

As documented in the `CompatibleRestrictedSES.shortExactVQ` field, this is
*genuine content*, not automatic from `D.shortExactV`: the `Q`-invariants functor
is only left exact over a general `CommRing`, so right-exactness (surjectivity of
`(gV)^Q`) is an `H¹(Q, subrep_V₁)`-type obstruction that does NOT hold at this
level of generality.  In the intended class-formation application the source
layers are cohomologically trivial for the finite subquotient `Q`, so the
`Q`-invariants sequence is short exact; that fact is recorded as the explicit
datum `D.shortExactVQ` on `CompatibleRestrictedSES` (exactly as `D.shortExactV`
records the un-`Q`-invarianted short-exactness).  We simply project it out here;
no hypothesis is strengthened silently. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (Q-invariants short-exactness of the source SES; recorded datum, H¹(Q,·)=0 in application)
noncomputable def restrictedShortExactQ (D : CompatibleRestrictedSES (A := A) h) :
    ((ShortComplex.mk D.fV D.gV D.zeroV).map
      (Rep.quotientToInvariantsFunctor (k := k)
        (quotOfQuot V.toSubgroup U.toSubgroup))).ShortExact :=
  D.shortExactVQ

/-- **Closed-form restricted norm-snake `SnakeInput.Hom`.**  Feeds the concrete
`Q`-invariants short-exactness `restrictedShortExactQ D` into
`restrictedNormSnakeHomQ`, yielding a norm-snake morphism with no remaining
short-exactness hypothesis. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def restrictedNormSnakeHomQ' (D : CompatibleRestrictedSES (A := A) h) :=
  restrictedNormSnakeHomQ D (restrictedShortExactQ D)

attribute [implicit_reducible] restrictedNormSnakeHomQ'

-- Kept suppression (TechDebt.md Part I §12): `linter.defProp` asks for `theorem`, which changes
-- the `port-source` signature the textual sigdiff compares (precedent: `port-cup-l16-1`,
-- `TateAssocShiftUpA`); the proof-valued `def` is kept verbatim.
set_option linter.defProp false in
/-- **δ-naturality square in the honest `Q`-invariants picture.**  The
change-of-group `SnakeInput.Hom` `restrictedNormSnakeHomQ'` (into the honest
`Q`-invariants target `normSnakeInput (restrictedShortExactQ D)`, where the
identity right leg is valid — child `…-1-3-1`) makes the snake connecting map `δ`
commute, by `ShortComplex.SnakeInput.naturality_δ`.  Concretely the source-layer
`δ` (of `restrictedNormSnakeInputV D = normSnakeInput D.shortExactV`) followed by
the `Ĥ⁰`/cokernel-side leg `f₃.τ₁` equals the `Ĥ⁻¹`/kernel-side leg `f₀.τ₃`
followed by the `Q`-invariants-layer `δ`.

This is the raw δ-naturality square in the picture where it genuinely holds; the
`|Q|`-free transport of this identity from the `Q`-invariants target
(`normSnakeInput (restrictedShortExactQ D)`) to the `subrepUD` / `subrep_U`
picture is the deliverable of the follow-up transport child, using the
presentation-level coherence
`restrictedH0CoeffNorm_normCoinvariantsToInvariants_conj_coe` and the
change-of-group iso `restrictedInfTransCoeffIso` (see the notes on task
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (δ-naturality, Q-invariants picture)
-- The equation TYPE (in particular the codomain snake input's `δ` and its
-- `[Fintype ((G⧸V)⧸Q)]` instance) is left INFERRED from
-- `ShortComplex.SnakeInput.naturality_δ (restrictedNormSnakeHomQ' D)`: the ambient
-- `[Fintype ((G⧸V)⧸Q)]` variable and `normSnakeHom`'s internally derived
-- `instFintypeQuotientSubgroup` are not the same term, so restating the codomain
-- `normSnakeInput` explicitly triggers a Fintype-instance mismatch.  Downstream
-- consumers rewrite with this proof term directly (its statement is the
-- `naturality_δ` square `S₁.δ ≫ f.f₃.τ₁ = f.f₀.τ₃ ≫ S₂.δ`).
noncomputable def restrictedNormSnakeδ_naturalityQ (D : CompatibleRestrictedSES (A := A) h) :=
  ShortComplex.SnakeInput.naturality_δ (restrictedNormSnakeHomQ' D)

end RestrictedNormSnake

end ClassFieldTheory
