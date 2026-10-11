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
# Restricted norm SES snake input, per-position ambient reps (`CompatibleRestrictedSES'`)

This module is the per-position (multi-ambient) analogue of
`CFT/ClassFormations/RestrictedNormSnake.lean`.  It supplies, over a
`ClassFieldTheory.CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h`
(the morphism of short exact sequences of restricted submodule layers over the
quotient map `G/V → G/U`, where each position `m ∈ {1,2,3}` carries its own
ambient rep `Aₘ`, `RestrictedDeflationTransition.lean`), the per-position
analogues of every construction in `RestrictedNormSnake.lean`.

## Pure reuse, no redefinition

`ContinuousCohomology.normVert` / `normSnakeInput` / `normSnakeHom` are defined
for an *arbitrary* `ShortComplex (Rep k H)` with `[Fintype H]`, and none of them
compares `A`-vectors across positions.  So the whole re-thread is PURE REUSE: we
instantiate the same generic constructions at the two finite quotient groups
arising in `CompatibleRestrictedSES'`:

* the source layer group `G ⧸ V.toSubgroup` (with the ambient
  `[Fintype (G ⧸ V.toSubgroup)]`), fed the source SES `D.shortExactV`, and
* the intermediate `subrepUD` layer group `(G ⧸ V.toSubgroup) ⧸ Q`
  (`Q := quotOfQuot V.toSubgroup U.toSubgroup`, with the ambient
  `[Fintype ((G ⧸ V.toSubgroup) ⧸ Q)]`), fed the intermediate SES
  `D.subrepUDShortComplex_shortExact`.

These wrappers mirror the single-ambient definitions in `RestrictedNormSnake.lean`
verbatim, keeping the `'` convention on the names; we do **not** reintroduce
`normVert`/`normSnakeInput`/`normSnakeHom`.  The `Q`-invariants short-exactness
`hT'` feeding the change-of-group `normSnakeHom` is projected from the recorded
datum `D.shortExactVQ` (added to `CompatibleRestrictedSES'` by the prerequisite
child `…-3-3-3-1`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Representation
open ContinuousCohomology TateCohomology

namespace ClassFieldTheory

section RestrictedNormSnake'

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]

/-! ### The source SES over `G ⧸ V` -/

/-- **The restricted `normVert` over `G ⧸ V`** (per-position ambient reps). The
tying norm `N : X_{G/V} ⟶ X^{G/V}` (`ContinuousCohomology.normVert`) applied
objectwise to the source SES `D.shortExactV` of restricted `V`-layer
subrepresentations.  Pure reuse of `ContinuousCohomology.normVert` at the
finite group `G ⧸ V.toSubgroup`; not redefined. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (norm vert, source G/V, per-pos)
noncomputable def restrictedNormVertV'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup)) ⟶
      (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)) :=
  normVert (ShortComplex.mk D.fV D.gV D.zeroV)

/-- **The restricted norm SES snake input over `G ⧸ V`** (per-position). The
`ShortComplex.SnakeInput` of the tying norm on the source SES `D.shortExactV`,
i.e. `ContinuousCohomology.normSnakeInput` at the finite group `G ⧸ V`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (norm snake input, source G/V, per-pos)
noncomputable def restrictedNormSnakeInputV'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    ShortComplex.SnakeInput (ModuleCat.{u} k) :=
  normSnakeInput D.shortExactV

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputV'_L₁
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedNormSnakeInputV' D).L₁
      = (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup)) :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputV'_L₂
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedNormSnakeInputV' D).L₂
      = (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)) :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputV'_v₁₂
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedNormSnakeInputV' D).v₁₂ = restrictedNormVertV' D :=
  rfl

/-! ### The intermediate `subrepUD` SES over `(G ⧸ V) ⧸ Q` -/

/-- **The restricted `normVert` over `(G ⧸ V) ⧸ Q`** (per-position). The tying
norm applied objectwise to the intermediate `subrepUD` SES
`D.subrepUDShortComplex`.  Pure reuse of `ContinuousCohomology.normVert` at the
finite group `(G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup`; not
redefined. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (norm vert, layer (G/V)/Q, per-pos)
noncomputable def restrictedNormVertUD'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    D.subrepUDShortComplex.map
        (Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) ⟶
      D.subrepUDShortComplex.map
        (Rep.invariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  normVert D.subrepUDShortComplex

/-- **The restricted norm SES snake input over `(G ⧸ V) ⧸ Q`** (per-position). The
`ShortComplex.SnakeInput` of the tying norm on the intermediate `subrepUD` SES,
i.e. `ContinuousCohomology.normSnakeInput` at the finite group `(G ⧸ V) ⧸ Q`,
fed `D.subrepUDShortComplex_shortExact`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (norm snake input, (G/V)/Q, per-pos)
noncomputable def restrictedNormSnakeInputUD'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    ShortComplex.SnakeInput (ModuleCat.{u} k) :=
  normSnakeInput D.subrepUDShortComplex_shortExact

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputUD'_L₁
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedNormSnakeInputUD' D).L₁
      = D.subrepUDShortComplex.map
        (Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputUD'_L₂
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedNormSnakeInputUD' D).L₂
      = D.subrepUDShortComplex.map
        (Rep.invariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
    [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp] lemma restrictedNormSnakeInputUD'_v₁₂
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedNormSnakeInputUD' D).v₁₂ = restrictedNormVertUD' D :=
  rfl

/-! ### The reuse-based norm-snake `SnakeInput.Hom` into the un-conjugated
`Q`-invariants target -/

/-- **Reuse-based restricted norm-snake `SnakeInput.Hom` into the un-conjugated
`Q`-invariants target** (per-position). Given the short-exactness `hT'` of the
source SES `ShortComplex.mk D.fV D.gV D.zeroV` after taking `Q`-invariants
(`Q := quotOfQuot V.toSubgroup U.toSubgroup`), this is the whole-layer
`ContinuousCohomology.normSnakeHom` of `D.shortExactV` at the finite group
`G ⧸ V.toSubgroup`, subgroup `Q`.  PURE REUSE (no new middle square is proved) —
the per-position analogue of `restrictedNormSnakeHomQ` in
`RestrictedNormSnake.lean`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (reuse whole-layer normSnakeHom at G/V, subgroup Q, identity right leg valid, per-position)
noncomputable def restrictedNormSnakeHomQ''Of
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hT' : ((ShortComplex.mk D.fV D.gV D.zeroV).map
        (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).ShortExact) :=
  -- Return type is left inferred (defeq to
  -- `restrictedNormSnakeInputV' D ⟶ normSnakeInput hT'`) so that the `Fintype ↥Q`
  -- instance agrees with the one `normSnakeHom` resolves internally.
  normSnakeHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup) hT'

attribute [implicit_reducible] restrictedNormSnakeHomQ''Of

/-! ### The concrete `Q`-invariants short-exactness term feeding
`restrictedNormSnakeHomQ''Of` -/

-- NOTE (Option A, task `class-formations-un-residual-source-layer-cohtrivial-reformulate-1`).
-- The former `restrictedShortExactQ' D := D.shortExactVQ` projector has been
-- REMOVED: `shortExactVQ` is no longer a field of `CompatibleRestrictedSES'`
-- (the `Q`-invariants right-exactness `(gV)^Q` is an `H¹(Q, subrep_V₁)`-type
-- obstruction that fails in general).  The `Q`-invariants short-exactness is now
-- passed as an EXPLICIT argument `hSEQ : D.QShortExact` to the seam machinery,
-- supplied at the site where the coh-triviality hypothesis is in force.

/-- **Closed-form restricted norm-snake `SnakeInput.Hom`** (per-position). Feeds
the explicitly-supplied `Q`-invariants short-exactness `hSEQ : D.QShortExact`
into `restrictedNormSnakeHomQ''Of`, yielding a norm-snake morphism.  This is the
name the parent deliverable statement uses. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
noncomputable def restrictedNormSnakeHomQ''
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hSEQ : D.QShortExact) :=
  restrictedNormSnakeHomQ''Of D hSEQ

attribute [implicit_reducible] restrictedNormSnakeHomQ''

-- Kept suppression (TechDebt.md Part I §12): `linter.defProp` asks for `theorem`, which changes
-- the `port-source` signature the textual sigdiff compares (precedent: `port-cup-l16-1`,
-- `TateAssocShiftUpA`); the proof-valued `def` is kept verbatim.
set_option linter.defProp false in
/-- **δ-naturality square in the honest `Q`-invariants picture** (per-position).
The change-of-group `SnakeInput.Hom` `restrictedNormSnakeHomQ''` (into the honest
`Q`-invariants target `normSnakeInput (restrictedShortExactQ' D)`, where the
identity right leg is valid) makes the snake connecting map `δ` commute, by
`ShortComplex.SnakeInput.naturality_δ`.  Concretely the source-layer `δ` (of
`restrictedNormSnakeInputV' D = normSnakeInput D.shortExactV`) followed by the
`Ĥ⁰`/cokernel-side leg `f₃.τ₁` equals the `Ĥ⁻¹`/kernel-side leg `f₀.τ₃` followed
by the `Q`-invariants-layer `δ`.

This is the raw δ-naturality square in the picture where it genuinely holds; the
`|Q|`-free transport of this identity to the `subrepUD` / `subrep_U` picture is
the deliverable of the sibling deflation task `…-3-3-3-3`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (δ-naturality, Q-inv picture, per-pos)
-- The equation TYPE (in particular the codomain snake input's `δ` and its
-- `[Fintype ((G⧸V)⧸Q)]` instance) is left INFERRED from
-- `ShortComplex.SnakeInput.naturality_δ (restrictedNormSnakeHomQ'' D)`: the ambient
-- `[Fintype ((G⧸V)⧸Q)]` variable and `normSnakeHom`'s internally derived
-- `instFintypeQuotientSubgroup` are not the same term, so restating the codomain
-- `normSnakeInput` explicitly triggers a Fintype-instance mismatch.  Downstream
-- consumers rewrite with this proof term directly (its statement is the
-- `naturality_δ` square `S₁.δ ≫ f.f₃.τ₁ = f.f₀.τ₃ ≫ S₂.δ`).
noncomputable def restrictedNormSnakeδ_naturalityQ'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hSEQ : D.QShortExact) :=
  ShortComplex.SnakeInput.naturality_δ (restrictedNormSnakeHomQ'' D hSEQ)

end RestrictedNormSnake'

end ClassFieldTheory
