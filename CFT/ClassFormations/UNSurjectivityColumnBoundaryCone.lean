/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.UNSurjectivityColumnTransitionSquare
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Part 9: the faithful `\UN` `δⁿ` boundary cone of the level-compact Tate LES

Task `class-formations-2-flexfamily-hyp-3-3-3` (final deliverable of the parent
`class-formations-2-flexfamily-hyp-3-3`).  This is the blueprint-faithful,
`\UN`-based replacement for `SurjectivityColumnBoundaryCone.lean`, which was built
on the OBSOLETE whole-group `normImage` column `surjColumn` and the trivial-action
`univNormFamily`.  Building on

* `unSurjColumnδFlex` (hyp-3-3) — the faithful layerwise boundary leg
  `Θⁿ((unSurjColumn A A'' j U).X₃) ⟶ Θⁿ⁺¹(A'(U))` (source `= unLayerRep A'' U`,
  the honest universal-norm residual object; target the faithful residual
  `A'(U) ⊆ (A')^U`); and
* `unSurjColumnδFlex_naturality` (hyp-3-3-2) — the cross-group compatibility
  square making those legs cross-group natural over the faithful `\UN`
  universal-norm family `unUnivNormFamily A''` (source) and the faithful residual
  family `unResidualFamily A' A A'' i j hij` (target),

we assemble the legs into an explicit `CategoryTheory.Limits.Cone` over the
faithful residual flexibility diagram
`(unResidualFamily A' A A'' i j hij).flexibilityDiagram (n+1) hn1`, restricted to
the cofinal full subcategory of open normal subgroups where the faithful `\UN`
norm-image map is surjective (`UNNormImageSurjAt`, the layers where
`unSurjColumnδ` is defined), with cone vertex the faithful **universal-norm
flexibility limit** of `A''` `(unUnivNormFamily A'').flexibilityLimit n hn`.

## Why the cone is over the `UNNormImageSurjAt` full subcategory

The leg `unSurjColumnδFlex A' A A'' i j … U h n` requires
`h : UNNormImageSurjAt A A'' j U` (surjectivity of `N_U(j)` over `\UN`, which
makes the faithful surjectivity column short exact — `unSurjColumn_shortExact` —
and hence `tateδ` available).  This surjectivity holds only on a *cofinal* system
of open normal subgroups (`exists_cofinal_unNormImageSurj`), not at every `U`.  So
the faithful cone has index category the full subcategory
`(unNormImageSurjProperty A A'' j).FullSubcategory` of `OpenNormalSubgroup G`; the
cofinality bridge (`UNSurjectivityColumnCofinal.lean`) identifies the limit over
this subsystem with the full flexibility limit.

## Cone condition — no `sorry`

The cone naturality is proved outright from the two landed lemmas:

* `unSurjColumnδFlex_naturality` (the cross-group square, hyp-3-3-2), and
* `UNFlexibleFamily.flexibilityLimitπ_comp_transition` (the source limit cone
  condition).

## Reuse

`unSurjColumnδFlex`, `unSurjColumnδFlex_naturality`, `unUnivNormFamily`,
`unResidualFamily`, `UNFlexibleFamily.flexibilityLimit`,
`UNFlexibleFamily.flexibilityLimitπ`,
`UNFlexibleFamily.flexibilityLimitπ_comp_transition`,
`UNFlexibleFamily.flexibilityDiagram`,
`CategoryTheory.ObjectProperty.FullSubcategory`.
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The **object property** cutting out the open normal subgroups `U` at which the
faithful `\UN` norm-image map `N_U(j)` is surjective — exactly the layers where the
finite-layer boundary leg `unSurjColumnδ A A'' j U _ n` is defined
(`unSurjColumn_shortExact`).  The faithful `δⁿ` cone is indexed by the
corresponding full subcategory.  This is the blueprint-faithful analogue of
`normImageSurjProperty` (which uses the OBSOLETE whole-group `NormImageSurjAt`). -/
-- blueprint.tex cf:tate-les-lc-surj (cofinal `UNNormImageSurjAt` index of the faithful `δⁿ` cone)
abbrev unNormImageSurjProperty (A A'' : Rep k G) (j : A ⟶ A'') :
    ObjectProperty (OpenNormalSubgroup G) :=
  fun U => UNNormImageSurjAt A A'' j U

/-! **The faithful `\UN` `δⁿ` boundary cone of the level-compact Tate LES**
(blueprint `\label{cf:tate-les-lc}`(i), blueprint.tex ~7440–7470).  For a
left-exact sequence `0 → A' →ⁱ A →ʲ A''` and degrees `n, n+1 ≤ -1`, the
transported layerwise boundary legs `unSurjColumnδFlex … U _ n`, precomposed with
the faithful universal-norm flexibility-limit projections `flexibilityLimitπ`,
assemble into a cone over the faithful residual flexibility diagram at degree
`n+1`, restricted to the cofinal `UNNormImageSurjAt` full subcategory, with vertex
the faithful universal-norm flexibility limit
`(unUnivNormFamily A'').flexibilityLimit n hn`.

The cone condition (`π` naturality) is the equality

  `(flexibilityLimitπ_V ≫ unSurjColumnδFlex_V) ≫ residualTransition_{V≤U}
      = flexibilityLimitπ_U ≫ unSurjColumnδFlex_U`,

which follows from `unSurjColumnδFlex_naturality` (cross-group square) and
`flexibilityLimitπ_comp_transition` (source limit cone condition).  This is the
faithful analogue of `surjColumnδCone`. -/

-- blueprint.tex cf:tate-les-lc(i) (transported boundary leg, retyped on the family residualReps)
/-- The faithful boundary leg `unSurjColumnδFlex`, *retyped* so its source and
target are the family residual representations `(unUnivNormFamily A'').residualRep U`
and `(unResidualFamily …).residualRep U` (rather than the definitionally-equal
`(unSurjColumn …).X₃` / `unResidualRepFaithful …`).  This retyping is by `rfl`; it
is needed only so the cone-leg composition with `flexibilityLimitπ` and the
naturality square line up on the nose with the `UNFlexibleFamily` diagram objects,
avoiding a category-instance diamond in the cone naturality proof. -/
noncomputable def unSurjColumnδFlex' (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (h : UNNormImageSurjAt A A'' j U) (n : ℤ) :
    (tateCohomologyFunctor n).obj
        ((unUnivNormFamily A'').residualRep U) ⟶
      (tateCohomologyFunctor (n + 1)).obj
        ((unResidualFamily A' A A'' i j hij).residualRep U) :=
  unSurjColumnδFlex A' A A'' i j hij hexact hmono U h n

attribute [implicit_reducible] unSurjColumnδFlex'

omit [TotallyDisconnectedSpace G] in
/-- Cross-group naturality of the retyped boundary leg `unSurjColumnδFlex'`,
transported from `unSurjColumnδFlex_naturality` (defeq). -/
-- blueprint.tex cf:tate-les-lc(i) (naturality of the retyped faithful `δⁿ` cone legs)
theorem unSurjColumnδFlex'_naturality (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (hV : UNNormImageSurjAt A A'' j V) (hU : UNNormImageSurjAt A A'' j U)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    (unUnivNormFamily A'').transition h n hn
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U hU n
      = unSurjColumnδFlex' A' A A'' i j hij hexact hmono V hV n
        ≫ (unResidualFamily A' A A'' i j hij).transition h (n + 1) hn1 :=
  unSurjColumnδFlex_naturality A' A A'' i j hij hexact hmono h hV hU n hn hn1

-- blueprint.tex cf:tate-les-lc(i) (the faithful `δⁿ` boundary cone feeding `limit.lift`)
-- `@[implicit_reducible]`: a `Cone` literal of known data (`pt` the source flexibility limit,
-- legs `flexibilityLimitπ ≫ unSurjColumnδFlex'`), so `(unSurjColumnδCone …).pt` must reduce
-- for `limit.lift _ (unSurjColumnδCone …)` to typecheck against its source at `.implicit`.
@[implicit_reducible]
noncomputable def unSurjColumnδCone (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1) :
    Cone ((unNormImageSurjProperty A A'' j).ι ⋙
      (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) where
  pt := (unUnivNormFamily A'').flexibilityLimit n hn
  π :=
    { app := fun U =>
        (unUnivNormFamily A'').flexibilityLimitπ n hn U.obj
          ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono U.obj U.2 n
      naturality := by
        intro X Y f
        have h : X.obj ≤ Y.obj := leOfHom f.hom
        have hnat := unSurjColumnδFlex'_naturality A' A A'' i j hij hexact hmono
          h X.2 Y.2 n hn hn1
        have hπ := (unUnivNormFamily A'').flexibilityLimitπ_comp_transition n hn h
        refine (Category.id_comp _).trans ?_
        change (unUnivNormFamily A'').flexibilityLimitπ n hn Y.obj
              ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono Y.obj Y.2 n
            = ((unUnivNormFamily A'').flexibilityLimitπ n hn X.obj
                ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono X.obj X.2 n)
              ≫ (unResidualFamily A' A A'' i j hij).transition h (n + 1) hn1
        rw [Category.assoc, ← hnat, ← Category.assoc, hπ] }

-- A `Cone.mk` of named data (`flexibilityLimit` and the `flexibilityLimitπ ≫ unSurjColumnδFlex'`
-- legs): a transparent wrapper, so consumers may read off `pt`/`π.app` at implicit transparency.
attribute [implicit_reducible] unSurjColumnδCone

end CFT.ClassFormations
