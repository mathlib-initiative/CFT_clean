/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundary


/-!
# Part 9: the level-U / finite-layer peel of the level-compact connecting map `tateδLES`

Task `profinite-cup-8-6-1-1-1` (blueprint `\label{cf:tate-les-lc}`(i)).  This
module supplies the level-compact analogue of the finitely-generated
`ContinuousCohomology.tateProfiniteδNeg_comp_π`: projecting the target of the
level-compact connecting map `tateδLES` (negative-range branch `n ≤ -2`) to a
`UNNormImageSurjAt` layer `V` reads off the V-component of the boundary cone
`unSurjColumnδCone` — i.e. the transported finite-layer/level connecting
representative `unSurjColumnδFlex'` (composed with the layerwise inclusion
`A'(V) ⊆ (A')^V`, which bridges the residual-cohomology codomain of the cone leg
to the fixed-point-cohomology codomain of `tateProfiniteπ`).

This is the peel that any `tateδLES`-consuming compatibility proof needs
(`profinite-cup-8-6-1-1`, the first-variable δ-compatibility fine kernels, and the
lc-route "rewrite the level-compact `tateδLES` into its finite-layer/level
representative" step): it turns the opaque flexibility/`limit.lift`/cofinality
composite into the level-V finite-layer boundary map.

## Route (mirror of `tateProfiniteδNeg_comp_π`)

`tateδLESNeg` is the composite

  `flexibility_hom ≫ limit.lift (unSurjColumnδCone) ≫ limitIso.hom ≫ flexibility_inv`.

Composing with `tateProfiniteπ A' (n+1) V` and peeling from the right:

* the target `flexibility` iso `.inv` is the flexibility comparison
  (`flexibility_inv`), and `flexibilityLimitπ_comp_inclusion` rewrites
  `comparison ≫ tateProfiniteπ` into `flexibilityLimitπ ≫ (inclusion on Θ)`;
* the cofinality `limitIso.hom ≫ limit.π` peels to the restricted-limit
  projection (`limitIso_hom_pi`, the cofinality-projection law);
* `limit.lift_π` reads off the V-leg of `unSurjColumnδCone`, namely
  `flexibilityLimitπ (source) ≫ unSurjColumnδFlex'`.

The n = -1 terminal branch (target degree `0`, `tateδZeroSnake`) is peeled
separately in task `profinite-cup-8-6-1-1-1-1`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Cofinality-projection law for `Functor.Initial.limitIso` (`hom` side): the
V-projection of the full limit, pulled back through the cofinality iso, is the
V-projection of the restricted limit.  Mirror of the private `limitIso_hom_pi`
inside `TateConnecting.lean`, exposed here for the peel. -/
theorem limitIso_inv_pi {C D E : Type*} [Category.{u} C] [Category.{u} D]
    [Category.{u} E] (F : C ⥤ D) [F.Initial] (H : D ⥤ E) [HasLimit H] (j : C) :
    (Functor.Initial.limitIso F H).inv ≫ limit.π (F ⋙ H) j = limit.π H (F.obj j) := by
  rw [Functor.Initial.limitIso_inv, limit.pre_π]

theorem limitIso_hom_pi {C D E : Type*} [Category.{u} C] [Category.{u} D]
    [Category.{u} E] (F : C ⥤ D) [F.Initial] (H : D ⥤ E) [HasLimit H] (j : C) :
    (Functor.Initial.limitIso F H).hom ≫ limit.π H (F.obj j) = limit.π (F ⋙ H) j := by
  rw [← Iso.eq_inv_comp]
  exact (limitIso_inv_pi F H j).symm

/-- **The negative-range level-U / finite-layer peel of `tateδLES`**
(blueprint `\label{cf:tate-les-lc}`(i)): for a level-compact left-exact sequence
`0 → A' →ⁱ A →ʲ A''` with `UNSurjHyp A A'' j`, degrees `n, n+1 ≤ -1`, and a level
`V` in the cofinal `UNNormImageSurjAt` subcategory, projecting the target of the
negative-range connecting map `tateδLESNeg` to the layer `Θⁿ⁺¹(G/V, (A')^V)` reads
off the V-leg of the boundary cone `unSurjColumnδCone`:

  `tateδLESNeg … ≫ tateProfiniteπ A' (n+1) V`
    `= flexibility_hom ≫ flexibilityLimitπ_V(A'') ≫ unSurjColumnδFlex'_V ≫ (A'(V) ⊆ (A')^V on Θ)`.

The trailing inclusion `(tateCohomologyFunctor (n+1)).map
((flexibleFamilyResidual …).inclusion V)` bridges the residual-cohomology
codomain of the cone leg to the fixed-point-cohomology codomain of
`tateProfiniteπ`.  This is the level-compact analogue of
`tateProfiniteδNeg_comp_π`. -/
-- blueprint.tex cf:tate-les-lc(i) (level-U peel of δⁿ, negative range n ≤ -2)
-- Long proof (≈80 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: most lines are the spelled-out composites the
--   `congrArg`/`Category.assoc` steps need (the diagrams and cones carry eleven arguments);
--   the mathematical content is three peels: `flexibility_inv`, the cofinality projection law
--   `limitIso_hom_pi`, and `limit.lift_π` on the boundary cone.
-- * General lemma to extract, or a construction to fix?  The cofinality law is already
--   extracted (`limitIso_hom_pi`, above); `step` is `flexibilityLimitπ_comp_inclusion`. Not more.
-- * Strategy suboptimal or circular?  Neither; the `congrArg` steps (rather than `rw`) keep the
--   source `flexibility` term from being re-elaborated, as the inline comments explain.
theorem tateδLESNeg_comp_π (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    haveI := unNormImageSurjProperty_ι_initial A A'' j h
    tateδLESNeg A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1
        ≫ tateProfiniteπ A' (n + 1) (by omega)
            ((unNormImageSurjProperty A A'' j).ι.obj V)
      = (flexibility hA'' (univNormFamily A'')
            (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom
        ≫ (unUnivNormFamily A'').flexibilityLimitπ n hn
            ((unNormImageSurjProperty A A'' j).ι.obj V)
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono
            ((unNormImageSurjProperty A A'' j).ι.obj V) V.property n
        ≫ (tateCohomologyFunctor (n + 1)).map
            ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion
              ((unNormImageSurjProperty A A'' j).ι.obj V)) := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- Expand the connecting map.
  rw [tateδLESNeg_eq]
  -- Tail identity for the A'-side flexibility comparison, stated with the
  -- limit-projection domain (defeq to `flexibilityLimit`).
  have step : (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
        (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv
        ≫ tateProfiniteπ A' (n + 1) (by omega) ((unNormImageSurjProperty A A'' j).ι.obj V)
      = limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
            ((unNormImageSurjProperty A A'' j).ι.obj V)
        ≫ (tateCohomologyFunctor (n + 1)).map
            ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion
              ((unNormImageSurjProperty A A'' j).ι.obj V)) := by
    rw [flexibility_inv]
    exact ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).flexibilityLimitπ_comp_inclusion
      (n + 1) hn1 ((unNormImageSurjProperty A A'' j).ι.obj V)).symm
  -- The peel of everything *after* the source flexibility iso.  Kept separate so
  -- the `rw`s never re-typecheck the source `flexibility h_A''` term (whose closed
  -- certificate is stated on `layerUniversalNorms`, not on `univNormFamily.sub`,
  -- and so is not type-correct at `instances` transparency).
  have key :
      (limit.lift
            ((unNormImageSurjProperty A A'' j).ι ⋙
              (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
            (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1)
          ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
              ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
          ≫ (flexibility hA' (flexibleFamilyResidual A' A A'' i j hij hexact hmono)
              (flexibleFamilyResidual_isClosed hij hexact hmono hA' hA hA'' hi hj) hn1).inv)
          ≫ tateProfiniteπ A' (n + 1) (by omega) ((unNormImageSurjProperty A A'' j).ι.obj V)
        = (unUnivNormFamily A'').flexibilityLimitπ n hn ((unNormImageSurjProperty A A'' j).ι.obj V)
          ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono
              ((unNormImageSurjProperty A A'' j).ι.obj V) V.property n
          ≫ (tateCohomologyFunctor (n + 1)).map
              ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion
                ((unNormImageSurjProperty A A'' j).ι.obj V)) := by
    -- Reassociate (structural), substitute the tail identity `step` via `congrArg`
    -- (defeq-tolerant, unlike `rw`), then peel the cofinality iso and `limit.lift`.
    rw [Category.assoc, Category.assoc]
    refine Eq.trans (congrArg (fun m =>
        limit.lift
            ((unNormImageSurjProperty A A'' j).ι ⋙
              (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
            (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1)
          ≫ (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
              ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom ≫ m)
        step) ?_
    rw [← Category.assoc (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)).hom
        (limit.π ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
          ((unNormImageSurjProperty A A'' j).ι.obj V)),
      limitIso_hom_pi (unNormImageSurjProperty A A'' j).ι
        ((unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1) V,
      ← Category.assoc
        (limit.lift
          ((unNormImageSurjProperty A A'' j).ι ⋙
            (unResidualFamily A' A A'' i j hij).flexibilityDiagram (n + 1) hn1)
          (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1))]
    -- `limit.lift_π` reads off the V-leg of the boundary cone (via `congrArg`,
    -- defeq-tolerant across the `(P.ι ⋙ D).obj V = D.obj (P.ι.obj V)` boundary).
    refine Eq.trans (congrArg (fun m => m ≫ (tateCohomologyFunctor (n + 1)).map
        ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion
          ((unNormImageSurjProperty A A'' j).ι.obj V)))
        (limit.lift_π (unSurjColumnδCone A' A A'' i j hij hexact hmono n hn hn1) V)) ?_
    -- The V-leg is `flexibilityLimitπ (A'') ≫ unSurjColumnδFlex'`; reassociate.
    simp only [unSurjColumnδCone]
    exact Category.assoc _ _ _
  -- Combine: peel the source flexibility iso `.hom` off the front (no `rw`, so the
  -- source flexibility term is never re-typechecked at `instances` transparency).
  have hcomb := congrArg (fun m => (flexibility hA'' (univNormFamily A'')
    (fun V => layerUniversalNorms_isClosed hA'' V) hn).hom ≫ m) key
  exact (Category.assoc _ _ _).trans hcomb

/-- `tateδLESNeg_comp_π` restated at a plain open normal subgroup `V` with
`UNNormImageSurjAt A A'' j V` (rather than at an object of the cofinal full subcategory
`unNormImageSurjProperty A A'' j`), and with the source family spelled `univNormFamily A''`:
the form in which the level-`V` consumers (`profiniteCup_hπR_core`) meet the peel. -/
-- blueprint.tex cf:tate-les-lc(i) (level-U peel of δⁿ at a plain layer, negative range n ≤ -2)
theorem tateδLESNeg_comp_π_of_surjAt (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (n : ℤ) (hn : n ≤ -1) (hn1 : n + 1 ≤ -1)
    (V : OpenNormalSubgroup G) (hV : UNNormImageSurjAt A A'' j V) :
    tateδLESNeg A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1
        ≫ tateProfiniteπ A' (n + 1) (by omega) V
      = (flexibility hA'' (univNormFamily A'')
            (fun W => layerUniversalNorms_isClosed hA'' W) hn).hom
        ≫ (univNormFamily A'').flexibilityLimitπ n hn V
        ≫ unSurjColumnδFlex' A' A A'' i j hij hexact hmono V hV n
        ≫ (tateCohomologyFunctor (n + 1)).map
            ((flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V) :=
  tateδLESNeg_comp_π A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h n hn hn1 ⟨V, hV⟩

end ClassFieldTheory
