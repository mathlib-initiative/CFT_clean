/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryPeel

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeTargetTopology


/-!
# Part 9: the `n = -1` terminal level-U / finite-layer peel of `tateδLES`

Task `profinite-cup-8-6-1-1-1-1` (blueprint `\label{cf:tate-les-lc}`(i), terminal
segment at `Θ⁰`).  This is the `n = -1` (target degree `0`) analogue of the
negative-range `ClassFieldTheory.tateδLESNeg_comp_π`
(`TateLESBoundaryPeel.lean`): projecting the target of the *terminal* level-compact
connecting map to a `UNNormImageSurjAt` layer `V` reads off the degree-`0`
finite-layer/level connecting representative — here the factored per-level snake
connecting map `δ̄_V = unSnakeδFactored_U` (`TateLESBoundaryZeroSnake.lean`),
bracketed by the source flexibility projection and the target comparison-quotient
layer map.

## Route (mirror of `tateδLESNeg_comp_π`, degree-`0` target)

In the terminal branch `tateδLES … (-1)` reduces (via `tateδLES_neg_one`,
`TateLESBoundary.lean`) to the degree-`0` snake connecting map
`tateδZero = tateδZeroSnake`
(`= tateδZeroSnakeSourceIso ≫ unSnakeδFactoredLimit ≫ tateδZeroSnakeTargetIso`,
`TateLESBoundaryZeroSnake.lean`).  Its degree-`0` target `tateProfinite A' 0` is
**not** a flexibility limit (that route was FALSE); it is reconciled with the
snake-target inverse limit via `tateδZeroSnakeTargetIso`
(`tateProfiniteZeroIsoQuot`).  Projecting to level `V`:

* the target iso `tateδZeroSnakeTargetIso.hom ≫ tateProfiniteπ A' 0 U` peels — by
  the already-proved Leg-B morphism identity `tateδZeroSnakeTargetIso_hom_layer_eq`
  (`TateLESBoundaryZeroSnakeTargetTopology.lean`) — to the snake-target limit
  projection `limit.π (unSnakeTargetDiagram) U` followed by the comparison quotient
  `unSnakeTargetLayerToTateZero U` (= `q_U`) and the deg-`0` layer iso inverse
  `(profiniteLayerTateZeroIso A' U).inv`;
* the factored limit connecting map `unSnakeδFactoredLimit ≫ limit.π
  (unSnakeTargetDiagram) (ι.obj V)` peels — by the cofinality-projection laws
  `limitIso_hom_pi` / `limitIso_inv_pi` (`TateLESBoundaryPeel.lean`) and
  `limMap_π` — to the source flexibility projection `flexibilityLimitπ (univNormFamily
  A'') (-1) (ι.obj V)` followed by the V-leg `unSnakeδFactored_U … (ι.obj V) V.2`.

The `-1 + 1` degree in the target of `tateδLES … (-1)` is bridged to the literal
`0` by an `eqToHom` object-bridge (ELABORATION.md technique 3): composing
`tateProfinite A' (-1+1)` directly against `tateProfiniteπ A' 0` triggers an
`isDefEq`/`whnf` explosion on the dependent `Θ⁰` index, so the peel is stated with
`… ≫ eqToHom (…) ≫ tateProfiniteπ A' 0 …`, exactly cancelling the `eqToHom` that
`tateδLES_neg_one` itself carries.

Cite blueprint `cf:tate-les-lc`(i).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- Morphism form of the Leg-B target identity: projecting the target of
`tateδZeroSnakeTargetIso` to level `U` peels to the snake-target limit projection
followed by the comparison-quotient layer map.  Bundled from the elementwise
`tateδZeroSnakeTargetIso_hom_layer_eq`. -/
-- blueprint.tex cf:tate-les-lc(i) (Leg-B target morphism identity, deg 0)
theorem tateδZeroSnakeTargetIso_hom_comp_π (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ≫ tateProfiniteπ A' 0 (le_refl (0 : ℤ)) U
      = limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono U
        ≫ (profiniteLayerTateZeroIso A' U).inv := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have hpt := tateδZeroSnakeTargetIso_hom_layer_eq A' A A'' i j hij hexact hmono
    hA' hA hA'' hi hj U x
  simp only [ModuleCat.comp_apply]
  exact hpt

/-- **The `n = -1` terminal level-U / finite-layer peel of `tateδLES`**
(blueprint `\label{cf:tate-les-lc}`(i), terminal segment at `Θ⁰`).  For a
level-compact left-exact sequence `0 → A' →ⁱ A →ʲ A''` with `UNSurjHyp A A'' j`
and a level `V` in the cofinal `UNNormImageSurjAt` subcategory, projecting the
target of the terminal connecting map `tateδLES … (-1)` (degree-`0` target,
bridged to `0` via the `eqToHom` object-bridge) to the layer `Θ⁰(G/V, (A')^V)`
reads off the degree-`0` factored snake connecting map `δ̄_V`:

  `tateδLES … (-1) ≫ eqToHom … ≫ tateProfiniteπ A' 0 V`
    `= source-flexibility-projection_V ≫ unSnakeδFactored_U_V ≫ q_V ≫ layerIso_V⁻¹`.

The trailing `unSnakeTargetLayerToTateZero` (= `q_V`) and
`(profiniteLayerTateZeroIso A' V).inv` bridge the snake-target comparison-quotient
codomain of the cone leg to the fixed-point degree-`0` Tate codomain of
`tateProfiniteπ`.  This is the degree-`0` analogue of `tateδLESNeg_comp_π`. -/
-- blueprint.tex cf:tate-les-lc(i) (level-U peel of δ⁻¹, terminal branch n = -1)
-- Proof length (~60 lines): the length is the restated composites in `hmid`/`hsnake`
-- (each ~10 lines of `(unNormImageSurjProperty A A'' j).ι.obj V` arguments); the
-- logic is two peels and one `eqToHom` collapse.  `hmid` is the extractable step (the
-- factored-limit peel against `limit.π (unSnakeTargetDiagram …)`); its sibling
-- `unSnakeδFactoredLimit_comp_unSnakeTargetProj` lives downstream (`ProfiniteCup`)
-- and targets `unSnakeTargetProj`, so it cannot be reused here.  Not circular.
theorem tateδLESZero_comp_π (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (hn : (-1 : ℤ) ≤ -1)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    haveI := unNormImageSurjProperty_ι_initial A A'' j h
    tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h (-1) hn
        ≫ eqToHom (congrArg (fun d => tateProfinite A' d) (neg_add_cancel (1 : ℤ)))
        ≫ tateProfiniteπ A' 0 (le_refl (0 : ℤ))
            ((unNormImageSurjProperty A A'' j).ι.obj V)
      = (tateδZeroSnakeSourceIso A'' hA'').hom
        ≫ (univNormFamily A'').flexibilityLimitπ (-1) (le_refl (-1))
            ((unNormImageSurjProperty A A'' j).ι.obj V)
        ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono
            ((unNormImageSurjProperty A A'' j).ι.obj V) V.property
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono
            ((unNormImageSurjProperty A A'' j).ι.obj V)
        ≫ (profiniteLayerTateZeroIso A'
            ((unNormImageSurjProperty A A'' j).ι.obj V)).inv := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- Peel of the middle factored limit connecting map against the snake-target
  -- V-projection: cofinality (`limitIso_hom_pi`/`limitIso_inv_pi`) + `limMap_π`.
  have hmid : unSnakeδFactoredLimit A' A A'' i j hij hexact hmono h
        ≫ limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)
            ((unNormImageSurjProperty A A'' j).ι.obj V)
      = (univNormFamily A'').flexibilityLimitπ (-1) (le_refl (-1))
            ((unNormImageSurjProperty A A'' j).ι.obj V)
        ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono
            ((unNormImageSurjProperty A A'' j).ι.obj V) V.property := by
    -- `Functor.Initial` is a `Prop`, so the cofinality-iso instance baked into
    -- `unSnakeδFactoredLimit` and the one synthesised for the peel lemmas agree
    -- only up to proof irrelevance; `rw` (syntactic) misses that, so we peel in
    -- term mode (`Eq.trans`/`congrArg`), which is defeq-tolerant (parent notes).
    rw [unSnakeδFactoredLimit, Category.assoc, Category.assoc]
    refine Eq.trans (congrArg
      (fun m => (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv
          ≫ limMap (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono) ≫ m)
      (limitIso_hom_pi (unNormImageSurjProperty A A'' j).ι
        (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) V)) ?_
    refine Eq.trans (congrArg
      (fun m => (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1)))).inv ≫ m)
      (limMap_π (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono) V)) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg
      (fun m => m ≫ (unSnakeδFactoredNatTrans A' A A'' i j hij hexact hmono).app V)
      (limitIso_inv_pi (unNormImageSurjProperty A A'' j).ι
        ((univNormFamily A'').flexibilityDiagram (-1) (le_refl (-1))) V)) ?_
    rfl
  -- The snake terminal boundary composed with the level-V projection.
  have hsnake : tateδZeroSnake A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h
        ≫ tateProfiniteπ A' 0 (le_refl (0 : ℤ))
            ((unNormImageSurjProperty A A'' j).ι.obj V)
      = (tateδZeroSnakeSourceIso A'' hA'').hom
        ≫ (univNormFamily A'').flexibilityLimitπ (-1) (le_refl (-1))
            ((unNormImageSurjProperty A A'' j).ι.obj V)
        ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono
            ((unNormImageSurjProperty A A'' j).ι.obj V) V.property
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono
            ((unNormImageSurjProperty A A'' j).ι.obj V)
        ≫ (profiniteLayerTateZeroIso A'
            ((unNormImageSurjProperty A A'' j).ι.obj V)).inv := by
    -- Same instance-transparency caveat as `hmid`: peel with `congrArg`/`Eq.trans`
    -- (defeq-tolerant) rather than `rw`, whose syntactic match misses the
    -- `HasLimit`/`Functor.Initial` instances baked into the unfolded snake.
    rw [tateδZeroSnake, Category.assoc, Category.assoc,
      tateδZeroSnakeTargetIso_hom_comp_π]
    refine congrArg (fun m => (tateδZeroSnakeSourceIso A'' hA'').hom ≫ m) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun m => m ≫
        (unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono
            ((unNormImageSurjProperty A A'' j).ι.obj V)
          ≫ (profiniteLayerTateZeroIso A'
            ((unNormImageSurjProperty A A'' j).ι.obj V)).inv)) hmid) ?_
    exact Category.assoc _ _ _
  -- Reduce the `tateδLES … (-1)` LHS to the snake form, cancelling the eqToHoms.
  rw [tateδLES_neg_one]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  -- Remaining goal is `tateδZero … ≫ π = RHS`; `tateδZero` is defeq `tateδZeroSnake`.
  exact hsnake

/-- `tateδLESZero_comp_π` restated at a plain open normal subgroup `V` with
`UNNormImageSurjAt A A'' j V` (rather than at an object of the cofinal full subcategory
`unNormImageSurjProperty A A'' j`), with the source iso spelled as the flexibility iso
`flexibility hA'' (univNormFamily A'') … (-1)` (`tateδZeroSnakeSourceIso` is that wrapper):
the form in which the level-`V` consumers (`profiniteCup_hπR_core`) meet the peel. -/
-- blueprint.tex cf:tate-les-lc(i) (level-U peel of δ⁻¹ at a plain layer, terminal branch n = -1)
theorem tateδLESZero_comp_π_of_surjAt (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) (hn : (-1 : ℤ) ≤ -1)
    (V : OpenNormalSubgroup G) (hV : UNNormImageSurjAt A A'' j V) :
    tateδLES A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h (-1) hn
        ≫ eqToHom (congrArg (fun d => tateProfinite A' d) (neg_add_cancel (1 : ℤ)))
        ≫ tateProfiniteπ A' 0 (le_refl (0 : ℤ)) V
      = (flexibility hA'' (univNormFamily A'')
            (fun W => layerUniversalNorms_isClosed hA'' W) hn).hom
        ≫ (univNormFamily A'').flexibilityLimitπ (-1) hn V
        ≫ unSnakeδFactored_U A' A A'' i j hij hexact hmono V hV
        ≫ unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono V
        ≫ (profiniteLayerTateZeroIso A' V).inv :=
  tateδLESZero_comp_π A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h hn ⟨V, hV⟩

end ClassFieldTheory
