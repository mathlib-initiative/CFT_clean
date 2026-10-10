/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer


/-!
# Middle-column presentation package for `normSnakeInputUN`

Task `class-formations-6-5-5-5-3-4-3-2-3-2-1-2-1`, prerequisite for the final
assembly of `unSnakeδ_U_continuous` (blueprint `cf:tate-les-lc`(i), blueprint.tex
~7455–7470).

The section-free snake-descent engine `moduleCat_snakeInput_δ_continuous`
(`SnakeInputDeltaContinuity.lean`) requires term topologies typed as
`TopologicalSpace D.Lₙ.Xₘ` for `D := normSnakeInputUN …`.  Supplying the natural
named middle topologies (`layerUniversalNormsCoeffTopology`, `invariantsTopology`)
*directly* as `TopologicalSpace D.L₁.X₂` / `D.L₂.X₁` FAILS with a
`(deterministic) timeout at isDefEq` (measured to exceed 500000 heartbeats), because
unifying the foreign carrier against `D.Lₙ.Xₘ` forces `whnf` of the whole heavy
`normSnakeInputUN` structure literal.

The workaround (verified cheap, ~5 s at the default budget) is to unfold the middle
object identities when *guided* by `show … ; rfl`: the projection `D.Lₙ` reduces to
its structure-literal field by iota reduction (a single cheap projection), so the
subsequent `ShortComplex.map`-object equalities close by `rfl` without forcing whnf
of the whole `SnakeInput`.  This module packages the four middle-object identities
(as `eqToIso`s of the guided equalities) together with the middle map
factorisations, so downstream code NEVER re-forces the pathological foreign defeq:
the middle topologies are attached by `induced` through these isos (whose `hom` has
domain the literal projection, so no foreign unification occurs).

## Main results

* `normSnakeInputUN_L₁_X₂_eq`, `normSnakeInputUN_L₁_X₃_eq`,
  `normSnakeInputUN_L₂_X₁_eq`, `normSnakeInputUN_L₂_X₂_eq` — the four cheap
  middle-object equalities.
* `normSnakeInputUN_L₁X₂Iso`, `normSnakeInputUN_L₁X₃Iso`,
  `normSnakeInputUN_L₂X₁Iso`, `normSnakeInputUN_L₂X₂Iso` — the `eqToIso` packages.
* `normSnakeInputUN_L₁_g`, `normSnakeInputUN_v₁₂_τ₂`, `normSnakeInputUN_L₂_f` — the
  middle map factorisations through the concrete maps `unNormImageMap`,
  `unLayerNorm`, and `(invariantsFunctor).map i`.  (The `v₀₁.τ₃` and `v₂₃.τ₁`
  factorisations are already available as `unSnakeL₀X₃Iso_hom_ι` in
  `TateLESBoundaryZeroSnakeDescent.lean` and
  `cokernelπ_τ₁_comp_unSnakeL₃X₁Iso_hom` in
  `TateProfiniteZeroSnakeTargetProjection.lean`.)
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u


variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

section MiddlePresentation

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
  (hsurj : UNNormImageSurjAt A A'' j U)

/-! ## The four middle-object cheap presentation identities

Each is proved by `show`-guiding the goal to the `ShortComplex.map`-object form
(iota-reducing the single `Lₙ` projection of the `normSnakeInputUN` literal) and
closing by `rfl`; this AVOIDS the whnf of the whole heavy structure literal that a
raw defeq against the foreign carrier triggers. -/

/-- `D.L₁.X₂ = (forget₂ …).obj (unLayerRep A U)` (underlying carrier
`↥(layerUniversalNormsRep A U)`), the middle-left object of the `\UN`-column row. -/
-- blueprint.tex cf:tate-les-lc(i) (`normSnakeInputUN` middle object `L₁.X₂`)
theorem normSnakeInputUN_L₁_X₂_eq :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.X₂
      = (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k)).obj (unLayerRep A U) := by
  change ((unSurjColumn A A'' j U).map
    (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k))).X₂ = _
  rfl

/-- `D.L₁.X₃ = (forget₂ …).obj (unLayerRep A'' U)`, the middle-right object of the
`\UN`-column row. -/
-- blueprint.tex cf:tate-les-lc(i) (`normSnakeInputUN` middle object `L₁.X₃`)
theorem normSnakeInputUN_L₁_X₃_eq :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.X₃
      = (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k)).obj (unLayerRep A'' U) := by
  change ((unSurjColumn A A'' j U).map
    (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k))).X₃ = _
  rfl

/-- `D.L₂.X₁ = (invariantsFunctor k G).obj A'` (underlying carrier
`↥(invariants A'.ρ)`), the left object of the `G`-invariants row. -/
-- blueprint.tex cf:tate-les-lc(i) (`normSnakeInputUN` middle object `L₂.X₁`)
theorem normSnakeInputUN_L₂_X₁_eq :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₂.X₁
      = (Rep.invariantsFunctor k G).obj A' := by
  change ((ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)).X₁ = _
  rfl

/-- `D.L₂.X₂ = (invariantsFunctor k G).obj A`, the middle object of the
`G`-invariants row. -/
-- blueprint.tex cf:tate-les-lc(i) (`normSnakeInputUN` middle object `L₂.X₂`)
theorem normSnakeInputUN_L₂_X₂_eq :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₂.X₂
      = (Rep.invariantsFunctor k G).obj A := by
  change ((ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)).X₂ = _
  rfl

/-! ## The four middle-object presentation isos

`eqToIso` wrappers of the equalities above.  Downstream, the middle topologies are
attached as `TopologicalSpace.induced ⇑(iso).hom.hom concreteTop`, where `(iso).hom`
has domain the literal `D.Lₙ.Xₘ` projection — so no foreign carrier unification is
ever forced. -/

/-- `D.L₁.X₂ ≅ (forget₂ …).obj (unLayerRep A U)` as an `eqToIso`. -/
-- blueprint.tex cf:tate-les-lc(i) (middle presentation iso `L₁.X₂`)
-- `@[implicit_reducible]`: a transparent wrapper — `eqToIso` of the object equation
-- `normSnakeInputUN_L₁_X₂_eq` (an iso relabel).
@[implicit_reducible]
noncomputable def normSnakeInputUN_L₁X₂Iso :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.X₂
      ≅ (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k)).obj (unLayerRep A U) :=
  eqToIso (normSnakeInputUN_L₁_X₂_eq A' A A'' i j hij hexact hmono U hsurj)

/-- `D.L₁.X₃ ≅ (forget₂ …).obj (unLayerRep A'' U)` as an `eqToIso`. -/
-- blueprint.tex cf:tate-les-lc(i) (middle presentation iso `L₁.X₃`)
-- `@[implicit_reducible]`: a transparent wrapper — `eqToIso` of the object equation
-- `normSnakeInputUN_L₁_X₃_eq` (an iso relabel).
@[implicit_reducible]
noncomputable def normSnakeInputUN_L₁X₃Iso :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.X₃
      ≅ (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k)).obj (unLayerRep A'' U) :=
  eqToIso (normSnakeInputUN_L₁_X₃_eq A' A A'' i j hij hexact hmono U hsurj)

/-- `D.L₂.X₁ ≅ (invariantsFunctor k G).obj A'` as an `eqToIso`. -/
-- blueprint.tex cf:tate-les-lc(i) (middle presentation iso `L₂.X₁`)
-- `@[implicit_reducible]`: a transparent wrapper — `eqToIso` of the object equation
-- `normSnakeInputUN_L₂_X₁_eq` (an iso relabel).
@[implicit_reducible]
noncomputable def normSnakeInputUN_L₂X₁Iso :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₂.X₁
      ≅ (Rep.invariantsFunctor k G).obj A' :=
  eqToIso (normSnakeInputUN_L₂_X₁_eq A' A A'' i j hij hexact hmono U hsurj)

/-- `D.L₂.X₂ ≅ (invariantsFunctor k G).obj A` as an `eqToIso`. -/
-- blueprint.tex cf:tate-les-lc(i) (middle presentation iso `L₂.X₂`)
-- `@[implicit_reducible]`: a transparent wrapper — `eqToIso` of the object equation
-- `normSnakeInputUN_L₂_X₂_eq` (an iso relabel).
@[implicit_reducible]
noncomputable def normSnakeInputUN_L₂X₂Iso :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₂.X₂
      ≅ (Rep.invariantsFunctor k G).obj A :=
  eqToIso (normSnakeInputUN_L₂_X₂_eq A' A A'' i j hij hexact hmono U hsurj)

/-! ## Middle map factorisations -/

/-- `D.L₁.g = ofHom (unNormImageMap A A'' j U)`, the `\UN`-column surjection
`N_U(j)`.  Guided `show`+`rfl` (the `hL₁g` pattern of
`TateLESBoundaryZeroSnakeDescent.lean`, exported here as a top-level lemma). -/
-- blueprint.tex cf:tate-les-lc(i) (`normSnakeInputUN` middle map `L₁.g`)
theorem normSnakeInputUN_L₁_g :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.g
      = ModuleCat.ofHom (unNormImageMap A A'' j U) := by
  change ((unSurjColumn A A'' j U).map
    (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k))).g = _
  rw [ShortComplex.map_g, unSurjColumn_g]
  ext x
  exact unNormImageRepHom_hom_apply A A'' j U x

/-- `D.v₁₂.τ₂ = ofHom (unLayerNorm A U)`, the middle vertical leg `N_{G/U}` on
`\UN_U(A)`.  Immediate from `normVertUN_τ₂` (the vertical map `D.v₁₂` is `normVertUN`
by iota reduction). -/
-- blueprint.tex cf:tate-les-lc(i) (`normSnakeInputUN` middle vertical `v₁₂.τ₂`)
theorem normSnakeInputUN_v₁₂_τ₂ :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₁₂.τ₂
      = ModuleCat.ofHom (unLayerNorm A U) :=
  normVertUN_τ₂ A' A A'' i j hij hexact hmono U

/-- `D.L₂.f = (invariantsFunctor k G).map i`, the left leg of the `G`-invariants
row.  From `ShortComplex.map_f` (`(sc.map F).f = F.map sc.f`) with `sc.f = i`. -/
-- blueprint.tex cf:tate-les-lc(i) (`normSnakeInputUN` invariants-row map `L₂.f`)
theorem normSnakeInputUN_L₂_f :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₂.f
      = (Rep.invariantsFunctor k G).map i := by
  change ((ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)).f = _
  rw [ShortComplex.map_f]

end MiddlePresentation

end ClassFieldTheory
