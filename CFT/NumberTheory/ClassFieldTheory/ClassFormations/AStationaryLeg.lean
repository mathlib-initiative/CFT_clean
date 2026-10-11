/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InflationIsoTrivialLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResMidColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflationRestriction

public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# A-side stationary colimit leg (`cf:nakayama-tate-profinite`, `i = 1`)

For a profinite group `G` and a finitely generated `ℤ`-free discrete `G`-module
`A`, the positive-degree profinite Tate group
`tateProfinite A 1 = colim_U H¹(G ⧸ U, A^U)` is **stationary** from any open
normal `U₀` acting trivially on `A`.  This is leg `(b)` of the `i = 1`
stationary-limit clause of `cf:nakayama-tate-profinite`
(assembled in `class-formations-8-2-4`, consumed via
`nakayamaTateProfiniteOneAddEquiv`, finiteness in `class-formations-8-2-5`).

## Route (blueprint `cf:nakayama-tate-profinite`, case `i = 1`)

For every open normal `V ⊆ U₀`, `V` also acts trivially on `A` (`A^V = A^{U₀}`),
so the inflation transition
`H¹(G ⧸ U₀, A^{U₀}) ⟶ H¹(G ⧸ V, A^V)` is an isomorphism.  This transition iso is
fully proved (no proof obligation left) as
`ContinuousCohomology.isIso_inflationMap_one_of_trivial_below_int`
(`class-formations-8-2-2-1`): the vanishing `H¹(U₀ ⧸ V, A^V) = 0` (a finite group
acting trivially on the torsion-free `A^V`) plus inflation–restriction forces the
inflation to be an iso.  A filtered colimit whose transition maps are all
isomorphisms from a cofinal object `U₀` onward is computed by that object's leg,
so the colimit cocone leg `colimit.ι (finiteLayerSystem A 1) (op U₀)` is an
isomorphism, and its inverse packages `tateProfinite A 1` as the finite layer
`H¹(G ⧸ U₀, A^{U₀})`.

## Main declarations

* `aSideStationaryTransitionIso` — each inflation transition of
  `finiteLayerSystem A 1` out of `U₀` is an iso.
* `aSideColimitLegIso` — the colimit cocone leg at `U₀` is an iso.
* `aSideStationaryLegOne` — the resulting `AddEquiv`
  `tateProfinite A 1 ≃+ (finiteLayerSystem A 1).obj (op U₀)` (headline, this task,
  deliverable of `class-formations-8-2-2`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ClassFieldTheory

open ContinuousCohomology
  (IsDiscrete tateProfinite tateProfinite_of_pos finiteLayerSystem
    isIso_inflationMap_one_of_trivial_below_int)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Stationarity of the inflation transitions out of a trivial-action layer**
(A-side, `cf:nakayama-tate-profinite`, `i = 1`, leg (b), step 1).

For `A` finitely generated `ℤ`-free discrete and an open normal `U₀` acting
trivially on `A` (`htriv`), every transition `f : op U₀ ⟶ V` of the degree-`1`
A-side finite-layer system (i.e. `V ⊆ U₀` open normal) is an isomorphism.  The
transition of `finiteLayerSystem A 1` is the inflation `inflationMap (V ≤ U₀) 1`,
which is an iso by `isIso_inflationMap_one_of_trivial_below_int`
(`class-formations-8-2-2-1`, fully proved). -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; A-side inflation transitions
-- from a trivial-action layer are isos)
theorem aSideStationaryTransitionIso (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    {V : (OpenNormalSubgroup G)ᵒᵖ} (f : Opposite.op U₀ ⟶ V) :
    IsIso ((finiteLayerSystem A 1).map f) := by
  -- The transition of the degree-`1` finite-layer system is the inflation
  -- `inflationMap (V.unop ≤ U₀) 1` (see `FiniteLayers.finiteLayerSystem`).
  have hle : (V.unop : OpenNormalSubgroup G).toSubgroup ≤ (U₀ : OpenNormalSubgroup G).toSubgroup :=
    fun _ hx => (leOfHom f.unop) hx
  change IsIso (ContinuousCohomology.inflationMap (A := A) hle 1)
  exact isIso_inflationMap_one_of_trivial_below_int A hle htriv

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **The A-side colimit cocone leg at a trivial-action layer is an isomorphism**
(`cf:nakayama-tate-profinite`, `i = 1`, leg (b), step 2).

Since the finite-layer poset `(OpenNormalSubgroup G)ᵒᵖ` is filtered and every
transition out of `U₀` is an isomorphism (`aSideStationaryTransitionIso`), the
diagram `finiteLayerSystem A 1` is eventually constant from `op U₀`
(`Functor.IsEventuallyConstantFrom`), so the filtered colimit is computed by the
leg at `U₀`: the cocone leg `colimit.ι (finiteLayerSystem A 1) (op U₀)` is an
isomorphism (`Functor.IsEventuallyConstantFrom.isIso_ι_of_isColimit`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; A-side stationary filtered colimit)
theorem aSideColimitLegIso (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    IsIso (colimit.ι (finiteLayerSystem A 1) (Opposite.op U₀)) :=
  have h : (finiteLayerSystem A 1).IsEventuallyConstantFrom (Opposite.op U₀) :=
    fun _ f => aSideStationaryTransitionIso A U₀ htriv f
  h.isIso_ι_of_isColimit (colimit.isColimit _)

/-- **A-side stationary colimit leg** (`cf:nakayama-tate-profinite`, `i = 1`,
leg (b), HEADLINE of `class-formations-8-2-2`).

For a profinite group `G`, a finitely generated `ℤ`-free discrete `G`-module `A`,
and an open normal `U₀` acting trivially on `A` (`htriv`), the positive-degree
profinite Tate group `tateProfinite A 1` is identified — as an additive group —
with the finite layer `(finiteLayerSystem A 1).obj (op U₀) = H¹(G ⧸ U₀, A^{U₀})`
via the (inverse of the) colimit cocone leg at `U₀`.

This is the algebraic input `(b)` to the `i = 1` stationary-limit assembly
(`class-formations-8-2-4`) and its finiteness (`class-formations-8-2-5`).  The
identification of `tateProfinite A 1` with `colimit (finiteLayerSystem A 1)` is
`tateProfinite_of_pos` (`(1 : ℤ).toNat = 1`), and the leg is an isomorphism by
`aSideColimitLegIso`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; A-side stationary leg AddEquiv)
noncomputable def aSideStationaryLegOne (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    ↥(tateProfinite A 1) ≃+ ↥((finiteLayerSystem A 1).obj (Opposite.op U₀)) := by
  haveI := aSideColimitLegIso A U₀ htriv
  -- `tateProfinite A 1 = colimit (finiteLayerSystem A 1)`.
  have hcol : tateProfinite A 1 = colimit (finiteLayerSystem A 1) := by
    rw [tateProfinite_of_pos A 1 (by norm_num)]
    norm_num
  -- The cocone leg at `U₀` is an iso; its inverse is the desired identification.
  refine ((eqToIso hcol).trans
    (asIso (colimit.ι (finiteLayerSystem A 1)
      (Opposite.op U₀))).symm).toLinearEquiv.toAddEquiv

end ClassFieldTheory
