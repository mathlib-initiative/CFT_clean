/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInvariantsShortExact

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInducedLayerAcyclic

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import CFT.RepresentationTheory.Homological.TateCohomology.CohomologyGroupIso


/-!
# The continuous-shift layer dimension-shift isomorphism

For an open normal subgroup `V ⊴ G` of a profinite group `G`, a discrete
`G`-module `A`, and a subgroup `H ≤ G ⧸ V` (in the layer application
`H = U ⧸ V`), this module assembles the layer-`V` **dimension-shift
isomorphism** for the *continuous* shift:

  `Hᵖ(H, (contShiftUp A)^V) ≅ Hᵖ⁺¹(H, A^V)`  for every `p ≥ 1`.

## Main result

* `ContinuousCohomology.contShiftUpLayerδIso` — the connecting-map iso
  `Hⁿ⁺¹(H, (contShiftUp A)^V) ≅ Hⁿ⁺²(H, A^V)` (i.e. the `p ↦ p + 1` shift at
  `p = n + 1 ≥ 1`).

## Mechanism (blueprint `foundations:dim-shift` / `foundations:les`)

The two prerequisite pieces are:

* the layer-`V` invariants short exact sequence of `G ⧸ V`-representations
  `0 → A^V → (contInd A)^V → (contShiftUp A)^V → 0`
  (`contShiftUpInvariants_shortExact`, needs the layer continuous vanishing
  `H¹_cont(V, res A) = 0`), and
* the `H`-acyclicity of the middle term `(contInd A)^V`, which is finite
  coinduced over `G ⧸ V`
  (`isZero_groupCohomology_res_fixedRep_contInd`).

Restricting the invariants SES from `G ⧸ V` to the finite subgroup `H`
(`ShortComplex.ShortExact.map_of_exact` with the exact functor
`Rep.resFunctor H.subtype`) gives a short exact sequence of `H`-representations
whose middle term has vanishing cohomology in every positive degree; the
long-exact-sequence connecting map is therefore an isomorphism in those degrees
(`groupCohomology.isIso_δ_of_isZero`), which is exactly the claimed
dimension-shift iso.

This is the **`contShiftUp` side** of the layer bridge (task
`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-4`): the finite-shift side
(`shiftUp (A^V)`) shifts to the same `Hᵖ⁺¹(U⧸V, A^V)` via the finite
dimension-shift δ-iso `shiftUp_δ_G_iso` / `shiftUpInvariants_δ`, and matching the
two identifications against the common target is the remaining assembly.

-- blueprint.tex foundations:dim-shift / foundations:les (continuous-shift layer δ-iso)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The continuous-shift layer dimension-shift isomorphism** (blueprint
`foundations:dim-shift`).  For an open normal `V ⊴ G` (given as a closed *and*
open normal subgroup), a discrete `G`-module `A` with vanishing layer continuous
cohomology `H¹_cont(V, res A) = 0`, and any subgroup `H ≤ G ⧸ V`, the connecting
map of the layer-`V` invariants short exact sequence
`0 → A^V → (contInd A)^V → (contShiftUp A)^V → 0` (restricted to `H`) is an
isomorphism

  `Hⁿ⁺¹(H, (contShiftUp A)^V) ≅ Hⁿ⁺²(H, A^V)`,

because its middle term `(contInd A)^V` is finite coinduced over `G ⧸ V`, hence
`H`-acyclic in every positive degree
(`isZero_groupCohomology_res_fixedRep_contInd`).  Taking `H = U ⧸ V` gives the
layer term of the `contShiftUp`-side of the dimension-shift bridge. -/
-- blueprint.tex foundations:dim-shift (continuous-shift layer δ-iso, `p ↦ p+1` at `p = n+1`)
@[implicit_reducible]
noncomputable def contShiftUpLayerδIso (A : Rep.{u} k G) (V : Subgroup G) [V.Normal]
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G)) (hA : IsDiscrete A)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype A))))
    (H : Subgroup (G ⧸ V)) (n : ℕ) :
    groupCohomology (Rep.res H.subtype (Rep.quotientToInvariants (contShiftUp A) V)) (n + 1)
      ≅ groupCohomology (Rep.res H.subtype (Rep.quotientToInvariants A V)) (n + 2) :=
  -- Restrict the layer-`V` invariants SES to the subgroup `H ≤ G ⧸ V`.  The
  -- restriction functor is exact, so the restricted sequence is short exact.
  have hSES := (contShiftUpInvariants_shortExact A V hVc hA h1).map_of_exact
    (Rep.resFunctor H.subtype)
  -- The connecting map `δ : Hⁿ⁺¹(H, X₃) → Hⁿ⁺²(H, X₁)` is an iso because the
  -- middle term `X₂ = res H ((contInd A)^V)` is `H`-acyclic in degrees `n+1, n+2`.
  @asIso _ _ _ _ (groupCohomology.δ hSES (n + 1) (n + 2) rfl)
    (groupCohomology.isIso_δ_of_isZero hSES (n + 1)
      (isZero_groupCohomology_res_fixedRep_contInd hA V hVopen H n)
      (isZero_groupCohomology_res_fixedRep_contInd hA V hVopen H (n + 1)))

/-- The identity coefficient comparison `Rep.res topEquiv B ≅ Rep.res ⊤.subtype B` for the
top subgroup `⊤ ≤ Q`: both restrictions are `B` with the same action, but
`Subgroup.topEquiv.toMonoidHom` and `(⊤ : Subgroup Q).subtype` are only defeq after unfolding
Mathlib's `Subgroup.topEquiv`, so the identity of `B.V` is packaged as an honest iso (the
intertwining is a `Prop` side goal). Feeding it to `groupCohomologyIsoOfCompatiblePair` keeps
`resTopCohomIso` well typed at `implicit` transparency (with `Iso.refl _` its source silently
became `groupCohomology (Rep.res topEquiv.toMonoidHom B)`).  `@[implicit_reducible]`: an iso
relabel (identity linear map both ways), so consumers' pointwise `rfl`s see through it. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — top-subgroup coefficient comparison
@[implicit_reducible]
noncomputable def resTopEquivIso {Q : Type u} [Group Q] (B : Rep.{u} k Q) :
    Rep.res (Subgroup.topEquiv (G := Q)).toMonoidHom B ≅ Rep.res (⊤ : Subgroup Q).subtype B where
  hom := Rep.homEquiv.symm <| (LinearMap.id : B.V →ₗ[k] B.V).intertwiningMap_of_isIntertwiningMap
    _ _ (fun _ _ => rfl)
  inv := Rep.homEquiv.symm <| (LinearMap.id : B.V →ₗ[k] B.V).intertwiningMap_of_isIntertwiningMap
    _ _ (fun _ _ => rfl)

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- Both legs of `resTopEquivIso` are the identity of `B.V`. -/
@[simp]
lemma resTopEquivIso_inv_hom_toLinearMap {Q : Type u} [Group Q] (B : Rep.{u} k Q) :
    (resTopEquivIso B).inv.hom.toLinearMap = LinearMap.id :=
  rfl

/-- **Whole-group vs. top-subgroup cohomology comparison.** For any group `Q`,
discrete `Q`-module `B` and degree `n`, restriction to the top subgroup induces
an isomorphism `Hⁿ(⊤, B|_⊤) ≅ Hⁿ(Q, B)`.  This is the change-of-group iso for
the group isomorphism `Subgroup.topEquiv : (⊤ : Subgroup Q) ≃* Q`
 with the identity coefficient comparison. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — top-subgroup cohomology comparison
noncomputable def resTopCohomIso {Q : Type u} [Group Q] (B : Rep.{u} k Q) (n : ℕ) :
    groupCohomology (Rep.res (⊤ : Subgroup Q).subtype B) n ≅ groupCohomology B n :=
  TateCohomology.groupCohomologyIsoOfCompatiblePair
    (Subgroup.topEquiv (G := Q)) (resTopEquivIso B) n

/-- **The per-layer coefficient-level matching isomorphism** (deliverable 1,
cohomology-level clause, of task
`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-4`).  For a layer `V ⊴ G` (closed and
open normal) and every degree `m ≥ 1`, the whole-group `G ⧸ V`-cohomologies of
the two *a priori distinct* shift objects agree:

  `Hᵐ(G ⧸ V, (contShiftUp A)^V) ≅ Hᵐ(G ⧸ V, shiftUp (A^V))`.

The two `G ⧸ V`-representations `(contShiftUp A)^V = Rep.quotientToInvariants (contShiftUp A) V`
(the `V`-invariants of the global continuous coinduced shift) and
`shiftUp (A^V) = shiftUp (Rep.quotientToInvariants A V)` (the finite full-function coinduced
shift of `A^V` over `G ⧸ V`) are **not** isomorphic in general (session-1 recon:
their `k`-dimensions differ unless `V` acts trivially on `A`).  Nonetheless both
dimension-shift to the *common* target `Hᵐ⁺¹(G ⧸ V, A^V)`:

* the `contShiftUp` side via `contShiftUpLayerδIso` (at `H = ⊤`), i.e. the
  invariants SES `0 → A^V → (contInd A)^V → (contShiftUp A)^V → 0` whose middle
  term is `H`-acyclic — this consumes the layer vanishing `h1`;
* the finite side via the whole-group finite dimension-shift iso
  `shiftUp_δ_G_iso (A^V)`, whose middle term `Ind_{G⧸V}(A^V)` is acyclic
  unconditionally.

Composing the two identifications through `Hᵐ⁺¹(G ⧸ V, A^V)` (with the
top-subgroup comparison `resTopCohomIso` reconciling the `Rep.res ⊤`-flavoured
cohomology of `contShiftUpLayerδIso` with the whole-group cohomology) yields the
matching iso.  This is the coefficient-level bridge relating the finite-shift
SES infrastructure of `-2` to the global continuous shift the IH is fed at; no
new hypothesis on `A`, `h1` is the exact layer supply.  The degree is written as
`j + 1` (positive), which is exactly the `m ≥ 1` range the dimension shift needs. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift —
-- coefficient-level layer matching
@[implicit_reducible]
noncomputable def contShiftUpFiniteLayerMatchIso (A : Rep.{u} k G) (V : Subgroup G)
    [V.Normal] (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hA : IsDiscrete A)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype A))))
    (j : ℕ) :
    groupCohomology (Rep.quotientToInvariants (contShiftUp A) V) (j + 1)
      ≅ groupCohomology (TateCohomology.shiftUp (Rep.quotientToInvariants A V)) (j + 1) :=
  -- The finite whole-group dimension-shift `δ` at degree `j + 1 ≥ 1` is an iso.
  haveI hδ : IsIso (groupCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact
      (Rep.quotientToInvariants A V)) (j + 1) (j + 2) rfl) :=
    TateCohomology.shiftUp_δ_G_iso (Rep.quotientToInvariants A V) (j + 1) (by omega)
  (resTopCohomIso (Rep.quotientToInvariants (contShiftUp A) V) (j + 1)).symm
    ≪≫ contShiftUpLayerδIso A V hVc hVopen hA h1 ⊤ j
    ≪≫ resTopCohomIso (Rep.quotientToInvariants A V) (j + 2)
    ≪≫ (asIso (groupCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact
          (Rep.quotientToInvariants A V)) (j + 1) (j + 2) rfl)).symm

end ContinuousCohomology
