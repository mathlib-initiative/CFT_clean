/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroLayerProjection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeTargetProjection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuotNaturality


/-!
# The degree-`0` snake-target projection-naturality bridge (assembly)

Task `class-formations-6-1-5-2-3` (child C, assembly, of the degree-`0` target
projection-naturality bridge `class-formations-6-1-5-2`, blueprint
`\label{cf:tate-les-lc}`(i), terminal segment at `Θ⁰`).

Glue over the two algebraic inputs already landed:

* **F1** (`tateProfiniteZeroIsoQuot_naturality_zero`, child A input `…-2-1-1`) —
  `tateProfiniteMap A' A i 0` read through the universal-norm presentations is the
  `coeffInvariantsMapG i`-induced quotient map on `A^G/N_G A`;
* **F2** (`unSnakeTargetReconcileIso_hom_comp_layerQuotMap`, child B `…-2-2`) —
  `unSnakeTargetReconcileIso.hom ≫ q'_U = projA'_U`.

## The shared `i`-induced snake-target cokernel-row map

The snake-target `i`-induced map fixed by `class-formations-6-1-5-1`
(`unSnakeδ_U_comp_L₃_f`) is `unSnakeL₃X₁Iso.inv ≫ (normSnakeInputUN …).L₃.f`, whose
codomain is the *snake-input-level* object `(normSnakeInputUN …).L₃.X₂`.  That
object is only isomorphic (not definitionally equal) to the honest cokernel
`cokernel (ModuleCat.ofHom (unLayerNorm A U))` that the A-side layer projection
`projA_U` lands in; the two are identified by the cokernel-preservation iso
`PreservesCokernel.iso ShortComplex.π₂ (normVertUN …)`.  We therefore package the
shared target map, transported to the honest cokernel, as `snakeTargetInducedMap`

    snakeTargetInducedMap
      = unSnakeL₃X₁Iso.inv ≫ (normSnakeInputUN …).L₃.f
          ≫ (PreservesCokernel.iso ShortComplex.π₂ (normVertUN …)).hom
      : unSnakeTarget A' … U ⟶ cokernel (ofHom (unLayerNorm A U)),

still built out of the `class-formations-6-1-5-1` carrier `L₃.f` (the trailing
`π₂`-iso is an iso, so `unSnakeδ_U ≫ snakeTargetInducedMap = 0` still follows from
`unSnakeδ_U_comp_L₃_f` by post-composition).  Its algebraic content is the honest
`i`-induced cokernel map `(A')^G/N_{G/U}A'(U) ⟶ A^G/N_{G/U}A(U)`, characterised on
the nose by `cokernelπ_comp_snakeTargetInducedMap`.

## The deliverable bridge

Per cofinal layer `U`:

    tateδZeroSnakeTargetIso.hom ≫ tateProfiniteMap A' A i 0 ≫ projA_U
      = projA'_U ≫ snakeTargetInducedMap.

`tateδZeroSnakeTargetIso = unSnakeTargetReconcileIso ≪≫ (tateProfiniteZeroIsoQuot A').symm`,
so the LHS is `reconcile.hom ≫ (isoQuot A').inv ≫ tateProfiniteMap ≫ (isoQuot A).hom
≫ projA_U_quot ≫ cokernelIsoRangeQuotient.inv`.  Rewriting the middle by **F1** and
`projA'_U` by **F2** cancels the shared `reconcile.hom` and reduces to a
`Submodule.Quotient`-level identity: both send `[c']` (class of an invariant
`c' ∈ (A')^G`) to the layer class of `i.hom c'` in `A^G/N_{G/U}A(U)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The cokernel-preservation iso `(normSnakeInputUN …).L₃.X₂ ≅
cokernel (ofHom (unLayerNorm A U))` for the `π₂` projection of `ShortComplex`, used
to transport the snake-input-level cokernel row `L₃.f` onto the honest A-side
cokernel `projA_U` lands in.  Mirrors `unSnakeL₃X₁Iso` (which is the `π₁` analogue). -/
-- blueprint.tex cf:tate-les-lc(i) (`.L₃.X₂ ≅ A^G/N_{G/U}A(U)`, middle cokernel)
noncomputable def snakeTargetπ₂Iso (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₃.X₂
      ≅ cokernel (ModuleCat.ofHom (unLayerNorm A U)) :=
  PreservesCokernel.iso ShortComplex.π₂ (normVertUN A' A A'' i j hij hexact hmono U)

/-- **The shared `i`-induced snake-target cokernel-row map, transported to the honest
cokernel.**  `unSnakeL₃X₁Iso.inv ≫ (normSnakeInputUN …).L₃.f ≫ snakeTargetπ₂Iso.hom :
unSnakeTarget A' … U ⟶ cokernel (ofHom (unLayerNorm A U))`, the honest `i`-induced
cokernel map `(A')^G/N_{G/U}A'(U) ⟶ A^G/N_{G/U}A(U)`. -/
-- blueprint.tex cf:tate-les-lc(i) (i-induced cokernel-row map, honest form)
noncomputable def snakeTargetInducedMap (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    unSnakeTarget A' A A'' i j hij hexact hmono U
      ⟶ cokernel (ModuleCat.ofHom (unLayerNorm A U)) :=
  (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurj).inv
    ≫ (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₃.f
    ≫ (snakeTargetπ₂Iso A' A A'' i j hij hexact hmono U hsurj).hom

-- A transparent composite of known maps (iso relabels around `L₃.f`): consumers may see
-- through it at `.implicit` transparency.
attribute [implicit_reducible] snakeTargetInducedMap

/- **Characterisation of the shared `i`-induced snake-target cokernel-row map**
(element form, on layer classes) — docstring for `snakeTargetInducedMap_layerQuotMap_mk`
below; kept as a block comment because the two projection helper lemmas intervene.
`snakeTargetInducedMap` sends the honest layer
class `q'_U [c'] = unSnakeTargetLayerQuotMap [c']` of an invariant `c' ∈ (A')^G`
(which is `cokernel.π (ofHom (unResidualNorm A')) c'`, viewed in the honest cokernel
`unSnakeTarget = (A')^G/N_{G/U}A'(U)`) to the layer class `cokernel.π (ofHom (unLayerNorm A))
(i.hom c')` of `i.hom c'` in `A^G/N_{G/U}A(U)`.

This is the honest content of the `i`-induced cokernel-row map `L₃.f`, transported
to the honest cokernels.  Stated in element / layer-class form (rather than the
naked morphism identity `cokernel.π (ofHom unResidualNorm) ≫ snakeTargetInducedMap =
coeffInvariantsMapG i ≫ cokernel.π (ofHom unLayerNorm A)`) precisely so that the
left argument is presented through the codomain-`unSnakeTarget` map
`unSnakeTargetLayerQuotMap`, avoiding the multi-million-heartbeat
`unSnakeTarget ≟ cokernel (…)` `isDefEq`/`whnf` unification that the naked form
triggers (ELABORATION.md: the categorical cokernel `HasCokernel` instance over the
`invariants`/`layerUniversalNorms` carriers is a measured `whnf` offender).

Proved from the `π₁`/`π₂` cokernel-preservation identities
(`PreservesCokernel.π_iso_hom`) together with the naturality square of the
`ShortComplex` cokernel projection `cokernel.π (normVertUN …) : L₂ ⟶ L₃`; the
morphism sketch is

  `κ.τ₁ ≫ L₃.f = L₂.f ≫ κ.τ₂`  (`comm₁₂`), with
  `κ.τ₁ ≫ unSnakeL₃X₁Iso.hom = cokernel.π nv.τ₁` and
  `κ.τ₂ ≫ snakeTargetπ₂Iso.hom = cokernel.π nv.τ₂`, `L₂.f = coeffInvariantsMapG i`. -/
-- blueprint.tex cf:tate-les-lc(i) (`.L₃.X₁ ≅ (A')^G/… ` presentation, projection form)
omit [TotallyDisconnectedSpace G] in
/-- The `π₁` cokernel-preservation projection identity for `unSnakeL₃X₁Iso`, in
`cokernel.π`-form (the `π₁` analogue of `unSnakeL₀X₃Iso_hom_ι`): the `ShortComplex`
cokernel projection `κ.τ₁ = (cokernel.π (normVertUN …)).τ₁`, post-composed with the
ascribed presentation iso, is the honest cokernel projection `cokernel.π (ofHom
unResidualNorm)`. -/
theorem cokernelπ_τ₁_comp_unSnakeL₃X₁Iso_hom
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₂₃.τ₁
        ≫ (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurj).hom
      = cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)) := by
  rw [unSnakeL₃X₁Iso]
  exact PreservesCokernel.π_iso_hom ShortComplex.π₁
    (normVertUN A' A A'' i j hij hexact hmono U)

-- blueprint.tex cf:tate-les-lc(i) (`.L₃.X₂ ≅ A^G/N_{G/U}A(U)` presentation, projection form)
omit [TotallyDisconnectedSpace G] in
/-- The `π₂` cokernel-preservation projection identity for `snakeTargetπ₂Iso`, in
`cokernel.π`-form: the middle `ShortComplex` cokernel projection `κ.τ₂`, post-composed
with the ascribed presentation iso, is the honest cokernel projection `cokernel.π (ofHom
(unLayerNorm A U))`. -/
theorem cokernelπ_τ₂_comp_snakeTargetπ₂Iso_hom
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (hsurj : UNNormImageSurjAt A A'' j U) :
    (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₂₃.τ₂
        ≫ (snakeTargetπ₂Iso A' A A'' i j hij hexact hmono U hsurj).hom
      = cokernel.π (ModuleCat.ofHom (unLayerNorm A U)) := by
  rw [snakeTargetπ₂Iso]
  exact PreservesCokernel.π_iso_hom ShortComplex.π₂
    (normVertUN A' A A'' i j hij hexact hmono U)

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
-- blueprint.tex cf:tate-les-lc(i) (i-induced cokernel-row map, layer-class form)
-- Proof length (~45 lines, half of it the elaboration note; PORT_STANDARD rule 6). Necessary:
-- a three-step diagram chase (A, B, C below) through the two presentation isos, each step
-- stated in element form so the final `rw` motives stay well-typed. The reusable pieces are
-- already extracted (`cokernelπ_τ₁_comp_unSnakeL₃X₁Iso_hom`,
-- `cokernelπ_τ₂_comp_snakeTargetπ₂Iso_hom`); the strategy is direct and not circular.
theorem snakeTargetInducedMap_layerQuotMap_mk
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) (hsurj : UNNormImageSurjAt A A'' j U)
    (c' : invariants A'.ρ) :
    (snakeTargetInducedMap A' A A'' i j hij hexact hmono U hsurj).hom
        ((unSnakeTargetLayerQuotMap A' A A'' i j hij hexact hmono hA' U).hom
          (Submodule.Quotient.mk c'))
      = (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom
          (coeffInvariantsMapG A' A i c') := by
  -- Diagram chase.  Write `κ := (normSnakeInputUN …).v₂₃ = cokernel.π (normVertUN …)
  -- : L₂ ⟶ L₃` (the `ShortComplex` cokernel projection).  The two projection identities
  -- above turn `unSnakeL₃X₁Iso.inv` (step A) and `snakeTargetπ₂Iso.hom` (step C) into honest
  -- `cokernel.π`s, and the `ShortComplex`-morphism naturality `κ.comm₁₂` bridges `L₃.f`
  -- across (step B), using `L₂.f = ofHom (coeffInvariantsMapG i)` (rfl).
  --
  -- ELABORATION note (how the measured `unSnakeTarget ≟ cokernel (…)` `whnf` wall is
  -- avoided).  Every intermediate term is typed through the `normSnakeInputUN` projections
  -- (`.v₂₃.τᵢ`, `.L₃.f`, `.L₃.Xᵢ`) rather than through `cokernel (normVertUN …)` directly,
  -- so the `rw [eA, eB, eC]` motives stay *syntactically* well-typed and never force
  -- `normSnakeInputUN.L₃.X₁ ≟ (cokernel (normVertUN …)).X₁`.  Steps A/C are built with
  -- `congrArg` (not `rw` of the morphism identity) so the `κ.τᵢ ≫ iso.hom` composite is
  -- never re-elaborated under `instances` transparency.  The projection identities
  -- `cokernelπ_τᵢ_comp_*` do the single controlled unfold of the ascribed isos.
  have hA := cokernelπ_τ₁_comp_unSnakeL₃X₁Iso_hom A' A A'' i j hij hexact hmono U hsurj
  have hC := cokernelπ_τ₂_comp_snakeTargetπ₂Iso_hom A' A A'' i j hij hexact hmono U hsurj
  have hB := (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₂₃.comm₁₂
  -- Step A (element form): `unSnakeL₃X₁Iso.inv (cokernel.π (ofHom unResidualNorm) c') = v₂₃.τ₁ c'`.
  have eA : (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurj).inv.hom
        ((cokernel.π (ModuleCat.ofHom
            (unResidualNorm A' A A'' i j hij hexact hmono U))).hom c')
      = ((normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₂₃.τ₁).hom c' := by
    have h2 := congrArg
      (fun m => (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurj).inv.hom
        (ModuleCat.Hom.hom m c')) hA
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.inv_hom_apply] at h2
    exact h2.symm
  -- Step B (element form): `L₃.f (v₂₃.τ₁ c') = v₂₃.τ₂ (coeffInvariantsMapG i c')`.
  have eB : (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₃.f.hom
        (((normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₂₃.τ₁).hom c')
      = ((normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₂₃.τ₂).hom
          (coeffInvariantsMapG A' A i c') := by
    have h2 := congrArg (fun m => ModuleCat.Hom.hom m c') hB
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    exact h2
  -- Step C (element form): `snakeTargetπ₂Iso.hom (v₂₃.τ₂ x) = cokernel.π (ofHom unLayerNorm A) x`.
  have eC : ∀ x, (snakeTargetπ₂Iso A' A A'' i j hij hexact hmono U hsurj).hom.hom
        (((normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₂₃.τ₂).hom x)
      = (cokernel.π (ModuleCat.ofHom (unLayerNorm A U))).hom x := by
    intro x
    have h2 := congrArg (fun m => ModuleCat.Hom.hom m x) hC
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    exact h2
  rw [unSnakeTargetLayerQuotMap_mk, snakeTargetInducedMap]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [eA, eB, eC]

omit [TotallyDisconnectedSpace G] in
/-- **The degree-`0` snake-target projection-naturality bridge.**
Per cofinal layer `U`,

    tateδZeroSnakeTargetIso.hom ≫ tateProfiniteMap A' A i 0 ≫ projA_U
      = projA'_U ≫ snakeTargetInducedMap.

Completes `class-formations-6-1-5-2`. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 target projection-naturality bridge)
theorem tateδZeroSnakeTargetIso_hom_comp_tateProfiniteMap_comp_projA_U
    (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (tateδZeroSnakeTargetIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ≫ tateProfiniteMap A' A i 0
        ≫ projA_U A hA U.obj
      = unSnakeTargetProj A' A A'' i j hij hexact hmono h U
        ≫ snakeTargetInducedMap A' A A'' i j hij hexact hmono U.obj U.property := by
  have hF2 := unSnakeTargetReconcileIso_hom_comp_layerQuotMap
    A' A A'' i j hij hexact hmono hA' hA hA'' hi hj h U
  have hF1 := tateProfiniteZeroIsoQuot_naturality_zero A' A i hA' hA
  rw [← hF2, tateδZeroSnakeTargetIso, Iso.trans_hom, Iso.symm_hom, projA_U]
  simp only [Category.assoc]
  congr 1
  -- LHS: (isoQuot A').inv ≫ tp ≫ (isoQuot A).hom ≫ projA_U_quot ≫ cokIsoRQ.inv
  slice_lhs 1 3 => rw [hF1]
  -- goal (★): ofHom mapQ ≫ ofHom projA_U_quot ≫ cokIsoRQ.inv
  --           = unSnakeTargetLayerQuotMap … ≫ snakeTargetInducedMap
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hinv := congrArg (fun m => ModuleCat.Hom.hom m (coeffInvariantsMapG A' A i c'))
    (ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv (f := ModuleCat.ofHom (unLayerNorm A U.obj)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.mkQ_apply] at hinv
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.mapQ_apply]
  rw [projA_U_quot_mk, hinv, snakeTargetInducedMap_layerQuotMap_mk]

end ClassFieldTheory
