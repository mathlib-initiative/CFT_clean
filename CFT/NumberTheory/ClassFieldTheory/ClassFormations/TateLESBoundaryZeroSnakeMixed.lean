/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflation

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnake


/-!
# Part 9: the mixed snake input `M` and the norm factorization `N_{G/V} = π ; N_{G⧸V} ; incl`

This module is part (a) of the snake-vs-snake `δ` core for the zero-branch bridge
(`profinite-cup-8-6-1-1-2-4-1`, blueprint `\label{cf:tate-les-lc}`(i)).  It supplies
the shared foundation for the two independent naturality-`δ` children:

* the **inclusion** `incl : (\UN_V ·)^{G⧸V} ↪ (·)^G` of the `G⧸V`-invariants of a
  universal-norm layer into the full `G`-invariants of the ambient module — every
  such element is `V`-fixed (living in `A^V`) *and* `G⧸V`-fixed, hence fixed by all
  of `G`.  This is the source of the `<targetPres>` comparison consumed by `-4-1-3`;
* the **norm factorization** `unLayerNorm A'' V = π ; N_{G⧸V} ; incl` (and the
  identical factorization for the left leg `unResidualNorm`), where `π` is the
  coinvariants projection and `N_{G⧸V} = normCoinvariantsToInvariants` is the
  finite-group tying norm over `G ⧸ V` of the layer representation.  This is the crux
  that makes the mixed snake input `M`'s vertical `normVert(G⧸V) ; incl` well-typed
  and that makes both `U ⟶ M` and `N ⟶ M` point the same way.

The mixed snake input `M` itself (`unMixedSnakeInput`) — top row = `N`'s coinvariants
row over `Rep k (G⧸V)`, bottom row = `U`'s full-`G` invariants row, vertical =
`normVert(G⧸V) ; incl` — is assembled from these pieces.

## Reuse

We reuse `unLayerRep`, `unSurjColumn`, `unSurjColumn_shortExact`
(`UNSurjectivityColumn.lean`), `unLayerNorm`, `unResidualNorm`,
`invariantsRowUN_exact_and_mono` (`TateLESBoundaryZeroSnakeLayer.lean`),
`normCoinvariantsToInvariants` (`Foundations/Tate.lean`), `normVert`,
`normSnakeInput`, `coinvariantsRow_exact_and_epi` (`ProfiniteCohomology/NormSnake.lean`),
`layerNorm` (`UniversalNorms.lean`), and `fixedRep_ρ_mk_coe`
(`UniversalNormLimits.lean`).
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-3): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The inclusion `(\UN_V M)^{G⧸V} ↪ M^G` -/

/-- **A `G⧸V`-invariant of a universal-norm layer has `G`-invariant ambient value.**
An element of `invariants (unLayerRep M V).ρ = (\UN_V M)^{G⧸V}` lies in
`\UN_V M ⊆ M^V` (so it is `V`-fixed) and is fixed by the residual `G⧸V`-action;
together these give `G`-invariance of its underlying value in `M`.  This is the
universal-norm-layer analogue of `residualInvariants_coe_mem_invariants`
(`DegreeZeroFlexibilityCompareAlg.lean`). -/
-- blueprint.tex cf:tate-les-lc(i) (`(\UN_V M)^{G⧸V} ⊆ M^G`, the inclusion `incl`)
theorem unLayerInvariants_coe_mem_invariants (M : Rep k G) (V : OpenNormalSubgroup G)
    (x : invariants (unLayerRep M V).ρ) :
    ((x.val.val : Rep.quotientToInvariants M V.toSubgroup) : M)
      ∈ Representation.invariants M.ρ := by
  rw [Representation.mem_invariants]
  intro g
  have hinv := (Representation.mem_invariants (unLayerRep M V).ρ x.val).mp x.property
    (QuotientGroup.mk g)
  -- the subrepresentation action is the restriction of the residual `G⧸V`-action
  -- on `Rep.quotientToInvariants M V`, so on underlying `Rep.quotientToInvariants`-values `hinv`
  -- reads as
  -- `(Rep.quotientToInvariants M V).ρ (mk g) x.1.1 = x.1.1`.
  have hv : ((Rep.quotientToInvariants M V.toSubgroup).ρ (QuotientGroup.mk g) x.val.val
        : Rep.quotientToInvariants M V.toSubgroup) = x.val.val :=
    congrArg (fun z : unLayerRep M V => z.val) hinv
  have hM := congrArg (fun w : Rep.quotientToInvariants M V.toSubgroup => (w : M)) hv
  rw [fixedRep_ρ_mk_coe] at hM
  exact hM

/-- **The inclusion** `incl : (\UN_V M)^{G⧸V} ↪ M^G`.  For an element of
`invariants (unLayerRep M V).ρ = (\UN_V M)^{G⧸V}`, its underlying value lies in
`M` and is `G`-invariant (`unLayerInvariants_coe_mem_invariants`), so it defines a
`k`-linear map into the full `G`-invariants `M^G = invariants M.ρ`.  This is the
second half of the mixed snake input `M`'s vertical `normVert(G⧸V) ; incl`, and the
source of the `<targetPres>` cokernel comparison consumed by `-4-1-3`. -/
-- blueprint.tex cf:tate-les-lc(i) (the inclusion `incl : (\UN_V M)^{G⧸V} ↪ M^G`)
noncomputable def unLayerInvariantsIncl (M : Rep k G) (V : OpenNormalSubgroup G) :
    invariants (unLayerRep M V).ρ →ₗ[k] invariants M.ρ :=
  LinearMap.codRestrict (invariants M.ρ)
    ((invariants (M.ρ.comp V.toSubgroup.subtype)).subtype.comp
      ((layerUniversalNorms M V).subtype.comp
        (invariants (unLayerRep M V).ρ).subtype))
    (fun x => unLayerInvariants_coe_mem_invariants M V x)

attribute [implicit_reducible] unLayerInvariantsIncl

@[simp]
theorem unLayerInvariantsIncl_coe (M : Rep k G) (V : OpenNormalSubgroup G)
    (x : invariants (unLayerRep M V).ρ) :
    ((unLayerInvariantsIncl M V x : invariants M.ρ) : M)
      = ((x.val.val : Rep.quotientToInvariants M V.toSubgroup) : M) := rfl

/-! ## The norm factorization `N_{G/V} = π ; N_{G⧸V} ; incl` -/

/-- **The norm factorization for the middle/right leg** `unLayerNorm`.
The level-`V` norm `N_{G/V} : \UN_V(M) → M^G` (`unLayerNorm M V`) factors as the
coinvariants projection `π`, followed by the finite-group tying norm
`N_{G⧸V} = normCoinvariantsToInvariants` of the layer representation `unLayerRep M V`,
followed by the inclusion `incl : (\UN_V M)^{G⧸V} ↪ M^G` (`unLayerInvariantsIncl`).
This holds because `N_{G⧸V}` kills the augmentation (it factors through the
coinvariants) and its value is `G`-invariant inside the layer (`norm_subrepresentation_coe`
reduces both sides to `Representation.norm (Rep.quotientToInvariants M V).ρ`).  This is the crux
that
makes the mixed snake input `M`'s vertical `normVert(G⧸V) ; incl` well-typed and
both `U ⟶ M` and `N ⟶ M` point the same way. -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/V} = π ; N_{G⧸V} ; incl`, middle/right leg)
theorem unLayerNorm_factor (M : Rep k G) (V : OpenNormalSubgroup G) :
    unLayerNorm M V
      = (unLayerInvariantsIncl M V).comp
          ((normCoinvariantsToInvariants (unLayerRep M V)).hom.comp
            (Representation.Coinvariants.mk (unLayerRep M V).ρ)) := by
  ext x
  change ((unLayerNorm M V x : invariants M.ρ) : M)
    = ((unLayerInvariantsIncl M V
        ((normCoinvariantsToInvariants (unLayerRep M V)).hom
          (Representation.Coinvariants.mk (unLayerRep M V).ρ x)) : invariants M.ρ) : M)
  rw [unLayerNorm_coe, unLayerInvariantsIncl_coe, layerNorm]
  -- the norm of the subrepresentation `unLayerRep` is the restriction of the ambient
  -- residual norm `Representation.norm (Rep.quotientToInvariants M V).ρ`
  -- (`norm_subrepresentation_coe`).
  exact congrArg (fun z : Rep.quotientToInvariants M V.toSubgroup => (z : M))
    (norm_subrepresentation_coe (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNorms M V)
      (layerUniversalNorms_le_comap M V) x).symm

/-! ## The left-column inclusion and factorization `unResidualNorm = π ; N_{G⧸V} ; incl` -/

/-- **A `G⧸V`-invariant of the residual layer has `G`-invariant ambient `A`-value.**
The residual layer `unResidualRep A A'' j V` is a subrepresentation of
`unLayerRep A V ⊆ Rep.quotientToInvariants A V`, so an element of its `G⧸V`-invariants is `V`-fixed
(living in `A^V`) and `G⧸V`-fixed, hence `G`-invariant in `A`.  Same mechanism as
`unLayerInvariants_coe_mem_invariants`. -/
-- blueprint.tex cf:tate-les-lc(i) (`(A'(V))^{G⧸V} ⊆ A^G` on ambient values)
theorem unResidualInvariants_coe_mem_invariants (A A'' : Rep k G) (j : A ⟶ A'')
    (V : OpenNormalSubgroup G) (y : invariants (unResidualRep A A'' j V).ρ) :
    ((y.val.val.val : Rep.quotientToInvariants A V.toSubgroup) : A) ∈ Representation.invariants A.ρ
        := by
  rw [Representation.mem_invariants]
  intro g
  have hinv := (Representation.mem_invariants (unResidualRep A A'' j V).ρ y.val).mp y.property
    (QuotientGroup.mk g)
  have hv : ((Rep.quotientToInvariants A V.toSubgroup).ρ (QuotientGroup.mk g) y.val.val.val
        : Rep.quotientToInvariants A V.toSubgroup) = y.val.val.val :=
    congrArg (fun z : unResidualRep A A'' j V => z.val.val) hinv
  have hA := congrArg (fun w : Rep.quotientToInvariants A V.toSubgroup => (w : A)) hv
  rw [fixedRep_ρ_mk_coe] at hA
  exact hA

/-- **The `i`-preimage of a `G⧸V`-invariant residual element is `G`-invariant in `A'`.**
For `y ∈ (A'(V))^{G⧸V} = invariants (unResidualRep A A'' j V).ρ`, the unique
`i`-preimage `unResidualPreimage .. y.1 ∈ A'` is `G`-invariant: its image under the
mono `i.hom` is the `G`-invariant `A`-value of `y`
(`unResidualInvariants_coe_mem_invariants`), so equivariance of `i` plus injectivity
give `G`-invariance in `A'`. -/
-- blueprint.tex cf:tate-les-lc(i) (`(A'(V))^{G⧸V} ↪ (A')^G` via the `i`-preimage)
theorem unResidualPreimage_mem_invariants_G (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G)
    (y : invariants (unResidualRep A A'' j V).ρ) :
    unResidualPreimage A' A A'' i j hexact hmono V y.val ∈ Representation.invariants A'.ρ := by
  rw [Representation.mem_invariants]
  intro g
  refine hmono ?_
  change i.hom (A'.ρ g (unResidualPreimage A' A A'' i j hexact hmono V y.val))
    = i.hom (unResidualPreimage A' A A'' i j hexact hmono V y.val)
  rw [Rep.hom_comm_apply i, unResidualPreimage_spec, unResidualToA_apply]
  exact (Representation.mem_invariants A.ρ _).mp
    (unResidualInvariants_coe_mem_invariants A A'' j V y) g

/-- **The left-column inclusion** `incl : (A'(V))^{G⧸V} ↪ (A')^G`.  It sends a
`G⧸V`-invariant residual element to the `i`-preimage of its ambient value
(`unResidualPreimage`), which lands in `(A')^G = invariants A'.ρ`
(`unResidualPreimage_mem_invariants_G`).  This is the column-`1` component of the
mixed snake input `M`'s vertical `normVert(G⧸V) ; incl`. -/
-- blueprint.tex cf:tate-les-lc(i) (left-column inclusion `incl`)
noncomputable def unResidualInvariantsIncl (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G) :
    invariants (unResidualRep A A'' j V).ρ →ₗ[k] invariants A'.ρ :=
  LinearMap.codRestrict (invariants A'.ρ)
    ((unResidualPreimage A' A A'' i j hexact hmono V).comp
      (invariants (unResidualRep A A'' j V).ρ).subtype)
    (fun y => unResidualPreimage_mem_invariants_G A' A A'' i j hexact hmono V y)

@[simp]
theorem unResidualInvariantsIncl_coe (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G)
    (y : invariants (unResidualRep A A'' j V).ρ) :
    ((unResidualInvariantsIncl A' A A'' i j hexact hmono V y : invariants A'.ρ) : A')
      = unResidualPreimage A' A A'' i j hexact hmono V y.val := rfl

/-- **The norm factorization for the left leg** `unResidualNorm`.  The residual
level-`V` norm `N_{G/V} : A'(V) → (A')^G` factors as the coinvariants projection
`π`, the finite-group tying norm `N_{G⧸V} = normCoinvariantsToInvariants` of the
residual layer `unResidualRep A A'' j V`, and the left-column inclusion
`incl : (A'(V))^{G⧸V} ↪ (A')^G` (`unResidualInvariantsIncl`).  Because `i` is a mono,
it suffices to check the identity after `i.hom`, where both sides become
`Representation.norm (Rep.quotientToInvariants A V).ρ` of the underlying value
(`unResidualNorm_ihom_coe` on the left, `unResidualPreimage_spec` + two applications
of `norm_subrepresentation_coe` on the right). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{G/V} = π ; N_{G⧸V} ; incl`, left leg)
theorem unResidualNorm_factor (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G) :
    unResidualNorm A' A A'' i j hij hexact hmono V
      = (unResidualInvariantsIncl A' A A'' i j hexact hmono V).comp
          ((normCoinvariantsToInvariants (unResidualRep A A'' j V)).hom.comp
            (Representation.Coinvariants.mk (unResidualRep A A'' j V).ρ)) := by
  ext x
  refine hmono ?_
  change i.hom ((unResidualNorm A' A A'' i j hij hexact hmono V x : invariants A'.ρ) : A')
    = i.hom ((unResidualInvariantsIncl A' A A'' i j hexact hmono V
        ((normCoinvariantsToInvariants (unResidualRep A A'' j V)).hom
          (Representation.Coinvariants.mk (unResidualRep A A'' j V).ρ x)) : invariants A'.ρ) : A')
  rw [unResidualNorm_ihom_coe, unResidualInvariantsIncl_coe, unResidualPreimage_spec,
    unResidualToA_apply, unLayerNorm_coe, layerNorm]
  -- both sides equal `Representation.norm (Rep.quotientToInvariants A V).ρ` of the underlying
  -- value:
  -- the LHS directly, the RHS after peeling the two nested subrepresentations
  -- `unResidualRep ⊆ unLayerRep ⊆ Rep.quotientToInvariants` (`norm_subrepresentation_coe`, pushed
  -- to
  -- ambient `A`-values by `congrArg`).
  have e1 := congrArg
    (fun w : (layerUniversalNorms A V) => ((w : Rep.quotientToInvariants A V.toSubgroup) : A))
    (norm_subrepresentation_coe (unLayerRep A V) (unResidualA' A A'' j V)
      (unResidualA'_le_comap A A'' j V) x)
  have e2 := congrArg (fun w : Rep.quotientToInvariants A V.toSubgroup => (w : A))
    (norm_subrepresentation_coe (Rep.quotientToInvariants A V.toSubgroup) (layerUniversalNorms A V)
      (layerUniversalNorms_le_comap A V) x.val)
  exact e2.symm.trans e1.symm

/-! ## The inclusion morphism of short complexes `incl : N-invariants row ⟶ U-invariants row`

The three column inclusions `incl` (`unResidualInvariantsIncl` on `X₁`,
`unLayerInvariantsIncl` on `X₂`/`X₃`) assemble into a morphism of short complexes
over `ModuleCat.{u} k` from the `G⧸V`-invariants row of the `\UN`-column
`(unSurjColumn A A'' j V).map (Rep.invariantsFunctor k (G⧸V))` to the full-`G`
invariants row `(ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)`.  The two
commuting squares are the ambient-value naturality of the inclusion: on the left,
`i.hom` transports the residual `i`-preimage to the layer value
(`unResidualPreimage_spec` + `unResidualToA_apply`); on the right, `j.hom` on layer
values is the layer norm map `N_V(j)` (`fixedRepMap_val` + `unNormImageMap_coe`). -/

/-- **Left commuting square of the inclusion morphism (on underlying `A`-values).**
For `y ∈ (A'(V))^{G⧸V}`, transporting the left inclusion along `i.hom` recovers the
middle inclusion on the layer value: `i.hom (incl₁ y) = incl₂ (subtype-image of y)`.
Reduces to `unResidualPreimage_spec` + `unResidualToA_apply` on the left and
`unLayerInvariantsIncl_coe` on the right; both sides are the ambient `A`-value of `y`. -/
-- blueprint.tex cf:tate-les-lc(i) (left square of the inclusion morphism)
theorem unResidualInvariantsIncl_ihom_coe (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G)
    (y : invariants (unResidualRep A A'' j V).ρ) :
    i.hom ((unResidualInvariantsIncl A' A A'' i j hexact hmono V y : invariants A'.ρ) : A')
      = ((unLayerInvariantsIncl A V
          ((Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map (unSurjColumn A A'' j V).f y)
            : invariants A.ρ) : A) := by
  rw [unResidualInvariantsIncl_coe, unResidualPreimage_spec, unResidualToA_apply,
    unLayerInvariantsIncl_coe]
  rfl

/-- **Right commuting square of the inclusion morphism (on underlying `A''`-values).**
For `x ∈ (\UN_V A)^{G⧸V}`, `j.hom (incl₂ x) = incl₃ (N_V(j) x)` on ambient values.
Reduces to `unLayerInvariantsIncl_coe`, `unNormImageMap_coe`, and `fixedRepMap_val`
(the layer norm map `N_V(j)` is `j.hom` on the underlying value). -/
-- blueprint.tex cf:tate-les-lc(i) (right square of the inclusion morphism)
theorem unLayerInvariantsIncl_jhom_coe (A A'' : Rep k G) (j : A ⟶ A'')
    (V : OpenNormalSubgroup G) (x : invariants (unLayerRep A V).ρ) :
    j.hom ((unLayerInvariantsIncl A V x : invariants A.ρ) : A)
      = ((unLayerInvariantsIncl A'' V
          ((Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map (unNormImageRepHom A A'' j V) x)
            : invariants A''.ρ) : A'') := by
  rw [unLayerInvariantsIncl_coe, unLayerInvariantsIncl_coe]
  change j.hom _ = ((((unNormImageRepHom A A'' j V).hom x.val).val
      : Rep.quotientToInvariants A'' V.toSubgroup) : A'')
  rw [unNormImageRepHom_hom_apply, unNormImageMap_coe, fixedRepMap_val]

/-- **The inclusion morphism of short complexes** `incl : N-invariants row ⟶ U-invariants row`.
From the `G⧸V`-invariants row of the `\UN`-column
`(unSurjColumn A A'' j V).map (Rep.invariantsFunctor k (G⧸V))` to the full-`G`
invariants row `(ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)`, with
columns the inclusions `unResidualInvariantsIncl`, `unLayerInvariantsIncl A V`,
`unLayerInvariantsIncl A'' V`.  This is the second factor of the mixed snake input
`M`'s vertical `normVert(G⧸V) ; incl`. -/
-- blueprint.tex cf:tate-les-lc(i) (the inclusion morphism `incl`)
noncomputable def unInvariantsInclVert (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G) :
    (unSurjColumn A A'' j V).map (Rep.invariantsFunctor k (G ⧸ V.toSubgroup))
      ⟶ (ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G) :=
  ShortComplex.homMk
    (ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V))
    (ModuleCat.ofHom (unLayerInvariantsIncl A V))
    (ModuleCat.ofHom (unLayerInvariantsIncl A'' V))
    (by
      -- LEFT square: `incl₁ ≫ (invariants).map i = (invariants).map (subtype) ≫ incl₂`;
      -- reduces to `unResidualInvariantsIncl_ihom_coe`.
      refine ModuleCat.hom_ext (LinearMap.ext fun y => Subtype.ext ?_)
      exact unResidualInvariantsIncl_ihom_coe A' A A'' i j hexact hmono V y)
    (by
      -- RIGHT square: `incl₂ ≫ (invariants).map j = (invariants).map (N_V j) ≫ incl₃`;
      -- reduces to `unLayerInvariantsIncl_jhom_coe`.
      refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
      exact unLayerInvariantsIncl_jhom_coe A A'' j V x)

attribute [implicit_reducible] unInvariantsInclVert

@[simp] lemma unInvariantsInclVert_τ₁ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G) :
    (unInvariantsInclVert A' A A'' i j hij hexact hmono V).τ₁
      = ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V) := rfl

@[simp] lemma unInvariantsInclVert_τ₂ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G) :
    (unInvariantsInclVert A' A A'' i j hij hexact hmono V).τ₂
      = ModuleCat.ofHom (unLayerInvariantsIncl A V) := rfl

@[simp] lemma unInvariantsInclVert_τ₃ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G) :
    (unInvariantsInclVert A' A A'' i j hij hexact hmono V).τ₃
      = ModuleCat.ofHom (unLayerInvariantsIncl A'' V) := rfl

/-! ## The mixed snake input `M` -/

/-- **The mixed vertical `normVert(G⧸V) ; incl`.**  For the level-`V`
`\UN`-surjectivity SES, the vertical morphism of short complexes over
`ModuleCat.{u} k` from the coinvariants row of the `\UN`-column
`(unSurjColumn A A'' j V).map (Rep.coinvariantsFunctor k (G⧸V))` to the full-`G`
invariants row `(ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)`.  It is
the finite-group tying norm over `G⧸V` (`normVert`) followed by the inclusion
`unInvariantsInclVert`; the two commuting squares come for free from the two
composing morphisms of short complexes. -/
-- blueprint.tex cf:tate-les-lc(i) (mixed vertical `normVert(G⧸V) ; incl`)
noncomputable def unMixedVert (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G)
    [Finite (G ⧸ V.toSubgroup)] :
    (unSurjColumn A A'' j V).map (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup))
      ⟶ (ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G) :=
  normVert (unSurjColumn A A'' j V) ≫ unInvariantsInclVert A' A A'' i j hij hexact hmono V

attribute [implicit_reducible] unMixedVert

/-- **The mixed snake input `M`.**  For the level-`V` `\UN`-surjectivity hypothesis
`hV : UNNormImageSurjAt A A'' j V`, the `ShortComplex.SnakeInput` over
`ModuleCat.{u} k` whose top row is the coinvariants row of the `\UN`-column (same as
`normSnakeInput (unSurjColumn_shortExact A A'' j V hV)`, right exact + epi from
`coinvariantsRow_exact_and_epi`), whose bottom row is the full-`G` invariants row
(same as `normSnakeInputUN`, left exact + mono from `invariantsRowUN_exact_and_mono`),
and whose vertical is the mixed leg `unMixedVert = normVert(G⧸V) ; incl`.  Both the
`U`-snake and the `N`-snake map into `M`.  Mirrors
`ContinuousCohomology.normSnakeInput` / `normSnakeInputUN`. -/
-- blueprint.tex cf:tate-les-lc(i) (the mixed snake input `M`)
noncomputable def unMixedSnakeInput (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G)
    [Finite (G ⧸ V.toSubgroup)] (hV : UNNormImageSurjAt A A'' j V) :
    ShortComplex.SnakeInput (ModuleCat.{u} k) where
  L₀ := kernel (unMixedVert A' A A'' i j hij hexact hmono V)
  L₁ := (unSurjColumn A A'' j V).map (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup))
  L₂ := (ShortComplex.mk i j hij).map (Rep.invariantsFunctor k G)
  L₃ := cokernel (unMixedVert A' A A'' i j hij hexact hmono V)
  v₀₁ := kernel.ι _
  v₁₂ := unMixedVert A' A A'' i j hij hexact hmono V
  v₂₃ := cokernel.π _
  w₀₂ := kernel.condition _
  w₁₃ := cokernel.condition _
  h₀ := kernelIsKernel _
  h₃ := cokernelIsCokernel _
  L₁_exact := (coinvariantsRow_exact_and_epi (unSurjColumn_shortExact A A'' j V hV)).1
  epi_L₁_g := (coinvariantsRow_exact_and_epi (unSurjColumn_shortExact A A'' j V hV)).2
  L₂_exact := (invariantsRowUN_exact_and_mono A' A A'' i j hij hexact hmono).1
  mono_L₂_f := (invariantsRowUN_exact_and_mono A' A A'' i j hij hexact hmono).2

attribute [implicit_reducible] unMixedSnakeInput

end ClassFieldTheory
