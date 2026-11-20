/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibleFamilyResidual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SurjectivityColumn


/-!
# Part 9: faithful `\UN`-based layer identification isos on the surjectivity column

This module is the blueprint-faithful (`\UN`-based) replacement for the
`normImage`-based layer identification isos of
`CFT/ClassFormations/SurjectivityColumnLayerIso.lean`.

Building on the faithful residual objects
(`unResidualFixed`/`unResidualSub` and the `unResidualSub_invt`/`_transition_le`
lemmas from `UNFlexibleFamilyResidual.lean`) and the faithful surjectivity column
`unSurjColumn` + `unSurjColumn_shortExact` from `UNSurjectivityColumn.lean`, we
identify the left leg `A'(U) ⊆ (A')^U` of the flexibility diagram with the left
term `(unSurjColumn A A'' j U).X₁ = unResidualRep A A'' j U`
(the residual `G/U`-subrepresentation `A'(U) = ker(N_U(j)) ⊆ \UN_U(A)`).

**Difference from the `normImage` version.** In the old file the target `X₁` was
the *trivial* `G/U`-representation `Rep.trivial k (G/U) (residualA')`, so both
sides carried the trivial action and the comparison reduced to the fact that
residual elements are `G`-invariant. Here `X₁ = unResidualRep A A'' j U` carries
the *nontrivial* residual `G/U`-action, so the layer iso is a genuine morphism of
`G/U`-representations: it is the (co)restriction of the equivariant layer map
`fixedRepMap A' A i U`, whose equivariance is `Rep.hom_comm_apply`.

## Main definitions

* `ClassFieldTheory.unResidualRepFaithful` — `A'(U) ⊆ (A')^U` (on `\UN`),
  packaged as a residual `G/U`-subrepresentation via `unResidualSub_invt`.
* `ClassFieldTheory.unSurjColumnResidualLayerRepIso` — the `G/U`-representation
  iso `unResidualRepFaithful ≅ (unSurjColumn A A'' j U).X₁`.
* `ClassFieldTheory.unSurjColumnResidualLayerIso` — the induced Tate-cohomology
  iso in every degree `n`.

## Main results

* `ClassFieldTheory.unSurjColumnResidualLayerRepIso_hom_coe` — underlying value
  of the forward iso.
* `ClassFieldTheory.unSurjColumnResidualLayerRepIso_norm_transition` —
  compatibility with the norm transitions `N_{U/V}`.

## Reuse

`unSurjColumn`, `unLayerRep`, `unResidualRep`, `unResidualSub`,
`unResidualSub_invt`, `unResidualSub_transition_le`, `mem_unResidualFixed`,
`fixedRepMap`, `fixedRepMap_val`, `fixedRepMap_layerNormTransition`,
`tateCohomology`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## `A'(U) ⊆ (A')^U` as a residual `G/U`-subrepresentation -/

/-- The `le_comap` form of the `G/U`-invariance of the faithful residual
`A'(U) ⊆ (A')^U`, extracted from `unResidualSub_invt`. -/
-- blueprint.tex cf:flexibility (`A'(U)` is a `G/U`-submodule)
theorem unResidualSub_le_comap (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup) :
    unResidualSub A' A A'' i j U ≤
      (unResidualSub A' A A'' i j U).comap ((Rep.quotientToInvariants A' U.toSubgroup).ρ g) :=
  (Rep.quotientToInvariants A' U.toSubgroup).ρ.mem_invtSubmodule.mp
    (unResidualSub_invt A' A A'' i j U) g

/-- **The faithful residual `A'(U) ⊆ (A')^U` as a `G/U`-subrepresentation.**  On
the faithful universal norms: the residual submodule `unResidualSub` of `(A')^U`,
carrying the restricted residual `G/U`-action. This is the honest analogue of
`FlexibleFamily.residualRep` for the `\UN`-based residual objects. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U) ⊆ (A')^U` as a `G/U`-module)
@[reducible] noncomputable def unResidualRepFaithful (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (U : OpenNormalSubgroup G) : Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) (unResidualSub A' A A'' i j U)
    (unResidualSub_le_comap A' A A'' i j U)

/-! ## The faithful layer identification iso -/

/-- **Underlying-value helper.**  For `v ∈ unResidualSub` the layer map value
`i(v) = (fixedRepMap i).hom v` lands in `\UN_U(A) = layerUniversalNorms A U` and
is killed by `N_U(j)`, i.e. lies in `A'(U) = unResidualA'`. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem unSurjColumnResidualLayerRepIso_forward (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (v : unResidualSub A' A A'' i j U) :
    ∃ hUN : (fixedRepMap A' A i U.toSubgroup).hom (v : Rep.quotientToInvariants A' U.toSubgroup)
        ∈ layerUniversalNorms A U,
      (⟨(fixedRepMap A' A i U.toSubgroup).hom (v : Rep.quotientToInvariants A' U.toSubgroup), hUN⟩ :
          layerUniversalNorms A U) ∈ unResidualA' A A'' j U := by
  have hz : (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap (v : Rep.quotientToInvariants A'
      U.toSubgroup)
      ∈ unResidualFixed A A'' j U := Submodule.mem_comap.mp v.property
  obtain ⟨hUN, hj⟩ := mem_unResidualFixed.mp hz
  refine ⟨hUN, ?_⟩
  rw [mem_unResidualA']
  apply Subtype.ext
  rw [unNormImageMap_coe]
  apply Subtype.ext
  rw [fixedRepMap_val]
  simpa using hj

/-- `j` kills the underlying `A`-value of a residual element `z ∈ A'(U) = ker N_U(j)`. -/
theorem unResidualA'_jhom_coe_eq_zero (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (z : unResidualA' A A'' j U) :
    j.hom (((z : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) : A) = 0 := by
  have hz0 : ((unNormImageMap A A'' j U (z : layerUniversalNorms A U)
        : layerUniversalNorms A'' U) : Rep.quotientToInvariants A'' U.toSubgroup) = 0 := by
    rw [mem_unResidualA'.mp z.property]; rfl
  rw [unNormImageMap_coe] at hz0
  have := congrArg (Subtype.val) hz0
  rw [fixedRepMap_val] at this
  simpa using this

/-- **Surjectivity input of the faithful layer iso.**  Every residual element
`z ∈ A'(U) = unResidualA'` is the layer-map image `(fixedRepMap i).hom v` of some
`v ∈ unResidualSub`: exactness gives `(z : A) = i w`, and `w` is `U`-fixed because `i` is
mono. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem unSurjColumnResidualLayer_exists_preimage (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (z : unResidualA' A A'' j U) :
    ∃ v : unResidualSub A' A A'' i j U,
      (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap
          (v : Rep.quotientToInvariants A' U.toSubgroup)
        = ((z : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) := by
  -- `z : unResidualA' ⊆ \UN_U(A)`, so `j.hom (z : A) = 0`, and by exactness
  -- `(z : A) = i w`.  `w` is `G`-invariant, hence `U`-fixed and in `unResidualSub`.
  have hjz := unResidualA'_jhom_coe_eq_zero A A'' j U z
  obtain ⟨w, hw⟩ := (hexact _).mp hjz
  -- `w` is only `U`-fixed (universal norms lie in `A^U`, not `A^G`): for
  -- `s ∈ U`, `i(ρ s w) = ρ s (i w) = ρ s (z : A) = (z : A) = i w`, and `i` mono.
  have hzfix : ∀ s : U.toSubgroup,
      A.ρ (s : G) (((z : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) : A)
        = (((z : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) : A) :=
    (Representation.mem_invariants _ _).mp
      ((z : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup).property
  have hwfix : w ∈ invariants (A'.ρ.comp U.toSubgroup.subtype) := by
    refine (Representation.mem_invariants _ _).mpr (fun s => ?_)
    apply hmono
    change i.hom (A'.ρ (s : G) w) = i.hom w
    rw [Rep.hom_comm_apply i (s : G) w,
      show i.hom w = (((z : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) :
          A) from hw,
      hzfix s]
  -- `⟨w, hwfix⟩ ∈ unResidualSub`
  have hzA : (fixedRepMap A' A i U.toSubgroup).hom.toLinearMap
        (⟨w, hwfix⟩ : Rep.quotientToInvariants A' U.toSubgroup)
      = ((z : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup) := by
    apply Subtype.ext
    change (((fixedRepMap A' A i U.toSubgroup).hom (⟨w, hwfix⟩ : Rep.quotientToInvariants A'
        U.toSubgroup)
        : Rep.quotientToInvariants A U.toSubgroup) : A) = _
    rw [fixedRepMap_val]
    exact hw
  have hsub : (⟨w, hwfix⟩ : Rep.quotientToInvariants A'
      U.toSubgroup) ∈ unResidualSub A' A A'' i j U := by
    rw [unResidualSub, Submodule.mem_comap, hzA]
    exact mem_unResidualFixed.mpr ⟨(z : layerUniversalNorms A U).property, hjz⟩
  exact ⟨⟨⟨w, hwfix⟩, hsub⟩, hzA⟩

-- `hij` is carried for the statement (the left-exact hypotheses of the column) but the
-- construction only uses `hexact` and `hmono`.
set_option linter.unusedVariables false in
/-- **The faithful `A'(U)` layer iso** (`cf:tate-les-lc`(i)).  The residual leg
`unResidualRepFaithful = A'(U) ⊆ (A')^U` of the flexibility diagram is isomorphic,
as a `G/U`-representation, to the left term
`(unSurjColumn A A'' j U).X₁ = unResidualRep A A'' j U = A'(U) ⊆ \UN_U(A)`.  The
underlying isomorphism is the (co)restriction of the equivariant layer map
`fixedRepMap A' A i U`; injectivity is `hmono`, surjectivity is exactness
(`hexact`), equivariance is `Rep.hom_comm_apply`.  The load-bearing left-exact
hypotheses `hij`, `hexact`, `hmono` are carried exactly. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U)` layer: `unResidualSub ≅ unResidualA'`)
noncomputable def unSurjColumnResidualLayerRepIso (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) :
    unResidualRepFaithful A' A A'' i j U ≅ (unSurjColumn A A'' j U).X₁ := by
  refine Rep.mkIso <| Representation.Equiv.mk (LinearEquiv.ofBijective
    ((((fixedRepMap A' A i U.toSubgroup).hom.toLinearMap.comp
          (unResidualSub A' A A'' i j U).subtype).codRestrict
        (layerUniversalNorms A U) (fun v =>
          (unSurjColumnResidualLayerRepIso_forward A' A A'' i j U v).choose)).codRestrict
      (unResidualA' A A'' j U) (fun v =>
        (unSurjColumnResidualLayerRepIso_forward A' A A'' i j U v).choose_spec))
    ⟨?_, ?_⟩) ?_
  · -- injective
    intro v w hvw
    refine Subtype.ext (Subtype.ext (hmono ?_))
    have : ((fixedRepMap A' A i U.toSubgroup).hom (v : Rep.quotientToInvariants A' U.toSubgroup)
          : Rep.quotientToInvariants A U.toSubgroup)
        = ((fixedRepMap A' A i U.toSubgroup).hom (w : Rep.quotientToInvariants A' U.toSubgroup)
          : Rep.quotientToInvariants A U.toSubgroup) :=
      congrArg (fun z => ((z : layerUniversalNorms A U) : Rep.quotientToInvariants A U.toSubgroup))
        (congrArg Subtype.val hvw)
    have h2 := congrArg (Subtype.val) this
    rwa [fixedRepMap_val, fixedRepMap_val] at h2
  · -- surjective (`unSurjColumnResidualLayer_exists_preimage`)
    intro z
    obtain ⟨v, hv⟩ := unSurjColumnResidualLayer_exists_preimage A' A A'' i j hexact hmono U z
    exact ⟨v, Subtype.ext (Subtype.ext hv)⟩
  · -- equivariance: forward map is the equivariant layer map `fixedRepMap i`
    intro g
    refine LinearMap.ext fun v => ?_
    apply Subtype.ext
    apply Subtype.ext
    -- both sides reduce to the ambient `Rep.quotientToInvariants A`-action commuting with
    -- `fixedRepMap i`
    change ((fixedRepMap A' A i U.toSubgroup).hom
          ((Rep.quotientToInvariants A' U.toSubgroup).ρ g (v : Rep.quotientToInvariants A'
              U.toSubgroup))
        : Rep.quotientToInvariants A U.toSubgroup)
      = (Rep.quotientToInvariants A U.toSubgroup).ρ g
          ((fixedRepMap A' A i U.toSubgroup).hom (v : Rep.quotientToInvariants A' U.toSubgroup)
            : Rep.quotientToInvariants A U.toSubgroup)
    exact Rep.hom_comm_apply (fixedRepMap A' A i U.toSubgroup) g _

/-- **Underlying value of the faithful forward layer iso.**  For
`v ∈ unResidualRepFaithful`, the forward map sends `v` to the residual element
`i(v) ∈ A'(U) = unResidualA'`, whose underlying `A^U`-value is
`(fixedRepMap i).hom v`. -/
-- blueprint.tex cf:tate-les-lc(i)
theorem unSurjColumnResidualLayerRepIso_hom_coe (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G)
    (v : unResidualRepFaithful A' A A'' i j U) :
    (((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom.hom v).val.val
          : Rep.quotientToInvariants A U.toSubgroup)
      = (fixedRepMap A' A i U.toSubgroup).hom (v.val : Rep.quotientToInvariants A' U.toSubgroup) :=
  rfl

/-! ## Norm-transition compatibility -/

/-- The norm transition `N_{U/V}` on the faithful residual leg
`A'(U) ⊆ (A')^U`, the restriction of `layerNormTransition (A := A') h` to
`unResidualSub` (well-defined by `unResidualSub_transition_le`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_{U/V}` on the faithful `A'(U)`)
noncomputable def unResidualFaithfulTransition (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    unResidualSub A' A A'' i j V →ₗ[k] unResidualSub A' A A'' i j U :=
  LinearMap.restrict (layerNormTransition (A := A') h) (fun _ hx =>
    unResidualSub_transition_le A' A A'' i j h (Submodule.mem_map_of_mem hx))

@[simp]
theorem unResidualFaithfulTransition_coe (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (v : unResidualSub A' A A'' i j V) :
    ((unResidualFaithfulTransition A' A A'' i j h v : unResidualSub A' A A'' i j U)
        : Rep.quotientToInvariants A' U.toSubgroup)
      = layerNormTransition (A := A') h (v : Rep.quotientToInvariants A' V.toSubgroup) :=
  rfl

/-- **Norm-transition compatibility of the faithful layer iso.**  For `V ≤ U`, the
forward layer iso intertwines the residual norm transition `N_{U/V}` on the
faithful leg `A'(V) ⊆ (A')^V` (`unResidualFaithfulTransition`) with the norm
transition `N_{U/V}` on the `X₁ = \UN_U(A)` side (`layerNormTransition (A := A)`).
On underlying `A^U`-values this is naturality of the norm along `i`
(`fixedRepMap_layerNormTransition`). -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U)` layer iso vs `N_{U/V}`)
theorem unSurjColumnResidualLayerRepIso_norm_transition (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : V ≤ U)
    (v : unResidualRepFaithful A' A A'' i j V) :
    (((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).hom.hom
          (unResidualFaithfulTransition A' A A'' i j h v)).val.val
          : Rep.quotientToInvariants A U.toSubgroup)
      = layerNormTransition (A := A) h
          ((fixedRepMap A' A i V.toSubgroup).hom (v.val : Rep.quotientToInvariants A'
              V.toSubgroup)) := by
  rw [unSurjColumnResidualLayerRepIso_hom_coe A' A A'' i j hij hexact hmono]
  apply Subtype.ext
  rw [unResidualFaithfulTransition_coe]
  exact fixedRepMap_layerNormTransition A' A i h (v.val : Rep.quotientToInvariants A' V.toSubgroup)

/-- **The faithful `A'(U)` Tate-layer iso** (`cf:tate-les-lc`(i)).  Apply
`tateCohomologyFunctor n` to the underlying `G/U`-representation iso
`unSurjColumnResidualLayerRepIso`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'(U)` layer: `unResidualSub ≅ unResidualA'`)
noncomputable def unSurjColumnResidualLayerIso (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (n : ℤ) :
    tateCohomology (unSurjColumn A A'' j U).X₁ n ≅
      tateCohomology (unResidualRepFaithful A' A A'' i j U) n :=
  (tateCohomologyFunctor n).mapIso
    (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono U).symm

end ClassFieldTheory
