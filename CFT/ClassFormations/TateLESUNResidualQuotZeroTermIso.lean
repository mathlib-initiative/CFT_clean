/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESUNNormQuotZeroInput
import CFT.ClassFormations.TateLESUNNormQuotZeroTermIso
import CFT.ClassFormations.TateLESUNResidualIntersection
import CFT.ClassFormations.TateLESBoundaryZeroSnake

/-!
# Part 9: residual/left term iso of the degree-`0` UN-norm-quotient `J`-limit

Task `class-formations-6-2-2-2-2-2-1-3-3-2-1` (residual/left term iso child of the
LEFT-term identification `class-formations-6-2-2-2-2-2-1-3-3-2`, itself a child of
the TRUE identification iso `class-formations-6-2-2-2-2-2-1-3-3`).

This module builds the **residual / leading (left) term isomorphism** for the
degree-`0` UN-norm-quotient `J`-limit complex `unNormQuotZeroLimitComplex`
(`TateLESUNNormQuotZeroLimit.lean`), mirroring `unNormQuotZeroTermIso`
(`TateLESUNNormQuotZeroTermIso.lean`, the sibling middle/right iso) exactly, but
for the **residual diagram** `unResidualQuotDiagram A' A A'' i j hij hexact hmono`
(denominator `unResidualDenom … V = range (unResidualNorm … V)`, numerator the full
`(A')^G = invariants A'.ρ`) in place of the UN-norm diagram `unNormQuotDiagram B`.

The construction has the same three steps as the sibling middle/right template:

* `unResidualQuotLimitCone` / `unResidualQuotLimitConeIsLimit` — a *direct* limit
  cone for the covariant diagram `unResidualQuotDiagram …` over
  `OpenNormalSubgroup G`, with vertex the concrete `k`-submodule inverse limit
  `unResidualQuotLimitSub …` and legs the coherent-family evaluations
  `unResidualQuotLimitSubEval`.  Because the numerator is the constant `(A')^G` and
  the transitions are identity-numerator quotient maps, this is the exact untwisted
  analogue of `layerTateZeroLimitCone` and of `unNormQuotLimitCone`.
* `unResidualQuotZeroTermIso` — the term isomorphism
  `limit ((…).ι ⋙ unResidualQuotDiagram …) ≅ (A')^G / N_G A'`, obtained by
  cofinality of `J` (`unNormImageSurjProperty_ι_initial`, `Functor.Initial.limitIso`)
  followed by the concrete limit iso `unResidualQuotFullLimitIso`, the `k`-linear
  identification `unResidualQuotLinearQuotEquiv`, and the intersection crux
  `iInf_unResidualNorm_range_eq_universalNorms_comap`
  (`TateLESUNResidualIntersection.lean`, which turns the concrete-limit denominator
  `⋂_V range (unResidualNorm … V)` into `(universalNorms A').comap subtype = N_G A'`).
* `unResidualQuotZeroTermIso_inv_π` — the inverse-leg law needed by the naturality
  child `-3-3-2-2` (mirror `unNormQuotZeroTermIso_inv_π`).

Unlike the sibling middle/right iso — whose diagonal surjectivity was deferred to a
König child (`-3-3-1-1`) — the residual diagonal surjectivity
`unResidualQuotDiag_surjective` is **proved outright here** by the same Cantor
nested-closed-set argument as `unSnakeTargetDiagLinear_surjective`
(`TateLESBoundaryZeroSnake.lean`): the fibre over `y_U` is a coset of the closed
residual denominator `range (unResidualNorm … U)` (`unResidualNorm_range_isClosed`),
nonempty since `Submodule.Quotient.mk` is onto, and antitone in `U`, so the
cofiltered intersection over the single compact Hausdorff space `(A')^G` is
nonempty.  This needs the full level-compactness data `IsLevelCompact A/A''` and the
continuity of `i, j` (`IsContinuousFixedMap`).

-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-norm-quotient J-limit residual/left term iso)
-- blueprint.tex cf:flexibility (residual König lift for the `A'(V)` family)
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A') ≅ (A')^G / N_G A'`)
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap)

omit [TotallyDisconnectedSpace G] in
/-- The degree-`0` residual transition is the identity-numerator quotient map: it
sends the class of an invariant `d` to the class of `d`. -/
-- blueprint.tex cf:tate-les-lc(i) (identity-numerator residual transition on classes)
theorem unResidualTateTransition_mk {V W : OpenNormalSubgroup G} (hVW : V ≤ W)
    (d : invariants A'.ρ) :
    unResidualTateTransition A' A A'' i j hij hexact hmono hVW (Submodule.Quotient.mk d)
      = Submodule.Quotient.mk d := by
  rw [unResidualTateTransition, Submodule.mapQ_apply, LinearMap.id_apply]

/-! ## The concrete `k`-submodule inverse limit `unResidualQuotLimitSub` -/

section FullLimit

/-- **The concrete residual-quotient inverse limit** `varprojlim_V (A'^G/N_{G/V}A'(V))`,
the coherent-family additive subgroup of the product of the residual layer quotients
`unResidualTateZero … V = A'^G/N_{G/V}A'(V)`, along the identity-numerator residual
transitions `unResidualTateTransition`.  Untwisted analogue of `unNormQuotLimit`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_V (A'^G/N_{G/V}A'(V))`)
noncomputable def unResidualQuotLimit :
    AddSubgroup (∀ V : (OpenNormalSubgroup G)ᵒᵈ,
      unResidualTateZero A' A A'' i j hij hexact hmono (OrderDual.ofDual V)) :=
  AddInvLim (M := fun V : (OpenNormalSubgroup G)ᵒᵈ =>
      unResidualTateZero A' A A'' i j hij hexact hmono (OrderDual.ofDual V))
    (fun _i _j hh =>
      (unResidualTateTransition A' A A'' i j hij hexact hmono
        (OrderDual.ofDual_le_ofDual.mpr hh)).toAddMonoidHom)

/-- The `Submodule k` refinement of `unResidualQuotLimit …` (the transitions
`unResidualTateTransition` are `k`-linear, so the coherent-family carrier is a
`k`-submodule of the product). -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_V (A'^G/N_{G/V}A'(V))` as a `k`-module)
noncomputable def unResidualQuotLimitSub :
    Submodule k (∀ V : (OpenNormalSubgroup G)ᵒᵈ,
      unResidualTateZero A' A A'' i j hij hexact hmono (OrderDual.ofDual V)) where
  carrier := unResidualQuotLimit A' A A'' i j hij hexact hmono
  zero_mem' := (unResidualQuotLimit A' A A'' i j hij hexact hmono).zero_mem
  add_mem' hx hy := (unResidualQuotLimit A' A A'' i j hij hexact hmono).add_mem hx hy
  smul_mem' c x hx := by
    intro i' j' h
    have hxij := (mem_AddInvLim.mp hx) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

omit [TotallyDisconnectedSpace G] in
theorem mem_unResidualQuotLimitSub {x} :
    x ∈ unResidualQuotLimitSub A' A A'' i j hij hexact hmono
      ↔ x ∈ unResidualQuotLimit A' A A'' i j hij hexact hmono := Iff.rfl

/-- Evaluation-at-`V` `k`-linear map on `↥(unResidualQuotLimitSub …)`. -/
noncomputable def unResidualQuotLimitSubEval (V : (OpenNormalSubgroup G)ᵒᵈ) :
    ↥(unResidualQuotLimitSub A' A A'' i j hij hexact hmono)
      →ₗ[k] unResidualTateZero A' A A'' i j hij hexact hmono (OrderDual.ofDual V) :=
  (LinearMap.proj V).comp (unResidualQuotLimitSub A' A A'' i j hij hexact hmono).subtype

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem unResidualQuotLimitSubEval_apply (V : (OpenNormalSubgroup G)ᵒᵈ)
    (x : ↥(unResidualQuotLimitSub A' A A'' i j hij hexact hmono)) :
    unResidualQuotLimitSubEval A' A A'' i j hij hexact hmono V x = x.1 V := rfl

/-- **The direct limit cone for `unResidualQuotDiagram …`** over
`OpenNormalSubgroup G`, with vertex `unResidualQuotLimitSub …` and legs the
coherent-family evaluations.  Untwisted analogue of `unNormQuotLimitCone`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_V (A'^G/N_{G/V}A'(V))` cone)
noncomputable def unResidualQuotLimitCone :
    Cone (unResidualQuotDiagram A' A A'' i j hij hexact hmono) where
  pt := ModuleCat.of k ↥(unResidualQuotLimitSub A' A A'' i j hij hexact hmono)
  π :=
    { app := fun V => ModuleCat.ofHom
        (unResidualQuotLimitSubEval A' A A'' i j hij hexact hmono (OrderDual.toDual V))
      naturality := fun V U f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hcoh := (mem_AddInvLim.mp x.2)
          (OrderDual.toDual_le_toDual.mpr (leOfHom f))
        rw [LinearMap.toAddMonoidHom_coe] at hcoh
        simp only [Functor.const_obj_map, unResidualQuotDiagram,
          ModuleCat.hom_comp, ModuleCat.hom_ofHom]
        exact hcoh.symm }

set_option backward.isDefEq.respectTransparency.types false in
/-- The direct limit cone `unResidualQuotLimitCone` is a limit cone. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_V (A'^G/N_{G/V}A'(V))` is a limit)
noncomputable def unResidualQuotLimitConeIsLimit :
    IsLimit (unResidualQuotLimitCone A' A A'' i j hij hexact hmono) where
  lift s := ModuleCat.ofHom
    { toFun := fun x => ⟨fun W => (s.π.app (OrderDual.ofDual W)).hom x, by
        rw [mem_unResidualQuotLimitSub]
        intro a b hab
        have hw := congrArg (fun m => ModuleCat.Hom.hom m x)
          (s.w (homOfLE (OrderDual.ofDual_le_ofDual.mpr hab)))
        rw [LinearMap.toAddMonoidHom_coe]
        simp only [unResidualQuotDiagram, ModuleCat.hom_comp, ModuleCat.hom_ofHom] at hw
        exact hw⟩
      map_add' := fun x y => by
        apply Subtype.ext; funext W
        exact map_add (s.π.app (OrderDual.ofDual W)).hom x y
      map_smul' := fun r x => by
        apply Subtype.ext; funext W
        exact (s.π.app (OrderDual.ofDual W)).hom.map_smul r x }
  fac s U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  uniq s m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext W
    have h1 := congrArg (fun mm => ModuleCat.Hom.hom mm x)
      (hm (OrderDual.ofDual W))
    exact h1

/-- The concrete limit iso `limit (unResidualQuotDiagram …) ≅ unResidualQuotLimitSub …`. -/
-- blueprint.tex cf:tate-les-lc(i) (`limit (unResidualQuotDiagram …) ≅ varprojlim_V …`)
noncomputable def unResidualQuotFullLimitIso :
    limit (unResidualQuotDiagram A' A A'' i j hij hexact hmono)
      ≅ ModuleCat.of k ↥(unResidualQuotLimitSub A' A A'' i j hij hexact hmono) :=
  limit.isoLimitCone ⟨unResidualQuotLimitCone A' A A'' i j hij hexact hmono,
    unResidualQuotLimitConeIsLimit A' A A'' i j hij hexact hmono⟩

omit [TotallyDisconnectedSpace G] in
theorem unResidualQuotFullLimitIso_inv_π (U : OpenNormalSubgroup G)
    (z : ↥(unResidualQuotLimitSub A' A A'' i j hij hexact hmono)) :
    (limit.π (unResidualQuotDiagram A' A A'' i j hij hexact hmono) U).hom
        ((unResidualQuotFullLimitIso A' A A'' i j hij hexact hmono).inv.hom z)
      = z.1 (OrderDual.toDual U) := by
  have h := congrArg (fun m => ModuleCat.Hom.hom m z)
    (limit.isoLimitCone_inv_π ⟨unResidualQuotLimitCone A' A A'' i j hij hexact hmono,
      unResidualQuotLimitConeIsLimit A' A A'' i j hij hexact hmono⟩ U)
  simp only [ModuleCat.hom_comp, unResidualQuotLimitCone] at h
  exact h

end FullLimit

/-! ## The `k`-linear universal-norm quotient identification -/

section Diagonal

/-- The `k`-linear degree-`0` residual diagonal
`A'^G → varprojlim_V (A'^G/N_{G/V}A'(V))`, sending an invariant `c` to the constant
coherent family of its classes (well defined because the transitions are
identity-numerator quotient maps).  The residual analogue of `unNormQuotDiagLinear`. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'^G → varprojlim_V (A'^G/N_{G/V}A'(V))`)
noncomputable def unResidualQuotDiagLinear :
    invariants A'.ρ →ₗ[k] ↥(unResidualQuotLimitSub A' A A'' i j hij hexact hmono) where
  toFun c := ⟨fun _V => Submodule.Quotient.mk c, by
    rw [mem_unResidualQuotLimitSub]
    intro a b h
    change (unResidualTateTransition A' A A'' i j hij hexact hmono
        (OrderDual.ofDual_le_ofDual.mpr h)).toAddMonoidHom
        (Submodule.Quotient.mk c) = Submodule.Quotient.mk c
    rw [LinearMap.toAddMonoidHom_coe, unResidualTateTransition, Submodule.mapQ_apply,
      LinearMap.id_apply]⟩
  map_add' a b := by apply Subtype.ext; funext V; simp [Submodule.Quotient.mk_add]
  map_smul' r a := by apply Subtype.ext; funext V; simp [Submodule.Quotient.mk_smul]

omit [TotallyDisconnectedSpace G] in
/-- The value of the residual diagonal at level `V` (as a class in the layer). -/
theorem unResidualQuotDiagLinear_apply (c : invariants A'.ρ) (V : (OpenNormalSubgroup G)ᵒᵈ) :
    (unResidualQuotDiagLinear A' A A'' i j hij hexact hmono c).1 V = Submodule.Quotient.mk c :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The kernel of the residual diagonal is the intersection of the residual
denominators `⋂_V range (unResidualNorm … V)` (an invariant `c` maps to zero iff its
class vanishes in every layer, i.e. `c` lies in every `N_{G/V}A'(V)`). -/
-- blueprint.tex cf:tate-les-lc(i) (`ker (A'^G → varprojlim) = ⋂_V N_{G/V}A'(V)`)
theorem unResidualQuotDiagLinear_ker :
    LinearMap.ker (unResidualQuotDiagLinear A' A A'' i j hij hexact hmono)
      = ⨅ V : OpenNormalSubgroup G,
          LinearMap.range (unResidualNorm A' A A'' i j hij hexact hmono V) := by
  ext c
  simp only [LinearMap.mem_ker, Submodule.mem_iInf]
  constructor
  · intro h V
    have hval := congrFun (congrArg Subtype.val h) (OrderDual.toDual V)
    simp only [unResidualQuotDiagLinear, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero,
      Pi.zero_apply] at hval
    exact (Submodule.Quotient.mk_eq_zero _).mp hval
  · intro h
    apply Subtype.ext; funext V
    simp only [unResidualQuotDiagLinear, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero,
      Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h (OrderDual.ofDual V))

set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the residual diagonal** (Cantor nested-closed-set argument).
For level-compact `A'` (with the ambient compactness of `A, A''` and continuity of
`i, j`), every coherent family in `varprojlim_V (A'^G/N_{G/V}A'(V))` is the diagonal
of a single invariant.  The proof mirrors `unSnakeTargetDiagLinear_surjective`
(`TateLESBoundaryZeroSnake.lean`) verbatim: the fibre over `y_U` is a coset of the
closed residual denominator `range (unResidualNorm … U)`
(`unResidualNorm_range_isClosed`), nonempty (`Submodule.Quotient.mk` onto) and
antitone in `U`, so the cofiltered intersection over the single compact Hausdorff
space `(A')^G` (`invariantsTopology hlc`) is nonempty. -/
-- blueprint.tex cf:tate-les-lc(i) (`A'^G ↠ varprojlim_V (A'^G/N_{G/V}A'(V))`, Cantor/König)
theorem unResidualQuotDiag_surjective (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    Function.Surjective (unResidualQuotDiagLinear A' A A'' i j hij hexact hmono) := by
  let := invariantsTopology hlc
  have := invariants_compactSpace hlc
  have := invariants_t2Space hlc
  have := invariants_topologicalAddGroup hlc
  have : Nonempty (OpenNormalSubgroup G) := ⟨topOpenNormal⟩
  intro y
  -- the fibre of the diagonal over `y.1 (toDual U)`, a subset of `(A')^G`
  set S : OpenNormalSubgroup G → Set (invariants A'.ρ) :=
    fun U => {c | (Submodule.Quotient.mk c :
        unResidualTateZero A' A A'' i j hij hexact hmono U) = y.1 (OrderDual.toDual U)}
      with hS
  -- antitone in `U`: coherence of `y` + identity-numerator transitions give `S V ⊆ S U`
  have hanti : ∀ {V U : OpenNormalSubgroup G}, V ≤ U → S V ⊆ S U := by
    intro V U h c hc
    simp only [hS, Set.mem_ofPred_eq] at hc ⊢
    have hcoh := (mem_AddInvLim.mp y.2)
      (OrderDual.toDual_le_toDual.mpr h)
    rw [LinearMap.toAddMonoidHom_coe] at hcoh
    calc (Submodule.Quotient.mk c :
            unResidualTateZero A' A A'' i j hij hexact hmono U)
        = unResidualTateTransition A' A A'' i j hij hexact hmono h
            (Submodule.Quotient.mk c) :=
          (unResidualTateTransition_mk A' A A'' i j hij hexact hmono h c).symm
      _ = unResidualTateTransition A' A A'' i j hij hexact hmono h
            (y.1 (OrderDual.toDual V)) := by rw [hc]
      _ = y.1 (OrderDual.toDual U) := hcoh
  -- the family is downward directed via the cofiltered meet `U₁ ⊓ U₂`
  have hdir : Directed (· ⊇ ·) S :=
    fun U₁ U₂ => ⟨U₁ ⊓ U₂, hanti inf_le_left, hanti inf_le_right⟩
  -- each fibre is nonempty: `Submodule.Quotient.mk` is onto the layer
  have hne : ∀ U, (S U).Nonempty := by
    intro U
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective
      (unResidualDenom A' A A'' i j hij hexact hmono U) (y.1 (OrderDual.toDual U))
    exact ⟨c, hc⟩
  -- each fibre is a coset of the closed residual denominator `range (unResidualNorm … U)`
  have hcl : ∀ U, IsClosed (S U) := by
    intro U
    obtain ⟨c₀, hc₀⟩ := Submodule.Quotient.mk_surjective
      (unResidualDenom A' A A'' i j hij hexact hmono U) (y.1 (OrderDual.toDual U))
    have hSeq : S U =
        (· + c₀) '' (SetLike.coe (unResidualDenom A' A A'' i j hij hexact hmono U)) := by
      ext c
      simp only [hS, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
      rw [← hc₀]
      constructor
      · intro h
        refine ⟨c - c₀, ?_, by abel⟩
        exact (Submodule.Quotient.eq _).mp h
      · rintro ⟨z, hz, rfl⟩
        exact (Submodule.Quotient.eq _).mpr (by simpa using hz)
    rw [hSeq]
    exact isClosedMap_add_right c₀ _
      (unResidualNorm_range_isClosed A' A A'' i j hij hexact hmono hlc hA hA'' hi hj U)
  -- Cantor's intersection theorem: a common point exists
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hne (fun U => (hcl U).isCompact) hcl
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext W
  rw [unResidualQuotDiagLinear_apply]
  have := Set.mem_iInter.mp hc (OrderDual.ofDual W)
  simpa only [hS, Set.mem_ofPred_eq, OrderDual.toDual_ofDual] using this

/-- **`cf:universal-norms-lc`, residual `k`-linear form.**  For level-compact `A'`,
the concrete degree-`0` residual-quotient inverse limit is `(A')^G / N_G A'`,
`k`-linearly.  The kernel `⋂_V range (unResidualNorm … V)` is identified with the
universal norms via `iInf_unResidualNorm_range_eq_universalNorms_comap`. -/
-- blueprint.tex cf:universal-norms-lc (`varprojlim_V (A'^G/N_{G/V}A'(V)) ≅ (A')^G / N_G A'`)
noncomputable def unResidualQuotLinearQuotEquiv (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    ↥(unResidualQuotLimitSub A' A A'' i j hij hexact hmono) ≃ₗ[k]
      ((invariants A'.ρ) ⧸ (universalNorms A').comap (invariants A'.ρ).subtype) :=
  ((LinearMap.quotKerEquivOfSurjective (unResidualQuotDiagLinear A' A A'' i j hij hexact hmono)
      (unResidualQuotDiag_surjective A' A A'' i j hij hexact hmono hlc hA hA'' hi hj)).symm.trans
    (Submodule.quotEquivOfEq _ _ (by
      rw [unResidualQuotDiagLinear_ker]
      exact iInf_unResidualNorm_range_eq_universalNorms_comap A' A A'' i j hij hexact hmono hlc)))

omit [TotallyDisconnectedSpace G] in
/-- The residual universal-norm quotient equivalence sends the diagonal class of `c`
to the class of `c`. -/
-- blueprint.tex cf:universal-norms-lc (diagonal compatibility)
theorem unResidualQuotLinearQuotEquiv_diag (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (c : invariants A'.ρ) :
    unResidualQuotLinearQuotEquiv A' A A'' i j hij hexact hmono hlc hA hA'' hi hj
        (unResidualQuotDiagLinear A' A A'' i j hij hexact hmono c)
      = Submodule.Quotient.mk c := by
  rw [unResidualQuotLinearQuotEquiv, LinearEquiv.trans_apply]
  rw [show ((unResidualQuotDiagLinear A' A A'' i j hij hexact hmono).quotKerEquivOfSurjective
        (unResidualQuotDiag_surjective A' A A'' i j hij hexact hmono hlc hA hA'' hi hj)).symm
        (unResidualQuotDiagLinear A' A A'' i j hij hexact hmono c)
        = Submodule.Quotient.mk c from by
        rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]]
  rw [Submodule.quotEquivOfEq_mk]

end Diagonal

/-! ## The term isomorphism `limit (ι ⋙ unResidualQuotDiagram …) ≅ A'^G/N_G A'` -/

section TermIso

variable (h : UNSurjHyp A A'' j)

/-- **The degree-`0` residual/left term isomorphism.**  For level-compact data, the
`J`-restricted residual-quotient limit
`limit ((…).ι ⋙ unResidualQuotDiagram …)` is the concrete universal-norm quotient
`(A')^G / N_G A'`.  Cofinality of `J` (`Functor.Initial.limitIso`) followed by the
concrete limit iso `unResidualQuotFullLimitIso` and the `k`-linear identification
`unResidualQuotLinearQuotEquiv`.  Residual/left analogue of `unNormQuotZeroTermIso`. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A') ≅ (A')^G / N_G A'`, residual, restricted to J)
noncomputable def unResidualQuotZeroTermIso (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    limit ((unNormImageSurjProperty A A'' j).ι ⋙
        unResidualQuotDiagram A' A A'' i j hij hexact hmono)
      ≅ ModuleCat.of k
          ((invariants A'.ρ) ⧸ (universalNorms A').comap (invariants A'.ρ).subtype) :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
      (unResidualQuotDiagram A' A A'' i j hij hexact hmono)).trans
    ((unResidualQuotFullLimitIso A' A A'' i j hij hexact hmono).trans
      (unResidualQuotLinearQuotEquiv A' A A'' i j hij hexact hmono hlc hA hA'' hi hj).toModuleIso)

omit [TotallyDisconnectedSpace G] in
/-- Leg law for the residual term iso, inverse direction: `T.inv` on a class `[c]`
reads off `[c]` on every `J`-layer projection.  Needed by the naturality child
`-3-3-2-2`.  Mirror of `unNormQuotZeroTermIso_inv_π`. -/
-- blueprint.tex cf:tate-les-lc(i) (residual term iso inverse-leg law)
theorem unResidualQuotZeroTermIso_inv_π (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) (c : invariants A'.ρ) :
    (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
        unResidualQuotDiagram A' A A'' i j hij hexact hmono) V).hom
        ((unResidualQuotZeroTermIso A' A A'' i j hij hexact hmono h hlc hA hA'' hi hj).inv.hom
          (Submodule.Quotient.mk c))
      = Submodule.Quotient.mk c := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  have hpre : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (unResidualQuotDiagram A' A A'' i j hij hexact hmono)).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            unResidualQuotDiagram A' A A'' i j hij hexact hmono) V
      = limit.π (unResidualQuotDiagram A' A A'' i j hij hexact hmono) V.obj := by
    rw [Functor.Initial.limitIso, Iso.symm_inv, asIso_hom]
    exact limit.pre_π (unResidualQuotDiagram A' A A'' i j hij hexact hmono)
      (unNormImageSurjProperty A A'' j).ι V
  have hz : (unResidualQuotLinearQuotEquiv A' A A'' i j hij hexact hmono
        hlc hA hA'' hi hj).symm (Submodule.Quotient.mk c)
      = unResidualQuotDiagLinear A' A A'' i j hij hexact hmono c := by
    rw [LinearEquiv.symm_apply_eq, unResidualQuotLinearQuotEquiv_diag]
  have hTinv : (unResidualQuotZeroTermIso A' A A'' i j hij hexact hmono
        h hlc hA hA'' hi hj).inv.hom (Submodule.Quotient.mk c)
      = (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unResidualQuotDiagram A' A A'' i j hij hexact hmono)).inv.hom
          ((unResidualQuotFullLimitIso A' A A'' i j hij hexact hmono).inv.hom
            (unResidualQuotDiagLinear A' A A'' i j hij hexact hmono c)) := by
    simp only [unResidualQuotZeroTermIso, Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_coe, hz]
  rw [hTinv]
  have e1 := congrArg (fun m => ModuleCat.Hom.hom m
      ((unResidualQuotFullLimitIso A' A A'' i j hij hexact hmono).inv.hom
        (unResidualQuotDiagLinear A' A A'' i j hij hexact hmono c))) hpre
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
  exact e1.trans (unResidualQuotFullLimitIso_inv_π A' A A'' i j hij hexact hmono V.obj
    (unResidualQuotDiagLinear A' A A'' i j hij hexact hmono c))

omit [TotallyDisconnectedSpace G] in
/-- **The LEFT-square (`α`) map-matching lemma.**  Under the residual/left term iso
`unResidualQuotZeroTermIso` (`-3-3-2-1`) and the middle term iso `unNormQuotZeroTermIso A`
(`-3-3-1`), the degree-`0` `J`-limit map `limMap (unNormQuotα …)` becomes the concrete
universal-norm quotient map `Submodule.mapQ (coeffInvariantsMapG A' A i)` on
`A'^G/N_G A' → A^G/N_G A`.  Residual/left (`α`) analogue of
`unNormQuotZeroTermIso_naturality` (the RIGHT square `β`). -/
-- blueprint.tex cf:tate-les-lc(i) (LEFT square `α`: degree-`0` residual coeff naturality, J-limit)
theorem unResidualQuotZeroTermIso_naturality (hlc : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlc hA i) (hj : IsContinuousFixedMap hA hA'' j) :
    (unResidualQuotZeroTermIso A' A A'' i j hij hexact hmono h hlc hA hA'' hi hj).inv
        ≫ limMap (unNormQuotα A' A A'' i j hij hexact hmono)
        ≫ (unNormQuotZeroTermIso A A'' j h A hA).hom
      = ModuleCat.ofHom (Submodule.mapQ
          ((universalNorms A').comap (invariants A'.ρ).subtype)
          ((universalNorms A).comap (invariants A.ρ).subtype)
          (coeffInvariantsMapG A' A i)
          (coeffInvariantsMapG_universalNorms_comap_le A' A i)) := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  set L : (unNormImageSurjProperty A A'' j).ι ⋙
        unResidualQuotDiagram A' A A'' i j hij hexact hmono ⟶
      (unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram A :=
    unNormQuotα A' A A'' i j hij hexact hmono with hL
  -- break the LHS composite into nested applications
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.mapQ_apply]
  -- `u1 := T_{A'}.inv [c]`, `u2 := limMap α u1`
  set u1 := (unResidualQuotZeroTermIso A' A A'' i j hij hexact hmono
    h hlc hA hA'' hi hj).inv.hom (Submodule.Quotient.mk c) with hu1
  set u2 := (limMap L).hom u1 with hu2
  -- per-layer value of `u2` over `J`: `α`'s per-layer map is `unResidualCoeffMap`,
  -- i.e. `Submodule.mapQ (coeffInvariantsMapG A' A i)`.
  have hu2π : ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram A) V).hom u2
        = Submodule.Quotient.mk (coeffInvariantsMapG A' A i c) := by
    intro V
    have hlim := congrArg (fun m => ModuleCat.Hom.hom m u1) (limMap_π L V)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hlim
    rw [hu2, hlim, hu1, unResidualQuotZeroTermIso_inv_π A' A A'' i j hij hexact hmono
      h hlc hA hA'' hi hj V c]
    simp only [hL, unNormQuotα_app]
    rfl
  -- `u2` agrees leg-by-leg over `J` with `T_A.inv [i c]`; by joint monicity of the
  -- `J`-limit projections they are equal, so `T_A.hom u2 = [i c]`.
  have key : u2 = (unNormQuotZeroTermIso A A'' j h A hA).inv.hom
      (Submodule.Quotient.mk (coeffInvariantsMapG A' A i c)) := by
    apply Limits.Concrete.limit_ext
      ((unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram A)
    intro V
    have e1 := hu2π V
    have e2 := unNormQuotZeroTermIso_inv_π A A'' j h A hA V (coeffInvariantsMapG A' A i c)
    exact e1.trans e2.symm
  change (unNormQuotZeroTermIso A A'' j h A hA).hom.hom u2
      = Submodule.Quotient.mk (coeffInvariantsMapG A' A i c)
  rw [key]
  exact ModuleCat.hom_inv_apply (unNormQuotZeroTermIso A A'' j h A hA) _

end TermIso

end CFT.ClassFormations
