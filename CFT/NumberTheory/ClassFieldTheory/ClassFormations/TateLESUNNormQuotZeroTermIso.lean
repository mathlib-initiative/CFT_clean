/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESUNNormQuotZeroInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESUNNormQuotIntersection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnCofinal

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSnakeTermMapContinuity


/-!
# Part 9: middle/right term iso of the degree-`0` UN-norm-quotient `J`-limit

Task `class-formations-6-2-2-2-2-2-1-3-3-1` (middle/right term iso child of the
TRUE identification iso `class-formations-6-2-2-2-2-2-1-3-3`).

This module builds the **middle/right term isomorphism** for the degree-`0`
UN-norm-quotient `J`-limit complex `unNormQuotZeroLimitComplex`
(`TateLESUNNormQuotZeroLimit.lean`), mirroring `tateLESQuotZeroTermIso`
(`TateLESQuotZeroLimitIso.lean`) exactly, but for the UN-norm-quotient diagram
`unNormQuotDiagram B` (denominator `unNormDenom B V = range (unLayerNorm B V)`) in
place of the single-layer `layerTateZeroDiagram B` (denominator `normImage B V`).

The construction has the same three steps as the `layerTateZero` template:

* `unNormQuotLimitCone` / `unNormQuotLimitConeIsLimit` — a *direct* limit cone for
  the covariant diagram `unNormQuotDiagram B` over `OpenNormalSubgroup G`, with
  vertex the concrete `k`-submodule inverse limit `unNormQuotLimitSub B` and legs
  the coherent-family evaluations `unNormQuotLimitSubEval`.  Because the numerator
  is the constant `B^G` and the transitions are identity-numerator quotient maps,
  this is the exact untwisted analogue of `layerTateZeroLimitCone`.
* `unNormQuotZeroTermIso` — the term isomorphism
  `limit ((…).ι ⋙ unNormQuotDiagram B) ≅ B^G/N_G B`, obtained by cofinality of `J`
  (`unNormImageSurjProperty_ι_initial`, `Functor.Initial.limitIso`) followed by the
  concrete limit iso `unNormQuotFullLimitIso`, the `k`-linear identification
  `unNormQuotLinearQuotEquiv`, and the intersection crux
  `iInf_unLayerNorm_range_eq_universalNorms_comap` (which turns the concrete-limit
  denominator `⋂_V range (unLayerNorm B V)` into `(universalNorms B).comap subtype
  = N_G B`).  Covers BOTH the middle term (`B = A`) and the right term (`B = A''`).
* `unNormQuotZeroTermIso_naturality` — under these term isos the `J`-limit maps
  `limMap (whiskerLeft ι (unNormQuotCoeffNatTrans X Y g))` become the concrete
  universal-norm quotient maps `Submodule.mapQ (coeffInvariantsMapG X Y g)`.  This
  is the RIGHT-square (`β`, `g = j`) matching lemma; the assembly child `-3-3-3`
  reuses it.

The compact-fibre/König surjectivity of the concrete-limit diagonal
`unNormQuotDiag_surjective` (the UN-norm analogue of `tateZeroDiag_surjective`) is
the single remaining obligation, deferred to child
`class-formations-6-2-2-2-2-2-1-3-3-1-1`.

-- blueprint.tex cf:tate-les-lc (i) (degree-0 UN-norm-quotient J-limit term iso)
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,B) ≅ B^G / N_G B`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The concrete `k`-submodule inverse limit `unNormQuotLimitSub` -/

section FullLimit

variable (B : Rep k G)

/-- **The concrete UN-norm-quotient inverse limit** `varprojlim_V (B^G/N_{G/V}\UN_V(B))`,
the coherent-family additive subgroup of the product of the layer quotients
`unNormTateZero B V = B^G/N_{G/V}\UN_V(B)`, along the identity-numerator transitions
`unNormTateTransition`.  Untwisted analogue of `tateZeroLimit` (whose denominators
are `normImage`). -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_V (B^G/N_{G/V}\UN_V(B))`)
-- `@[implicit_reducible]`: a transparent wrapper — `AddInvLim` of the named transitions
-- `unNormTateTransition`, so `mem_AddInvLim` applies to its members at `.implicit`.
@[implicit_reducible]
noncomputable def unNormQuotLimit :
    AddSubgroup (∀ V : (OpenNormalSubgroup G)ᵒᵈ, unNormTateZero B (OrderDual.ofDual V)) :=
  AddInvLim (M := fun V : (OpenNormalSubgroup G)ᵒᵈ => unNormTateZero B (OrderDual.ofDual V))
    (fun _i _j hh =>
      (unNormTateTransition (A := B) (OrderDual.ofDual_le_ofDual.mpr hh)).toAddMonoidHom)

/-- The `Submodule k` refinement of `unNormQuotLimit B` (the transitions
`unNormTateTransition` are `k`-linear, so the coherent-family carrier is a
`k`-submodule of the product). -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_V (B^G/N_{G/V}\UN_V(B))` as a `k`-module)
noncomputable def unNormQuotLimitSub :
    Submodule k (∀ V : (OpenNormalSubgroup G)ᵒᵈ, unNormTateZero B (OrderDual.ofDual V)) where
  carrier := unNormQuotLimit B
  zero_mem' := (unNormQuotLimit B).zero_mem
  add_mem' hx hy := (unNormQuotLimit B).add_mem hx hy
  smul_mem' c x hx := by
    intro i j h
    have hxij := (mem_AddInvLim.mp hx) h
    simp only [Pi.smul_apply]
    rw [LinearMap.toAddMonoidHom_coe] at hxij ⊢
    rw [map_smul, hxij]

omit [TotallyDisconnectedSpace G] in
theorem mem_unNormQuotLimitSub {x} :
    x ∈ unNormQuotLimitSub B ↔ x ∈ unNormQuotLimit B := Iff.rfl

/-- Evaluation-at-`V` `k`-linear map on `↥(unNormQuotLimitSub B)`. -/
noncomputable def unNormQuotLimitSubEval (V : (OpenNormalSubgroup G)ᵒᵈ) :
    ↥(unNormQuotLimitSub B) →ₗ[k] unNormTateZero B (OrderDual.ofDual V) :=
  (LinearMap.proj V).comp (unNormQuotLimitSub B).subtype

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem unNormQuotLimitSubEval_apply (V : (OpenNormalSubgroup G)ᵒᵈ)
    (x : ↥(unNormQuotLimitSub B)) : unNormQuotLimitSubEval B V x = x.1 V := rfl

/-- **The direct limit cone for `unNormQuotDiagram B`** over `OpenNormalSubgroup G`,
with vertex `unNormQuotLimitSub B` and legs the coherent-family evaluations.
Untwisted analogue of `layerTateZeroLimitCone`. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_V (B^G/N_{G/V}\UN_V(B))` cone)
-- `@[implicit_reducible]`: a transparent wrapper — a `Cone` literal whose point is
-- `ModuleCat.of k ↥(unNormQuotLimitSub B)` and whose legs are `ModuleCat.ofHom` of the named
-- evaluations (the naturality field is a proof); same as the tagged `layerTateZeroLimitCone`.
@[implicit_reducible]
noncomputable def unNormQuotLimitCone : Cone (unNormQuotDiagram B) where
  pt := ModuleCat.of k ↥(unNormQuotLimitSub B)
  π :=
    { app := fun V => ModuleCat.ofHom (unNormQuotLimitSubEval B (OrderDual.toDual V))
      naturality := fun V U f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hcoh := (mem_AddInvLim.mp x.2)
          (OrderDual.toDual_le_toDual.mpr (leOfHom f))
        rw [LinearMap.toAddMonoidHom_coe] at hcoh
        simp only [Functor.const_obj_obj, Functor.const_obj_map, unNormQuotDiagram,
          ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
          Category.id_comp]
        exact hcoh.symm }

/-- The direct limit cone `unNormQuotLimitCone` is a limit cone. -/
-- blueprint.tex cf:tate-les-lc(i) (`varprojlim_V (B^G/N_{G/V}\UN_V(B))` is a limit)
noncomputable def unNormQuotLimitConeIsLimit : IsLimit (unNormQuotLimitCone B) where
  lift s := ModuleCat.ofHom
    { toFun := fun x => ⟨fun W => (s.π.app (OrderDual.ofDual W)).hom x, by
        -- BUMP (A.1): `rw [mem_unNormQuotLimitSub]` no longer unifies the `∀ V, unNormTateZero B _`
        -- carrier with `↑((unNormQuotDiagram B).obj _)` at `implicit` transparency.
        refine (mem_unNormQuotLimitSub B).mpr ?_
        intro i j hij
        have hw := congrArg (fun m => ModuleCat.Hom.hom m x)
          (s.w (homOfLE (OrderDual.ofDual_le_ofDual.mpr hij)))
        rw [LinearMap.toAddMonoidHom_coe]
        simp only [unNormQuotDiagram, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
          LinearMap.coe_comp, Function.comp_apply] at hw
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

/-- The concrete limit iso `limit (unNormQuotDiagram B) ≅ unNormQuotLimitSub B`. -/
-- blueprint.tex cf:tate-les-lc(i) (`limit (unNormQuotDiagram B) ≅ varprojlim_V …`)
noncomputable def unNormQuotFullLimitIso :
    limit (unNormQuotDiagram B) ≅ ModuleCat.of k ↥(unNormQuotLimitSub B) :=
  limit.isoLimitCone ⟨unNormQuotLimitCone B, unNormQuotLimitConeIsLimit B⟩

omit [TotallyDisconnectedSpace G] in
theorem unNormQuotFullLimitIso_inv_π (U : OpenNormalSubgroup G)
    (z : ↥(unNormQuotLimitSub B)) :
    (limit.π (unNormQuotDiagram B) U).hom
        ((unNormQuotFullLimitIso B).inv.hom z)
      = z.1 (OrderDual.toDual U) := by
  have h := congrArg (fun m => ModuleCat.Hom.hom m z)
    (limit.isoLimitCone_inv_π ⟨unNormQuotLimitCone B, unNormQuotLimitConeIsLimit B⟩ U)
  simp only [ModuleCat.hom_comp, unNormQuotLimitCone] at h
  exact h

end FullLimit

omit [TotallyDisconnectedSpace G] in
/-- The degree-`0` UN-norm-quotient transition is the identity numerator quotient
map: it sends the class of an invariant `d` to the class of `d`. -/
-- blueprint.tex cf:tate-les-lc(i) (identity-numerator UN-norm-quotient transition on classes)
theorem unNormTateTransition_mk (B : Rep k G) {V W : OpenNormalSubgroup G} (hVW : V ≤ W)
    (d : invariants B.ρ) :
    unNormTateTransition (A := B) hVW (Submodule.Quotient.mk d) = Submodule.Quotient.mk d := by
  rw [unNormTateTransition, Submodule.mapQ_apply, LinearMap.id_apply]

/-! ## The `k`-linear universal-norm quotient identification -/

section Diagonal

variable (B : Rep k G)

/-- The `k`-linear degree-`0` diagonal `B^G → varprojlim_V (B^G/N_{G/V}\UN_V(B))`,
sending an invariant `c` to the constant coherent family of its classes (well
defined because the transitions are identity-numerator quotient maps).  The
UN-norm analogue of `tateZeroDiagLinear`. -/
-- blueprint.tex cf:tate-les-lc(i) (`B^G → varprojlim_V (B^G/N_{G/V}\UN_V(B))`)
noncomputable def unNormQuotDiagLinear :
    invariants B.ρ →ₗ[k] ↥(unNormQuotLimitSub B) where
  toFun c := ⟨fun _V => Submodule.Quotient.mk c, by
    rw [mem_unNormQuotLimitSub]
    intro i j h
    change (unNormTateTransition (A := B) (OrderDual.ofDual_le_ofDual.mpr h)).toAddMonoidHom
        (Submodule.Quotient.mk c) = Submodule.Quotient.mk c
    rw [LinearMap.toAddMonoidHom_coe, unNormTateTransition, Submodule.mapQ_apply,
      LinearMap.id_apply]⟩
  map_add' a b := by apply Subtype.ext; funext V; simp [Submodule.Quotient.mk_add]
  map_smul' r a := by apply Subtype.ext; funext V; simp [Submodule.Quotient.mk_smul]

omit [TotallyDisconnectedSpace G] in
/-- The components of the UN-norm diagonal: every layer of `unNormQuotDiagLinear B c` is the
class of `c` (the API for `unNormQuotDiagLinear`; consumers rewrite with it instead of
unfolding the structure). -/
theorem unNormQuotDiagLinear_val_apply (c : invariants B.ρ) (V : (OpenNormalSubgroup G)ᵒᵈ) :
    (unNormQuotDiagLinear B c).val V = Submodule.Quotient.mk c :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The kernel of the UN-norm diagonal is the intersection of the UN-norm
denominators `⋂_V range (unLayerNorm B V)` (an invariant `c` maps to zero iff its
class vanishes in every layer, i.e. `c` lies in every `N_{G/V}\UN_V(B)`). -/
-- blueprint.tex cf:tate-les-lc(i) (`ker (B^G → varprojlim) = ⋂_V N_{G/V}\UN_V(B)`)
theorem unNormQuotDiagLinear_ker :
    LinearMap.ker (unNormQuotDiagLinear B)
      = ⨅ V : OpenNormalSubgroup G, LinearMap.range (unLayerNorm B V) := by
  ext c
  simp only [LinearMap.mem_ker, Submodule.mem_iInf]
  constructor
  · intro h V
    have hval := congrFun (congrArg Subtype.val h) (OrderDual.toDual V)
    rw [unNormQuotDiagLinear_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
    exact (Submodule.Quotient.mk_eq_zero _).mp hval
  · intro h
    apply Subtype.ext; funext V
    rw [unNormQuotDiagLinear_val_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h (OrderDual.ofDual V))

omit [TotallyDisconnectedSpace G] in
/-- **Closedness of the UN-norm denominator.** For level-compact `B`, the UN-norm
denominator `unNormDenom B U = range (unLayerNorm B U)`, viewed inside `B^G`, is a
closed subset for the compact Hausdorff invariants topology.  It is the continuous
(`unLayerNorm_continuous`) image of the compact space `\UN_U(B)`
(`layerUniversalNormsCoeffTopology_compactSpace`), hence compact, hence closed in
the Hausdorff `B^G`.  UN-norm analogue of `tateZeroDenom_isClosed`. -/
-- blueprint.tex cf:universal-norms-lc (`N_{G/U}\UN_U(B)` is closed in `B^G`)
theorem unNormDenom_isClosed (hlc : IsLevelCompact B) (U : OpenNormalSubgroup G) :
    @IsClosed _ (invariantsTopology hlc) (SetLike.coe (unNormDenom B U)) := by
  let := invariantsTopology hlc
  have := invariants_t2Space hlc
  have hr : (SetLike.coe (unNormDenom B U) : Set (invariants B.ρ))
      = Set.range (unLayerNorm B U) := by
    rw [unNormDenom]
    ext x
    simp [LinearMap.mem_range]
  rw [hr]
  have hcont := unLayerNorm_continuous hlc U
  rw [ModuleCat.hom_ofHom] at hcont
  exact (@isCompact_range _ _ (layerUniversalNormsCoeffTopology hlc U) _
    (layerUniversalNormsCoeffTopology_compactSpace hlc U) _ hcont).isClosed

/-- **Cantor lift for a constant-numerator quotient tower.**  In a compact topological
additive group `M`, let `D i` be closed submodules indexed by a nonempty meet-semilattice and
`y i ∈ M ⧸ D i` a family whose fibres are antitone (`i ≤ j` and `[c] = y i` give
`[c] = y j`).  Then one `c : M` represents every `y i`: the fibres are closed cosets of the
`D i`, directed under `⊓`, so Cantor's intersection theorem gives a common point.

This is the argument shared by the degree-`0` diagonal surjectivities
(`tateZeroDiag_surjective`, `unNormQuotDiag_surjective`), extracted per
PORT_STANDARD.md §3 rule 7. -/
theorem exists_forall_mk_eq_of_isClosed {ι R M : Type*} [SemilatticeInf ι] [Nonempty ι]
    [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M] [CompactSpace M]
    [IsTopologicalAddGroup M] (D : ι → Submodule R M) (hD : ∀ i, IsClosed (D i : Set M))
    (y : ∀ i, M ⧸ D i)
    (hy : ∀ {i j : ι}, i ≤ j → ∀ c : M, Submodule.Quotient.mk c = y i →
      Submodule.Quotient.mk c = y j) :
    ∃ c : M, ∀ i, Submodule.Quotient.mk c = y i := by
  set S : ι → Set M := fun i => {c | Submodule.Quotient.mk c = y i} with hS
  have hanti : ∀ {i j : ι}, i ≤ j → S i ⊆ S j := fun h c hc => hy h c hc
  -- each fibre is a coset of the closed `D i`, hence closed
  have hcl : ∀ i, IsClosed (S i) := by
    intro i
    obtain ⟨c₀, hc₀⟩ := Submodule.Quotient.mk_surjective _ (y i)
    have hSeq : S i = (· + c₀) '' (D i : Set M) := by
      ext c
      simp only [hS, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
      rw [← hc₀, Submodule.Quotient.eq]
      constructor
      · intro h
        exact ⟨c - c₀, h, by abel⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    rw [hSeq]
    exact isClosedMap_add_right c₀ _ (hD i)
  have hne : ∀ i, (S i).Nonempty := fun i => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (y i)
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun i j => ⟨i ⊓ j, hanti inf_le_left, hanti inf_le_right⟩) hne
    (fun i => (hcl i).isCompact) hcl
  exact ⟨c, fun i => Set.mem_iInter.mp hc i⟩

omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the UN-norm diagonal** (compact-fibre / König argument).  For
level-compact `B`, every coherent family in `varprojlim_V (B^G/N_{G/V}\UN_V(B))` is
the diagonal of a single invariant.  The UN-norm analogue of
`tateZeroDiag_surjective`; deferred to `class-formations-6-2-2-2-2-2-1-3-3-1-1`. -/
-- blueprint.tex cf:tate-les-lc(i) (`B^G ↠ varprojlim_V (B^G/N_{G/V}\UN_V(B))`, König)
theorem unNormQuotDiag_surjective (hlc : IsLevelCompact B) :
    Function.Surjective (unNormQuotDiagLinear B) := by
  -- Cantor's nested-closed-set intersection (`exists_forall_mk_eq_of_isClosed`) in the
  -- compact topology on `B^G`, the denominators `unNormDenom B U` being closed
  -- (`unNormDenom_isClosed`); the numerator is the constant `B^G`, so coherence of `y`
  -- is exactly antitonicity of the fibres.
  let := invariantsTopology hlc
  have := invariants_compactSpace hlc
  have := invariants_topologicalAddGroup hlc
  have : Nonempty (OpenNormalSubgroup G) := ⟨topOpenNormal⟩
  intro y
  obtain ⟨c, hc⟩ := exists_forall_mk_eq_of_isClosed (unNormDenom B) (unNormDenom_isClosed B hlc)
    (fun U => y.val (OrderDual.toDual U)) fun {V U} h c hc => by
      have hcoh := (mem_AddInvLim.mp ((mem_unNormQuotLimitSub B).mp y.2))
        (OrderDual.toDual_le_toDual.mpr h)
      rw [← hc, LinearMap.toAddMonoidHom_coe] at hcoh
      exact (unNormTateTransition_mk B _ c).symm.trans hcoh
  refine ⟨c, Subtype.ext (funext fun U' => ?_)⟩
  rw [unNormQuotDiagLinear_val_apply]
  exact hc (OrderDual.ofDual U')

/-- **`cf:universal-norms-lc`, UN-norm `k`-linear form.**  For level-compact `B`,
the concrete degree-`0` UN-norm-quotient inverse limit is `B^G / N_G B`,
`k`-linearly.  The kernel `⋂_V range (unLayerNorm B V)` is identified with the
universal norms via `iInf_unLayerNorm_range_eq_universalNorms_comap`. -/
-- blueprint.tex cf:universal-norms-lc (`varprojlim_V (B^G/N_{G/V}\UN_V(B)) ≅ B^G / N_G B`)
noncomputable def unNormQuotLinearQuotEquiv (hlc : IsLevelCompact B) :
    ↥(unNormQuotLimitSub B) ≃ₗ[k]
      ((invariants B.ρ) ⧸ (universalNorms B).comap (invariants B.ρ).subtype) :=
  ((LinearMap.quotKerEquivOfSurjective (unNormQuotDiagLinear B)
      (unNormQuotDiag_surjective B hlc)).symm.trans
    (Submodule.quotEquivOfEq _ _ (by
      rw [unNormQuotDiagLinear_ker]
      exact iInf_unLayerNorm_range_eq_universalNorms_comap B hlc)))

omit [TotallyDisconnectedSpace G] in
/-- The UN-norm universal-norm quotient equivalence sends the diagonal class of `c`
to the class of `c`. -/
-- blueprint.tex cf:universal-norms-lc (diagonal compatibility)
theorem unNormQuotLinearQuotEquiv_diag (hlc : IsLevelCompact B) (c : invariants B.ρ) :
    unNormQuotLinearQuotEquiv B hlc (unNormQuotDiagLinear B c) = Submodule.Quotient.mk c := by
  rw [unNormQuotLinearQuotEquiv, LinearEquiv.trans_apply]
  rw [show ((unNormQuotDiagLinear B).quotKerEquivOfSurjective
        (unNormQuotDiag_surjective B hlc)).symm (unNormQuotDiagLinear B c)
        = Submodule.Quotient.mk c from by
        rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]]
  rw [Submodule.quotEquivOfEq_mk]

end Diagonal

/-! ## The term isomorphism `limit (ι ⋙ unNormQuotDiagram B) ≅ B^G/N_G B` -/

section TermIso

variable (A A'' : Rep k G) (j : A ⟶ A'') (h : UNSurjHyp A A'' j)

/-- **The degree-`0` UN-norm-quotient term isomorphism.**  For level-compact `B`,
the `J`-restricted UN-norm-quotient limit `limit ((…).ι ⋙ unNormQuotDiagram B)` is
the concrete universal-norm quotient `B^G/N_G B`.  Cofinality of `J`
(`Functor.Initial.limitIso`) followed by the concrete limit iso
`unNormQuotFullLimitIso` and the `k`-linear identification
`unNormQuotLinearQuotEquiv`.  Covers BOTH middle (`B = A`) and right (`B = A''`)
terms. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,B) ≅ B^G / N_G B`, UN-norm model, restricted to J)
-- `@[implicit_reducible]`: a transparent wrapper — an iso composite of named isos
-- (`Functor.Initial.limitIso`, `unNormQuotFullLimitIso`, `unNormQuotLinearQuotEquiv`); same as
-- the tagged `tateLESQuotZeroTermIso`.
@[implicit_reducible]
noncomputable def unNormQuotZeroTermIso (B : Rep k G) (hB : IsLevelCompact B) :
    limit ((unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram B)
      ≅ ModuleCat.of k
          ((invariants B.ρ) ⧸ (universalNorms B).comap (invariants B.ρ).subtype) :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι (unNormQuotDiagram B)).trans
    ((unNormQuotFullLimitIso B).trans (unNormQuotLinearQuotEquiv B hB).toModuleIso)

omit [TotallyDisconnectedSpace G] in
/-- Leg law for the term iso, inverse direction: `T_B.inv` on a class `[c]` reads
off `[c]` on every `J`-layer projection. -/
theorem unNormQuotZeroTermIso_inv_π (B : Rep k G) (hB : IsLevelCompact B)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) (c : invariants B.ρ) :
    (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram B) V).hom
        ((unNormQuotZeroTermIso A A'' j h B hB).inv.hom (Submodule.Quotient.mk c))
      = Submodule.Quotient.mk c := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  have hpre : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (unNormQuotDiagram B)).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram B) V
      = limit.π (unNormQuotDiagram B) V.obj := by
    rw [Functor.Initial.limitIso, Iso.symm_inv, asIso_hom]
    exact limit.pre_π (unNormQuotDiagram B) (unNormImageSurjProperty A A'' j).ι V
  have hz : (unNormQuotLinearQuotEquiv B hB).symm (Submodule.Quotient.mk c)
      = unNormQuotDiagLinear B c := by
    rw [LinearEquiv.symm_apply_eq, unNormQuotLinearQuotEquiv_diag]
  have hTinv : (unNormQuotZeroTermIso A A'' j h B hB).inv.hom (Submodule.Quotient.mk c)
      = (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unNormQuotDiagram B)).inv.hom
          ((unNormQuotFullLimitIso B).inv.hom (unNormQuotDiagLinear B c)) := by
    simp only [unNormQuotZeroTermIso, Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_coe, hz]
  rw [hTinv]
  have e1 := congrArg (fun m => ModuleCat.Hom.hom m
      ((unNormQuotFullLimitIso B).inv.hom (unNormQuotDiagLinear B c))) hpre
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
  exact (e1.trans (unNormQuotFullLimitIso_inv_π B V.obj (unNormQuotDiagLinear B c))).trans
    (unNormQuotDiagLinear_val_apply B c _)

omit [TotallyDisconnectedSpace G] in
/-- **The map-matching square.**  Under the term isomorphisms, the `J`-limit map
`limMap (whiskerLeft ι (unNormQuotCoeffNatTrans X Y g))` becomes the concrete
universal-norm quotient map `Submodule.mapQ (coeffInvariantsMapG X Y g)` on
`X^G/N_G X → Y^G/N_G Y`.  This is the RIGHT-square (`β`, `g = j`) matching lemma. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-`0` UN-norm-quotient coefficient naturality, J-limit)
theorem unNormQuotZeroTermIso_naturality (X Y : Rep k G) (g : X ⟶ Y)
    (hX : IsLevelCompact X) (hY : IsLevelCompact Y) :
    (unNormQuotZeroTermIso A A'' j h X hX).inv
        ≫ limMap (Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
            (unNormQuotCoeffNatTrans X Y g))
        ≫ (unNormQuotZeroTermIso A A'' j h Y hY).hom
      = ModuleCat.ofHom (Submodule.mapQ
          ((universalNorms X).comap (invariants X.ρ).subtype)
          ((universalNorms Y).comap (invariants Y.ρ).subtype)
          (coeffInvariantsMapG X Y g)
          (coeffInvariantsMapG_universalNorms_comap_le X Y g)) := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  set L := Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (unNormQuotCoeffNatTrans X Y g) with hL
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.mapQ_apply]
  set u1 := (unNormQuotZeroTermIso A A'' j h X hX).inv.hom (Submodule.Quotient.mk c) with hu1
  set u2 := (limMap L).hom u1 with hu2
  have hu2π : ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram Y) V).hom u2
        = Submodule.Quotient.mk (coeffInvariantsMapG X Y g c) := by
    intro V
    have hlim := congrArg (fun m => ModuleCat.Hom.hom m u1) (limMap_π L V)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hlim
    rw [hu2, hlim, hu1, unNormQuotZeroTermIso_inv_π A A'' j h X hX V c]
    simp only [hL, Functor.whiskerLeft_app]
    rfl
  have key : u2 = (unNormQuotZeroTermIso A A'' j h Y hY).inv.hom
      (Submodule.Quotient.mk (coeffInvariantsMapG X Y g c)) := by
    apply Limits.Concrete.limit_ext
      ((unNormImageSurjProperty A A'' j).ι ⋙ unNormQuotDiagram Y)
    intro V
    have e1 := hu2π V
    have e2 := unNormQuotZeroTermIso_inv_π A A'' j h Y hY V (coeffInvariantsMapG X Y g c)
    exact e1.trans e2.symm
  change (unNormQuotZeroTermIso A A'' j h Y hY).hom.hom u2
      = Submodule.Quotient.mk (coeffInvariantsMapG X Y g c)
  rw [key]
  exact ModuleCat.hom_inv_apply (unNormQuotZeroTermIso A A'' j h Y hY) _

end TermIso

end ClassFieldTheory
