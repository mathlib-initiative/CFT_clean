/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.FlexibilityAugSurj
import CFT.ClassFormations.TateProfiniteNegOneIsoQuot
import CFT.ClassFormations.NegOneFlexibilityQuot
import CFT.ClassFormations.RestrictedDeflationTransition

/-!
# Part 9: the `i = -1` flexibility comparison compatibility square

Task `class-formations-5-3-3-1-3`.  This module closes the `i = -1` presentation
bridge for the flexibility comparison (blueprint `\label{cf:flexibility}`,
blueprint.tex ~7378–7415): it identifies the categorical comparison
`F.flexibilityComparison (-1) hi`, transported through the two degree-`(-1)`
presentation isomorphisms

* `FlexibleFamily.flexibilityLimitNegOneIsoQuot`
  (`NegOneFlexibilityQuot.lean`, child `class-formations-5-3-3-1-2-3`):
  `F.flexibilityLimit (-1) hi ≅ ModuleCat.of k (↥negOneLimitOverSubMod ⧸ augLimitSubModOver)`
  (the A(U)-side presentation);
* `tateProfiniteNegOneIsoQuot`
  (`TateProfiniteNegOneIsoQuot.lean`, child `class-formations-5-3-3-1-1-3`):
  `tateProfinite A (-1) ≅ ModuleCat.of k (↥negOneLimitSub A ⧸ (augLimitSub A).comap …)`
  (the A-side presentation),

with the concrete `k`-linear map induced on the two quotients by the submodule
inclusions

* numerator: `negOneLimitOverSub F ↪ negOneLimit A` (via `negOneLimitOverSub_eq`,
  encoded as `negOneLimitOverSubMod F ≤ negOneLimitSub A`);
* denominator: `augLimitSub F ↪ augLimit A` (`augLimitSub_le_augLimit`).

## Main declarations

* `FlexibleFamily.negOneQuotInducedMap` — the `k`-linear map on quotients
  `(↥negOneLimitOverSubMod ⧸ augLimitSubModOver) →ₗ[k] (↥negOneLimitSub A ⧸ …)`
  induced by the two inclusions (`Submodule.mapQ` of `Submodule.inclusion`).
* `FlexibleFamily.flexibilityComparison_negOne_compatSquare` — the compatibility
  square: `S.inv ≫ F.flexibilityComparison (-1) hi ≫ T.hom = ModuleCat.ofHom
  negOneQuotInducedMap`, where `S`, `T` are the two presentation iso's.

Once this square commutes, `F.flexibilityComparison (-1) hi` is an isomorphism iff
`negOneQuotInducedMap` is — i.e. iff both concrete inclusions are equalities
(`negOneLimitOverSub_eq`, `augLimit_le_augLimitSub`), which is exactly the
degree-`(-1)` flexibility statement.

## Reuse

Reuses `FlexibleFamily.{flexibilityComparison, flexibilityLimitNegOneIsoQuot,
negOneLimitOverSubMod, augLimitSubModOver, augLimitSub_le_augLimit}`,
`CFT.ClassFormations.{tateProfiniteNegOneIsoQuot, negOneLimitSub, augLimitSub}`.
No new limit/norm machinery.
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ProfiniteCohomology
open Representation

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (F : FlexibleFamily A)

omit [TotallyDisconnectedSpace G] in
/-- The numerator inclusion `negOneLimitOverSub F ↪ negOneLimit A`, as
`negOneLimitOverSubMod F ≤ negOneLimitSub A` (same ambient product type): every
`A(U)`-thread is in particular a norm-kernel thread (forget the extra
`x U ∈ A(U)` constraint of `negOneLimitOverSub`). -/
-- blueprint.tex cf:flexibility (i = -1 compatibility square: numerator inclusion)
theorem negOneLimitOverSubMod_le_negOneLimitSub :
    F.negOneLimitOverSubMod ≤ negOneLimitSub A :=
  fun _ hx =>
    (mem_negOneLimitSub A).mpr (F.mem_negOneLimitOverSub.mp (F.mem_negOneLimitOverSubMod.mp hx)).1

/-- **The concrete quotient map induced by the two inclusions**
(`\label{cf:flexibility}`, `i = -1`): the `k`-linear map on quotients induced by
the numerator inclusion `negOneLimitOverSub F ↪ negOneLimit A`
(`negOneLimitOverSubMod_le_negOneLimitSub`) carrying the denominator
`augLimitSub F` into `augLimit A` (`augLimitSub_le_augLimit`).  This is the map
against which the flexibility comparison is compared in the compatibility
square.

`@[implicit_reducible]`: a transparent wrapper — `Submodule.mapQ` of the named inclusion
`Submodule.inclusion negOneLimitOverSubMod_le_negOneLimitSub` (the compatibility argument is a
proof). -/
-- blueprint.tex cf:flexibility (i = -1 compatibility square: induced quotient map)
@[implicit_reducible]
noncomputable def negOneQuotInducedMap :
    (↥(F.negOneLimitOverSubMod) ⧸ F.augLimitSubModOver) →ₗ[k]
      (↥(negOneLimitSub A) ⧸
        (_root_.CFT.ClassFormations.augLimitSub A).comap (negOneLimitSub A).subtype) :=
  Submodule.mapQ _ _ (Submodule.inclusion F.negOneLimitOverSubMod_le_negOneLimitSub)
    (by
      intro y hy
      -- `hy : y ∈ augLimitSubModOver`, i.e. `y.1 ∈ augLimitSub F`.
      rw [Submodule.mem_comap]
      -- goal: `inclusion _ y ∈ (augLimitSub A).comap (negOneLimitSub A).subtype`
      rw [Submodule.mem_comap, Submodule.subtype_apply]
      have hy' : (y : ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
          Rep.quotientToInvariants A (OrderDual.ofDual U).toSubgroup) ∈ F.augLimitSub := hy
      exact (F.augLimitSub_le_augLimit hy' : _ ∈ _root_.CFT.ClassFormations.augLimit A))

omit [TotallyDisconnectedSpace G] in
/-- **Projection law of the A-side inverse-limit presentation**
(`\label{cf:flexibility}`, `i = -1`).  Mirror of `negOneQuotLimitIsoModel_inv_π`
for the target A-side model: the `tateProfiniteNegOneInvLimIso` composed with
evaluation-at-`U` followed by the per-layer presentation `.inv` recovers the
profinite Tate projection `tateProfiniteπ`.  This is `limit.isoLimitCone_hom_π`
for the concrete `tateNegOneLimitCone`. -/
-- blueprint.tex cf:flexibility (i = -1 A-side inverse-limit projection law)
theorem tateProfiniteNegOneInvLimIso_hom_π (U : OpenNormalSubgroup G) :
    (tateProfiniteNegOneInvLimIso A).hom
        ≫ ModuleCat.ofHom (tateNegOneLimitSubEval A (OrderDual.toDual U))
        ≫ (profiniteLayerTateNegOneIso A U).inv
      = tateProfiniteπ A (-1) (by norm_num) U := by
  rw [tateProfiniteNegOneInvLimIso, Iso.trans_hom, tateProfiniteπ, Category.assoc]
  refine congrArg (fun m => eqToHom (tateProfinite_of_nonpos A (-1) (by norm_num)) ≫ m) ?_
  exact limit.isoLimitCone_hom_π
    ⟨tateNegOneLimitCone A, tateNegOneLimitConeIsLimit A⟩ U

set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- **The finite-layer core of the `i = -1` compatibility square**
(`\label{cf:flexibility}`): at a single layer `U`, the layerwise inclusion
`A(U) ↪ A^U` transported through the source per-layer presentation
`layerTateNegOneSub U` and the target per-layer presentation
`profiniteLayerTateNegOneIso A U` sends the per-layer class
`negOneQuotComp x U = ⟦⟨x_U, _⟩⟧` of the coherent lift `x` to the class of the
same underlying vector in `Θ⁻¹(G/U, A^U)`, i.e. the `U`-component of the
concrete Tate diagonal `tateNegOneDiagLinear` on the inclusion of `x`.

This is the pure finite-layer (no inverse limit) content isolated by the
machine-checked chaining in `flexibilityComparison_negOne_invLim_apply`. -/
-- blueprint.tex cf:flexibility (i = -1 compatibility square: finite-layer inclusion core)
theorem flexibilityComparison_negOne_layer (hi : (-1 : ℤ) ≤ -1)
    (x : ↥(F.negOneLimitOverSubMod)) (U : OpenNormalSubgroup G) :
    (profiniteLayerTateNegOneIso A U).hom.hom
        (((tateCohomologyFunctor (-1)).map (F.inclusion U)).hom
          ((F.layerTateNegOneSub U).inv.hom (F.negOneQuotComp x (OrderDual.toDual U))))
      = (tateNegOneDiagLinear A
          (Submodule.inclusion F.negOneLimitOverSubMod_le_negOneLimitSub x)).1
            (OrderDual.toDual U) := by
  -- `hi` is part of `port-source`'s statement but unused by the proof (TechDebt.md Part II §21:
  -- binder names are statement text, so it is kept and consumed here).
  have _ := hi
  -- Coefficient naturality (`tateNegOne_coeffMap_conj`): through the presentation
  -- iso's `modifiedHomologyZeroIsoTateNegOne`, the coefficient map
  -- `Θ.map (F.inclusion U)` is the `Submodule.mapQ` of `coeffMapNormKer (F.inclusion U)`
  -- on the norm-kernel quotients.  `profiniteLayerTateNegOneIso A U .hom` and
  -- `layerTateNegOneSub U .inv` are defeq to the presentation legs, so the LHS
  -- composite is exactly that `mapQ` on the per-layer class `negOneQuotComp x U`.
  rw [tateNegOneDiagLinear_val_apply]
  have hconj := tateNegOne_coeffMap_conj (F.inclusion U)
  -- Apply the conjugation identity to the per-layer class.  The `profinite`/`layer`
  -- presentation legs are (`rfl`-)defeq to `(modHom _).inv`/`(modHom _).hom`, and
  -- `mapQ` of `coeffMapNormKer (F.inclusion U)` on `negOneQuotComp x U` computes to
  -- the class of the same underlying `A`-vector, so `exact` closes by defeq.
  have h := congrArg (fun m => ModuleCat.Hom.hom m
    (F.negOneQuotComp x (OrderDual.toDual U))) hconj
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp,
    ModuleCat.hom_ofHom] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
-- The layerwise chaining unfolds the two nested presentation isos plus the comparison cone in
-- the `set`/`congrArg`/`simp` steps; fails at the default 200000 (`whnf` timeout, measured).
omit [TotallyDisconnectedSpace G] in
/-- **Concrete core of the `i = -1` compatibility square** (`\label{cf:flexibility}`).
At the level of the concrete inverse-limit models, the flexibility comparison
transported through the source `A(U)`-side model iso and the target A-side
inverse-limit iso is the concrete `k`-linear Tate diagonal `tateNegOneDiagLinear`
applied to the inclusion of the coherent lift `x` into `negOneLimitSub A`.

Checked layerwise via the model projection law, the comparison cone-leg
identity, and the Tate inverse-limit projection, reducing to `A(U) ↪ A^U`. -/
-- blueprint.tex cf:flexibility (i = -1 compatibility square: concrete core)
theorem flexibilityComparison_negOne_invLim_apply (hlc : IsLevelCompact A)
    (hi : (-1 : ℤ) ≤ -1) (x : ↥(F.negOneLimitOverSubMod)) :
    (tateProfiniteNegOneInvLimIso A).hom.hom
        ((F.flexibilityComparison (-1) hi).hom
          ((F.flexibilityLimitNegOneIsoModel hi).inv.hom (F.negOneQuotProj x)))
      = tateNegOneDiagLinear A
          (Submodule.inclusion F.negOneLimitOverSubMod_le_negOneLimitSub x) := by
  -- `hlc` is part of `port-source`'s statement but unused by the proof (TechDebt.md Part II §21:
  -- binder names are statement text, so it is kept and consumed here).
  have _ := hlc
  -- Check the identity layerwise in the concrete product `∏_U Θ⁻¹(G/U, A^U)`.
  apply Subtype.ext
  funext U'
  obtain ⟨U, rfl⟩ : ∃ U, OrderDual.toDual U = U' := ⟨OrderDual.ofDual U', rfl⟩
  set w1 := (F.flexibilityLimitNegOneIsoModel hi).inv.hom (F.negOneQuotProj x) with hw1
  set w2 := (F.flexibilityComparison (-1) hi).hom w1 with hw2
  -- Step 1 (A-side inverse-limit projection law): `(layerIso U).inv (LHS_U) = tateProfiniteπ w2`.
  have hA := congrArg (fun m => m.hom w2) (tateProfiniteNegOneInvLimIso_hom_π (A := A) U)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hA
  -- Step 2 (comparison cone-leg identity): rewrite `tateProfiniteπ w2`.
  have hIncl := congrArg (fun m => m.hom w1)
    (F.flexibilityLimitπ_comp_inclusion (-1) hi U)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hIncl
  -- Step 3 (model projection law): rewrite `flexibilityLimitπ w1`.
  have hMod := congrArg (fun m => m.hom (F.negOneQuotProj x))
    (F.flexibilityLimitNegOneIsoModel_inv_π hi U)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hMod
  -- Assemble.  `LHS_U = (layerIso U).hom (tateProfiniteπ w2)` (apply `(layerIso U).hom` to hA).
  have hLHS : ((tateProfiniteNegOneInvLimIso A).hom.hom w2).1 (OrderDual.toDual U)
      = (profiniteLayerTateNegOneIso A U).hom.hom
          ((tateProfiniteπ A (-1) (by norm_num) U).hom w2) := by
    rw [← hA]
    exact (ModuleCat.hom_inv_apply (profiniteLayerTateNegOneIso A U) _).symm
  rw [hLHS]
  -- `tateProfiniteπ w2 = tateProfiniteπ (comparison w1) = (Θ.map incl) (flexibilityLimitπ w1)`.
  rw [hw2, ← hIncl, hMod]
  -- Finite-layer core.
  exact F.flexibilityComparison_negOne_layer hi x U

-- The presentation isos assemble several nested `Iso.trans`/`ModuleCat`
-- coercions; unfolding them for the pointwise identity (the `hThom` presentation
-- `rfl` at the folded `tateProfiniteNegOneIsoQuot` seam) is a genuine `isDefEq`
-- cost not covered by the cup-associativity TRANSPORT-API. MEASURED (binary
-- search via `set_option maxHeartbeats … in` + `lake build`): fails at 400000
-- (`isDefEq` timeout in `hThom`), passes at 800000; retained at the 800000
-- ceiling.
set_option maxHeartbeats 800000 in
-- See the measurement above: `isDefEq` timeout in `hThom` at 400000, passes at 800000.
omit [TotallyDisconnectedSpace G] in
/-- **The `i = -1` flexibility comparison compatibility square**
(`\label{cf:flexibility}`, i = -1).  The categorical comparison
`F.flexibilityComparison (-1) hi`, transported through the A(U)-side presentation
`flexibilityLimitNegOneIsoQuot` (source) and the A-side presentation
`tateProfiniteNegOneIsoQuot` (target), equals the concrete `k`-linear map
`negOneQuotInducedMap` induced on the two quotients by the submodule inclusions
`negOneLimitOverSub F ↪ negOneLimit A` and `augLimitSub F ↪ augLimit A`.

This coheres with `flexibilityLimitπ_comp_inclusion`: the comparison's defining
cone-leg identity, once pushed through the two presentations (whose projection
laws `flexibilityLimitNegOneIsoModel_inv_π` / `tateProfiniteNegOne…π` express the
presentation maps in terms of the layerwise projections), reduces layerwise to
the inclusion `A(U) ↪ A^U`, which is exactly `Submodule.mapQ` of the two
inclusions. -/
-- blueprint.tex cf:flexibility (i = -1 compatibility square)
theorem flexibilityComparison_negOne_compatSquare (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (hi : (-1 : ℤ) ≤ -1) :
    (F.flexibilityLimitNegOneIsoQuot hlc hcl hi).inv
        ≫ F.flexibilityComparison (-1) hi
        ≫ (tateProfiniteNegOneIsoQuot A hlc).hom
      = ModuleCat.ofHom (F.negOneQuotInducedMap) := by
  -- Reduce to a pointwise identity on quotient classes `⟦x⟧`, `x ∈ negOneLimitOverSubMod`.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  -- Source presentation: `S.inv ⟦x⟧ = model.inv (negOneQuotProj x)`.
  have hSinv : (F.flexibilityLimitNegOneIsoQuot hlc hcl hi).inv.hom (Submodule.Quotient.mk x)
      = (F.flexibilityLimitNegOneIsoModel hi).inv.hom (F.negOneQuotProj x) := by
    rw [flexibilityLimitNegOneIsoQuot]
    simp only [Iso.trans_inv, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    congr 1
  -- Target presentation: `T.hom w = tateNegOneLinearQuotEquiv (invLimIso.hom w)`.
  have hThom : ∀ w, (tateProfiniteNegOneIsoQuot A hlc).hom.hom w
      = (tateNegOneLinearQuotEquiv A hlc) ((tateProfiniteNegOneInvLimIso A).hom.hom w) := by
    intro w
    rw [tateProfiniteNegOneIsoQuot, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  -- Target presentation collapses the diagonal to the class of its argument.
  have hTe : (tateNegOneLinearQuotEquiv A hlc)
        (tateNegOneDiagLinear A
          (Submodule.inclusion F.negOneLimitOverSubMod_le_negOneLimitSub x))
      = Submodule.Quotient.mk
          (Submodule.inclusion F.negOneLimitOverSubMod_le_negOneLimitSub x) := by
    rw [tateNegOneLinearQuotEquiv]
    simp only [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk]
  -- RHS: `negOneQuotInducedMap ⟦x⟧ = ⟦inclusion x⟧`.
  have hRHS : (ModuleCat.ofHom (F.negOneQuotInducedMap)).hom (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk
          (Submodule.inclusion F.negOneLimitOverSubMod_le_negOneLimitSub x) := by
    rw [ModuleCat.hom_ofHom, negOneQuotInducedMap, Submodule.mapQ_apply]
  -- Assemble: break the composition, then use the three presentation facts and the
  -- concrete core `flexibilityComparison_negOne_invLim_apply`.
  rw [hRHS]
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  rw [hSinv, hThom, flexibilityComparison_negOne_invLim_apply F hlc hi x, hTe]

omit [TotallyDisconnectedSpace G] in
/-- **Numerator submodules agree** (`\label{cf:flexibility}`, `i = -1`): the
norm-kernel sub-limit over `A(U)` equals the full norm-kernel limit as
`Submodule k`'s, by `negOneLimitOverSub_eq` (`class-formations-5-3-1`).  Both
sides have the same underlying set, so `Submodule.ext` reduces to that
set-level equality. -/
-- blueprint.tex cf:flexibility (norm kernels, i = -1: numerators agree)
theorem negOneLimitOverSubMod_eq_negOneLimitSub :
    F.negOneLimitOverSubMod = negOneLimitSub A := by
  apply Submodule.ext; intro z
  rw [F.mem_negOneLimitOverSubMod, mem_negOneLimitSub, F.negOneLimitOverSub_eq]

omit [TotallyDisconnectedSpace G] in
/-- **The `i = -1` flexibility comparison is an isomorphism**
(`\label{cf:flexibility}`, blueprint.tex ~7378–7415).  Assembled from the
presentation bridge (`flexibilityComparison_negOne_compatSquare`) and the two
halves of the degree-`(-1)` flexibility statement: the numerators agree
(`negOneLimitOverSub_eq`, `class-formations-5-3-1`) and the denominators agree
(`augLimit_le_augLimitSub hlc` with `augLimitSub_le_augLimit`,
`class-formations-5-3-2`).  Equal numerators + equal denominators make the
induced quotient map `negOneQuotInducedMap` bijective, hence (in the balanced
`ModuleCat.{u} k`) an isomorphism; transporting across the two presentation
isos via the compatibility square identifies it with the categorical
comparison.

The `IsLevelCompact A` hypothesis is genuinely used, in the augmentation
(denominator) half `augLimit_le_augLimitSub`, matching the blueprint and the
sibling `flexibilityComparison_isIso_le_negTwo`.  Relocated here from
`RestrictedDeflationTransition` (where `flexibilityComparison` is defined but the
presentation bridge is not yet available) so the proof can consume the bridge. -/
-- blueprint.tex cf:flexibility (norm kernels + augmentation, i = -1)
-- blueprint.tex cf:flexibility (level-compact hypothesis, i = -1)
theorem flexibilityComparison_isIso_negOne (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (hi : (-1 : ℤ) ≤ -1) :
    IsIso (F.flexibilityComparison (-1) hi) := by
  -- The induced quotient map is injective and surjective, since numerators and
  -- denominators agree.
  have hnum := F.negOneLimitOverSubMod_eq_negOneLimitSub
  have hinj : Function.Injective F.negOneQuotInducedMap := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    simp only [negOneQuotInducedMap, Submodule.mapQ_apply, Submodule.Quotient.eq,
      Submodule.mem_comap, map_sub, Submodule.subtype_apply,
      Submodule.coe_inclusion] at hab
    rw [Submodule.Quotient.eq]
    refine Submodule.mem_comap.mpr ?_
    simp only [map_sub, Submodule.subtype_apply, F.mem_augLimitSubMod]
    exact F.augLimit_le_augLimitSub hlc ((CFT.ClassFormations.mem_augLimitSub A).mp hab)
  have hsurj : Function.Surjective F.negOneQuotInducedMap := by
    intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ⟨Submodule.Quotient.mk ⟨(z : _), hnum.symm ▸ z.2⟩, ?_⟩
    simp only [negOneQuotInducedMap, Submodule.mapQ_apply]
    rfl
  -- Bijective linear map ⇒ iso in the balanced category `ModuleCat.{u} k`.
  have : Mono (ModuleCat.ofHom F.negOneQuotInducedMap) := by
    rw [ModuleCat.mono_iff_injective]; exact hinj
  have : Epi (ModuleCat.ofHom F.negOneQuotInducedMap) := by
    rw [ModuleCat.epi_iff_surjective]; exact hsurj
  have hM : IsIso (ModuleCat.ofHom F.negOneQuotInducedMap) := isIso_of_mono_of_epi _
  -- Transport across the two presentation isos via the compatibility square.
  have hsq := F.flexibilityComparison_negOne_compatSquare hlc hcl hi
  have hfac : F.flexibilityComparison (-1) hi
      = (F.flexibilityLimitNegOneIsoQuot hlc hcl hi).hom
        ≫ ModuleCat.ofHom F.negOneQuotInducedMap
        ≫ (tateProfiniteNegOneIsoQuot A hlc).inv := by
    rw [← hsq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hfac]
  infer_instance

end FlexibleFamily

end CFT.ClassFormations
