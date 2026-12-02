/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuot

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZeroNat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns


/-!
# F1: degree-`0` coefficient naturality of `tateProfiniteZeroIsoQuot`

Task `class-formations-6-1-5-2-1-1` (deliverable F1 of the degree-`0` A-side layer
inputs `class-formations-6-1-5-2-1`).  For a morphism of discrete `G`-modules
`f : A' ⟶ A` (with the ambient level-compactness hypotheses `hA'`, `hA`), the
degree-`0` profinite Tate map `tateProfiniteMap A' A f 0`, read through the
universal-norm presentations `tateProfiniteZeroIsoQuot`, is the quotient map
induced by `f.hom : (A')^G → A^G` on the universal-norm quotients:

```
  (tateProfiniteZeroIsoQuot A' hA').inv
    ≫ tateProfiniteMap A' A f 0
    ≫ (tateProfiniteZeroIsoQuot A hA).hom
  = ModuleCat.ofHom (Submodule.mapQ … (coeffInvariantsMapG f))
```

## Route

* `coeffInvariantsMapG f` — the whole-group invariants map `A'^G → A^G` induced by
  `f`, i.e. `((Rep.invariantsFunctor k G).map f).hom` (the profinite `G` has no
  `Fintype` instance, so the `Fintype`-restricted `coeffInvariantsMap` of
  `TateCohomologyZeroNat.lean` cannot be used at the whole group).
* `profiniteLayerTateZeroIso_coeff_naturality` — the **per-layer** coefficient
  analogue of `profiniteLayerTateZeroIso_naturality`: over the finite quotient
  `G/U`, the degree-`0` finite-layer Tate map `Ĥ⁰(G/U, f^U)` corresponds, through
  `profiniteLayerTateZeroIso`, to the induced quotient map on `layerTateZero`.
  Reduces to the finite-group bridge `tateCohomologyFunctor_map_zero_conj`
  (`TateCohomologyZeroNat.lean`) plus the coefficient-naturality of
  `invariantsOfInvariantsEquiv` (both underlying maps are `f.hom`).
* `tateProfiniteZeroInvLimIso_map_eval` — componentwise naturality of the
  inverse-limit presentation `tateProfiniteZeroInvLimIso` with respect to
  `tateProfiniteMap`, obtained from `limMap`/`limit.isoLimitCone` and the per-layer
  naturality above.

Then F1 follows by cancelling the quotient surjection `A'^G ↠ A'^G/N_G A'` and
computing on the diagonal classes (`tateZeroDiagLinear`).

-- blueprint.tex cf:universal-norms-lc (degree-`0` coefficient naturality)
-- blueprint.tex profinite-cohom:tate-profinite
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A' A : Rep k G) (f : A' ⟶ A)

/-! ## The whole-group invariants map `coeffInvariantsMapG` -/

/-- The whole-group invariants map `A'^G → A^G` induced by `f : A' ⟶ A`, i.e.
`((Rep.invariantsFunctor k G).map f).hom`.  (`coeffInvariantsMap` of
`TateCohomologyZeroNat.lean` needs `[Fintype G]`, unavailable for the profinite
`G`; this is the same map, without the finiteness restriction.) -/
-- blueprint.tex cf:universal-norms-lc (whole-group invariants map `f^G`)
noncomputable def coeffInvariantsMapG : invariants A'.ρ →ₗ[k] invariants A.ρ :=
  ((Rep.invariantsFunctor k G).map f).hom

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
@[simp]
theorem coeffInvariantsMapG_coe (x : invariants A'.ρ) :
    (coeffInvariantsMapG A' A f x : A) = f.hom (x : A') := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Layer well-definedness containment.** `f.hom` carries `N_{G/U}A'^U ∩ A'^G`
into `N_{G/U}A^U ∩ A^G`, so `coeffInvariantsMapG f` descends to the finite-layer
Tate quotients `layerTateZero`. -/
-- blueprint.tex cf:universal-norms-limit (functoriality of the norm image)
theorem coeffInvariantsMapG_normImage_comap_le (U : OpenNormalSubgroup G) :
    (normImage A' U).comap (invariants A'.ρ).subtype
      ≤ Submodule.comap (coeffInvariantsMapG A' A f)
          ((normImage A U).comap (invariants A.ρ).subtype) := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply, coeffInvariantsMapG_coe]
  exact fhom_mem_normImage A' A f U hx

omit [TotallyDisconnectedSpace G] in
/-- **Universal-norm well-definedness containment.** `f.hom` carries
`N_G A' ∩ A'^G` into `N_G A ∩ A^G`, so `coeffInvariantsMapG f` descends to the
universal-norm quotients `A^G / N_G A`. -/
-- blueprint.tex cf:flexibility (functoriality of the universal norms)
theorem coeffInvariantsMapG_universalNorms_comap_le :
    (universalNorms A').comap (invariants A'.ρ).subtype
      ≤ Submodule.comap (coeffInvariantsMapG A' A f)
          ((universalNorms A).comap (invariants A.ρ).subtype) := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply, mem_universalNorms] at hx
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply, coeffInvariantsMapG_coe,
    mem_universalNorms]
  intro U
  exact fhom_mem_normImage A' A f U (hx U)

/-! ## Coefficient naturality of `invariantsOfInvariantsEquiv` -/

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient naturality of `invariantsOfInvariantsEquiv`.** Both the
double-fixed layer invariants map `coeffInvariantsMap (fixedRepMap f U)` (over
`G/U`) and the whole-group invariants map `coeffInvariantsMapG f` act on
underlying vectors by `f.hom`; the invariants-of-invariants identification
`(A^U)^{G/U} = A^G` intertwines them. -/
-- blueprint.tex profinite-cohom:topology (ii) (coefficient naturality of `(A^U)^{G/U}=A^G`)
theorem invariantsOfInvariantsEquiv_coeffInvariantsMap (U : OpenNormalSubgroup G)
    (y : (Rep.quotientToInvariants A' (U : Subgroup G)).ρ.invariants) :
    invariantsOfInvariantsEquiv A (U : Subgroup G)
        (coeffInvariantsMap (fixedRepMap A' A f (U : Subgroup G)) y)
      = coeffInvariantsMapG A' A f (invariantsOfInvariantsEquiv A' (U : Subgroup G) y) := by
  apply Subtype.ext
  rw [invariantsOfInvariantsEquiv_apply_coe, coeffInvariantsMapG_coe,
    invariantsOfInvariantsEquiv_apply_coe]
  exact fixedRepMap_val A' A f U (y : (Rep.quotientToInvariants A' (U : Subgroup G)).V)

/-! ## The diagonal presentation compatibility (`tateZeroLinearQuotEquiv`) -/

omit [TotallyDisconnectedSpace G] in
/-- **The universal-norm quotient equivalence sends the diagonal class of `c` to
the class of `c`.** `tateZeroLinearQuotEquiv` is built as the inverse of the
first-isomorphism equivalence for the diagonal `tateZeroDiagLinear`, so it maps
the diagonal family of `c` back to `mk c`. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`, diagonal compatibility)
theorem tateZeroLinearQuotEquiv_diag (hlc : IsLevelCompact A) (c : invariants A.ρ) :
    tateZeroLinearQuotEquiv A hlc (tateZeroDiagLinear A c) = Submodule.Quotient.mk c := by
  rw [tateZeroLinearQuotEquiv, LinearEquiv.trans_apply]
  rw [show ((tateZeroDiagLinear A).quotKerEquivOfSurjective
        (tateZeroDiagLinear_surjective A hlc)).symm (tateZeroDiagLinear A c)
        = Submodule.Quotient.mk c from by
        rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]]
  rw [Submodule.quotEquivOfEq_mk]

/-! ## The per-layer coefficient naturality of `profiniteLayerTateZeroIso` -/

/-- The finite-layer degree-`0` Tate coefficient map `layerTateZero A' U → layerTateZero A U`
induced by `f.hom` on the whole-group invariants (well defined by
`coeffInvariantsMapG_normImage_comap_le`). -/
-- blueprint.tex cf:universal-norms-lc (finite-layer coefficient map on `Θ⁰(G/U,·)`)
-- Declared `implicit_reducible`: a transparent wrapper, `Submodule.mapQ` of the known map
-- `coeffInvariantsMapG A' A f` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def layerTateZeroCoeffMap (U : OpenNormalSubgroup G) :
    layerTateZero A' U →ₗ[k] layerTateZero A U :=
  Submodule.mapQ _ _ (coeffInvariantsMapG A' A f)
    (coeffInvariantsMapG_normImage_comap_le A' A f U)

omit [TotallyDisconnectedSpace G] in
/-- `layerTateZeroCoeffMap` on a class: apply `coeffInvariantsMapG f` to the representative. -/
theorem layerTateZeroCoeffMap_mk (U : OpenNormalSubgroup G) (c : invariants A'.ρ) :
    layerTateZeroCoeffMap A' A f U (Submodule.Quotient.mk c)
      = Submodule.Quotient.mk (coeffInvariantsMapG A' A f c) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Per-layer coefficient naturality of `profiniteLayerTateZeroIso`** (the
coefficient analogue of `profiniteLayerTateZeroIso_naturality`): over the finite
quotient `G/U`, the degree-`0` finite-layer Tate map induced by `f` corresponds,
through `profiniteLayerTateZeroIso`, to the concrete quotient map
`layerTateZeroCoeffMap` on `layerTateZero = A^G / N_{G/U}A^U`. -/
-- blueprint.tex cf:universal-norms-lc (per-layer degree-`0` coefficient naturality)
theorem profiniteLayerTateZeroIso_coeff_naturality (U : OpenNormalSubgroup G) :
    (profiniteLayerTateZeroIso A' U).inv
        ≫ (_root_.tateCohomologyFunctor 0).map (fixedRepMap A' A f (U : Subgroup G))
        ≫ (profiniteLayerTateZeroIso A U).hom
      = ModuleCat.ofHom (layerTateZeroCoeffMap A' A f U) := by
  rw [profiniteLayerTateZeroIso, profiniteLayerTateZeroIso, Iso.trans_inv, Iso.trans_hom,
    Category.assoc]
  slice_lhs 2 4 => rw [tateCohomologyFunctor_map_zero_conj (fixedRepMap A' A f (U : Subgroup G))]
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨y, rfl⟩ := (layerTateZeroQuotEquiv A' U).surjective q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_inv,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, Submodule.mapQ_apply]
  rw [layerTateZeroQuotEquiv_mk, layerTateZeroQuotEquiv_mk, layerTateZeroCoeffMap_mk,
    invariantsOfInvariantsEquiv_coeffInvariantsMap]

/-! ## Naturality of the inverse-limit presentation `tateProfiniteZeroInvLimIso` -/

omit [TotallyDisconnectedSpace G] in
/-- **Cone-leg law for the degree-`0` inverse-limit presentation.** The composite
`(tateProfiniteZeroInvLimIso B).inv ≫ tateProfiniteπ B 0 V` is the coherent-family
evaluation at `V`, read through `profiniteLayerTateZeroIso`.  (Same proof shape as
`hleg2` in `TateLESBoundaryZeroSnakeTargetTopology.lean`.) -/
-- blueprint.tex profinite-cohom:tate-profinite (cone-leg of the inverse-limit presentation)
theorem tateProfiniteZeroInvLimIso_inv_comp_π (B : Rep k G) (V : OpenNormalSubgroup G) :
    (tateProfiniteZeroInvLimIso B).inv ≫ tateProfiniteπ B 0 (le_refl (0 : ℤ)) V
      = ModuleCat.ofHom (tateZeroLimitSubEval B (OrderDual.toDual V))
          ≫ (profiniteLayerTateZeroIso B V).inv := by
  rw [tateProfiniteZeroInvLimIso, Iso.trans_inv, eqToIso.inv, tateProfiniteπ, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, limit.isoLimitCone_inv_π,
    tateZeroLimitCone_π_app]

omit [TotallyDisconnectedSpace G] in
/-- Element form of `tateProfiniteZeroInvLimIso_inv_comp_π`. -/
theorem tateProfiniteπ_invLimIso_inv (B : Rep k G) (V : OpenNormalSubgroup G)
    (z : (tateZeroLimitSub B)) :
    (tateProfiniteπ B 0 (le_refl (0 : ℤ)) V).hom
        ((tateProfiniteZeroInvLimIso B).inv.hom z)
      = (profiniteLayerTateZeroIso B V).inv.hom
          (tateZeroLimitSubEval B (OrderDual.toDual V) z) := by
  have h := congrArg (fun m => ModuleCat.Hom.hom m z)
    (tateProfiniteZeroInvLimIso_inv_comp_π B V)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

omit [TotallyDisconnectedSpace G] in
/-- Hom-side evaluation of the inverse-limit presentation: evaluating the coherent
family `(tateProfiniteZeroInvLimIso B).hom u` at `V` reads off the layer projection
`tateProfiniteπ B 0 V u` through `profiniteLayerTateZeroIso`. -/
theorem tateProfiniteZeroInvLimIso_hom_eval (B : Rep k G) (V : OpenNormalSubgroup G)
    (u : tateProfinite B 0) :
    ((tateProfiniteZeroInvLimIso B).hom.hom u).val (OrderDual.toDual V)
      = (profiniteLayerTateZeroIso B V).hom.hom
          ((tateProfiniteπ B 0 (le_refl (0 : ℤ)) V).hom u) := by
  have hcancel : (tateProfiniteZeroInvLimIso B).inv.hom
      ((tateProfiniteZeroInvLimIso B).hom.hom u) = u := ModuleCat.inv_hom_apply _ u
  have key := tateProfiniteπ_invLimIso_inv B V ((tateProfiniteZeroInvLimIso B).hom.hom u)
  rw [hcancel, tateZeroLimitSubEval_apply] at key
  have hcancel2 : (profiniteLayerTateZeroIso B V).hom.hom
      ((profiniteLayerTateZeroIso B V).inv.hom
        (((tateProfiniteZeroInvLimIso B).hom.hom u).val (OrderDual.toDual V)))
      = ((tateProfiniteZeroInvLimIso B).hom.hom u).val (OrderDual.toDual V) :=
    ModuleCat.hom_inv_apply _ _
  rw [key, hcancel2]

/-! ## F1: degree-`0` coefficient naturality of `tateProfiniteZeroIsoQuot` -/

omit [TotallyDisconnectedSpace G] in
/-- **The degree-`0` profinite Tate map on diagonal classes.** Read through the
inverse-limit presentations `tateProfiniteZeroInvLimIso`, `tateProfiniteMap A' A f 0`
sends the diagonal class of `c' ∈ A'^G` to the diagonal class of `f^G c'`. -/
-- blueprint.tex cf:universal-norms-lc (degree-`0` coefficient naturality, diagonal classes)
theorem tateProfiniteMap_zero_diag (c' : invariants A'.ρ) :
    (tateProfiniteZeroInvLimIso A).hom.hom
        ((tateProfiniteMap A' A f 0).hom
          ((tateProfiniteZeroInvLimIso A').inv.hom (tateZeroDiagLinear A' c')))
      = tateZeroDiagLinear A (coeffInvariantsMapG A' A f c') := by
  apply Subtype.ext
  funext U
  obtain ⟨V, rfl⟩ := (OrderDual.toDual (α := OpenNormalSubgroup G)).surjective U
  rw [tateProfiniteZeroInvLimIso_hom_eval A V]
  have hcompπ := congrArg (fun m => ModuleCat.Hom.hom m
      ((tateProfiniteZeroInvLimIso A').inv.hom (tateZeroDiagLinear A' c')))
      (tateProfiniteMap_comp_π A' A f 0 (le_refl (0 : ℤ)) V)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcompπ
  rw [hcompπ, tateProfiniteπ_invLimIso_inv A' V (tateZeroDiagLinear A' c'),
    tateZeroLimitSubEval_apply, tateZeroDiagLinear_val_apply, tateZeroDiagLinear_val_apply]
  have hLB := congrArg (fun m => ModuleCat.Hom.hom m
      (Submodule.Quotient.mk c' : layerTateZero A' V))
      (profiniteLayerTateZeroIso_coeff_naturality A' A f V)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    layerTateZeroCoeffMap_mk] at hLB
  exact hLB

omit [TotallyDisconnectedSpace G] in
/-- **F1.** The degree-`0` profinite Tate map `tateProfiniteMap A' A f 0`, read
through the universal-norm presentations `tateProfiniteZeroIsoQuot`, is the
quotient map induced by `f.hom : (A')^G → A^G` on the universal-norm quotients
`A^G / N_G A`. -/
-- blueprint.tex cf:universal-norms-lc (degree-`0` coefficient naturality of `Θ⁰ ≅ A^G/N_G A`)
theorem tateProfiniteZeroIsoQuot_naturality_zero
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) :
    (tateProfiniteZeroIsoQuot A' hA').inv
        ≫ tateProfiniteMap A' A f 0
        ≫ (tateProfiniteZeroIsoQuot A hA).hom
      = ModuleCat.ofHom (Submodule.mapQ
          ((universalNorms A').comap (invariants A'.ρ).subtype)
          ((universalNorms A).comap (invariants A.ρ).subtype)
          (coeffInvariantsMapG A' A f)
          (coeffInvariantsMapG_universalNorms_comap_le A' A f)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨c', rfl⟩ := Submodule.Quotient.mk_surjective _ q
  -- `q_A'` sends the diagonal class of `c'` back to `[c']`.
  have hsymm : (tateZeroLinearQuotEquiv A' hA').symm (Submodule.Quotient.mk c')
      = tateZeroDiagLinear A' c' := by
    apply (tateZeroLinearQuotEquiv A' hA').injective
    rw [LinearEquiv.apply_symm_apply, tateZeroLinearQuotEquiv_diag]
  -- Element form of `(tateProfiniteZeroIsoQuot A' hA').inv` on `[c']`.
  have hinv : (tateProfiniteZeroIsoQuot A' hA').inv.hom (Submodule.Quotient.mk c')
      = (tateProfiniteZeroInvLimIso A').inv.hom (tateZeroDiagLinear A' c') := by
    rw [tateProfiniteZeroIsoQuot]
    simp only [Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
    rw [hsymm]
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    hinv, tateProfiniteZeroIsoQuot]
  simp only [Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  rw [tateProfiniteMap_zero_diag, tateZeroLinearQuotEquiv_diag, Submodule.mapQ_apply]

end ClassFieldTheory
