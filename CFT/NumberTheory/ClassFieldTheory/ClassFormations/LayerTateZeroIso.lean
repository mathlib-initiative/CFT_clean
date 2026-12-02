/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteZeroInvLim

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits


/-!
# Part 9: general-`k` per-layer degree-`0` Tate identification `Θ⁰(G/U, A^U) ≅ layerTateZero A U`

Task `class-formations-2-1-3-1-5-1-1-1-1`.  Over a **general** `CommRing k` (not
just `k = ℤ`), this module supplies the degree-`0` column identification
connecting the actual profinite finite-layer Tate object used by
`tateProfiniteDiagram` / `tateProfiniteTransition` with the concrete quotient
model `layerTateZero` of `UniversalNorms.lean` / `UniversalNormLimits.lean`.

It is the general-`k` analogue of the `ℤ`-only
`ContinuousCohomology.tateProfiniteLayerZeroIso` /
`tateProfiniteTransition_zero_eq_quotientMap`
(`TateProfiniteZeroInvLim.lean`).  There, the `ℤ`-only additive treatment was
forced by a genuine `Module ℤ` diamond on `A : Rep ℤ G`; here the general-`k`
`layerTateZero A U = C^G / N_{G/U}C^U` is an honest `Submodule k` quotient, so
the identification is directly `k`-linear (no additive detour needed).

## Nodes

* `profiniteLayerTateZeroIso A U` — the per-layer degree-`0` Tate identification
  `Θ⁰(G/U, A^U) ≅ A^G / N_{G/U}A^U`, i.e.
  `(tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A U) ≅
    ModuleCat.of k (layerTateZero A U)`.

* `profiniteLayerTateZeroIso_naturality` — for `V ≤ U`, the degree-`0` deflation
  transition `tateProfiniteTransition A hVU 0` corresponds, under
  `profiniteLayerTateZeroIso`, to the concrete quotient transition `tateZeroTransition`.

## Reuse

* `tateCohomologyZeroIso`, `normSubmodule`, `tateNormToInvariants`,
  `deflationTateZero`, `deflationTateZero_eq`, `invariantsInclToFixed`
  (`TateCohomologyZero.lean` / `Deflation.lean`).
* `invariantsOfInvariantsEquiv`, the `V.Normal` instance
  (`TateProfiniteZeroInvLim.lean`).
* `tateCohomologyIsoOfCompatiblePair_zero_conj`, `compatibleInvariantsMap`
  (`TateCohomologyZeroNat.lean`).
* `layerTateZero`, `normImage`, `layerNorm`, `tateZeroTransition`,
  `normImage_mono` (`UniversalNorms.lean` / `UniversalNormLimits.lean`).

-- blueprint.tex cf:universal-norms-lc (degree-`0` Tate deflation)
-- blueprint.tex profinite-cohom:tate-profinite
-- blueprint.tex profinite-cohom:deflation
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G)

omit [TotallyDisconnectedSpace G] in
/-- **The norm submodule matches the norm image under the invariants-of-invariants
identification.**  Under `invariantsOfInvariantsEquiv : (A^U)^{G/U} ≃ₗ[k] A^G`,
the finite-quotient norm submodule `N_{G/U}A^U = normSubmodule (Rep.quotientToInvariants A U)`
(inside `(A^U)^{G/U}`) is carried exactly onto `normImage A U ∩ A^G`
(`(normImage A U).comap (invariants A.ρ).subtype`) — the submodule of `A^G` that
`layerTateZero A U` quotients by.  Both are, on underlying vectors, the image of
the layer norm `N_{G/U} : A^U → A^U`.
-- blueprint.tex cf:universal-norms-lc (`N_{G/U}A^U ⊆ A^G`) -/
theorem normSubmodule_map_eq (U : OpenNormalSubgroup G) :
    (normSubmodule (Rep.quotientToInvariants A (U : Subgroup G))).map
        (invariantsOfInvariantsEquiv A (U : Subgroup G)).toLinearMap
      = (normImage A U).comap (invariants A.ρ).subtype := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [normSubmodule] at hz
    obtain ⟨y, rfl⟩ := hz
    rw [Submodule.mem_comap, Submodule.subtype_apply, normImage, Submodule.mem_map]
    refine ⟨layerNorm A U y, LinearMap.mem_range_self _ _, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, invariantsOfInvariantsEquiv_apply_coe]
    rfl
  · intro hx
    rw [Submodule.mem_comap, Submodule.subtype_apply, normImage, Submodule.mem_map] at hx
    obtain ⟨w, hw, hwx⟩ := hx
    obtain ⟨y, rfl⟩ := hw
    refine ⟨tateNormToInvariants (Rep.quotientToInvariants A (U : Subgroup G)) y,
      LinearMap.mem_range_self _ _, ?_⟩
    apply Subtype.ext
    rw [LinearEquiv.coe_toLinearMap, invariantsOfInvariantsEquiv_apply_coe]
    exact hwx

/-- The quotient transport `((A^U)^{G/U}) / N_{G/U}A^U ≃ₗ[k] A^G / N_{G/U}A^U`
(`= layerTateZero A U`) induced by the invariants-of-invariants identification
`invariantsOfInvariantsEquiv`, over general `k`.  The right-hand quotient is by
`(normImage A U).comap (invariants A.ρ).subtype`, which by `normSubmodule_map_eq`
is the image of `normSubmodule (Rep.quotientToInvariants A U)`. -/
-- blueprint.tex cf:universal-norms-lc ((A^U)^{G/U}/N ≃ A^G/N)
noncomputable def layerTateZeroQuotEquiv (U : OpenNormalSubgroup G) :
    ((Rep.quotientToInvariants A (U : Subgroup G)).ρ.invariants ⧸
        normSubmodule (Rep.quotientToInvariants A (U : Subgroup G))) ≃ₗ[k] layerTateZero A U :=
  Submodule.Quotient.equiv _ _
    (invariantsOfInvariantsEquiv A (U : Subgroup G)) (normSubmodule_map_eq A U)

omit [TotallyDisconnectedSpace G] in
/-- `layerTateZeroQuotEquiv` on a class: it transports the representative along
`invariantsOfInvariantsEquiv`. -/
theorem layerTateZeroQuotEquiv_mk (U : OpenNormalSubgroup G)
    (x : (Rep.quotientToInvariants A (U : Subgroup G)).ρ.invariants) :
    layerTateZeroQuotEquiv A U (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (invariantsOfInvariantsEquiv A (U : Subgroup G) x) :=
  rfl

/-- **Per-layer degree-`0` Tate identification** (general `k`) for
`cf:universal-norms-lc`: for each open normal `U ≤ G`, the degree-`0` Tate
cohomology of the finite quotient `G/U` with coefficients in the layer
`A^U = Rep.quotientToInvariants A U` is `A^G / N_{G/U}A^U = layerTateZero A U`.

Built from `tateCohomologyZeroIso (Rep.quotientToInvariants A U)` — which gives
`Θ⁰(G/U, A^U) ≅ (A^U)^{G/U} / N_{G/U}A^U` — composed with the `k`-linear
quotient transport `layerTateZeroQuotEquiv` carrying `(A^U)^{G/U}/N` to
`A^G / N = layerTateZero A U`.
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex profinite-cohom:tate-profinite -/
-- Declared `implicit_reducible`: a transparent wrapper, the iso composite
-- `tateCohomologyZeroIso _ ≪≫ (layerTateZeroQuotEquiv A U).toModuleIso`
-- (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def profiniteLayerTateZeroIso (U : OpenNormalSubgroup G) :
    (tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A (U : Subgroup G)) ≅
      ModuleCat.of k (layerTateZero A U) :=
  tateCohomologyZeroIso (Rep.quotientToInvariants A (U : Subgroup G)) ≪≫
    (layerTateZeroQuotEquiv A U).toModuleIso

omit [TotallyDisconnectedSpace G] in
/-- **Transition-map compatibility** (general `k`) for `cf:universal-norms-lc`:
under the per-layer isos `profiniteLayerTateZeroIso`, the degree-`0` deflation transition
`tateProfiniteTransition A hVU 0` corresponds to the concrete quotient transition
`tateZeroTransition`.  Concretely the square
```
  Θ⁰(G/V, A^V) --transition--> Θ⁰(G/U, A^U)
      |≅ profiniteLayerTateZeroIso V        |≅ profiniteLayerTateZeroIso U
  layerTateZero A V --tateZeroTransition h--> layerTateZero A U
```
commutes.  General-`k` analogue of `tateProfiniteTransition_zero_eq_quotientMap`.
-- blueprint.tex profinite-cohom:tate-profinite
-- blueprint.tex profinite-cohom:deflation -/
theorem profiniteLayerTateZeroIso_naturality {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (h : V ≤ U) :
    (profiniteLayerTateZeroIso A V).inv
        ≫ tateProfiniteTransition A hVU 0 (le_refl (0 : ℤ))
        ≫ (profiniteLayerTateZeroIso A U).hom
      = ModuleCat.ofHom (tateZeroTransition (A := A) h) := by
  set B := Rep.quotientToInvariants A (V : Subgroup G) with hB
  set C := Rep.quotientToInvariants A (U : Subgroup G) with hC
  set P := TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G) with hP
  set e := (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
    hVU).symm with he
  set φ := TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU with hφ
  rw [tateProfiniteTransition_eq, deflation_apply_zero, deflationTateZero_eq,
    profiniteLayerTateZeroIso,
    profiniteLayerTateZeroIso, Iso.trans_inv, Iso.trans_hom]
  slice_lhs 2 3 => rw [Iso.inv_hom_id]
  rw [Category.id_comp]
  slice_lhs 3 5 => rw [tateCohomologyIsoOfCompatiblePair_zero_conj e φ]
  rw [Iso.inv_comp_eq]
  refine ModuleCat.hom_ext ?_
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  -- Both composites act on the class of `x` by transporting a representative; the
  -- two `A^G`-representatives coincide as elements of `A^G = invariants A.ρ`.
  have hcoef : invariantsOfInvariantsEquiv A (U : Subgroup G)
        (compatibleInvariantsMap e φ (invariantsInclToFixed B P x))
      = invariantsOfInvariantsEquiv A (V : Subgroup G) x := by
    apply Subtype.ext
    rw [invariantsOfInvariantsEquiv_apply_coe, invariantsOfInvariantsEquiv_apply_coe]
    rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearEquiv.toModuleIso_hom, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]
  rw [layerTateZeroQuotEquiv_mk, layerTateZeroQuotEquiv_mk, tateZeroTransition_mk, hcoef]

end ClassFieldTheory
