/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerTateZeroIso

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationNormBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.ModifiedHomologyZero

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneNaturality


/-!
# Part 9: general-`k` per-layer degree-`(-1)` Tate identification

Task `class-formations-5-3-3-1-1-1`.  This module supplies the degree-`(-1)`
column identification connecting the actual profinite finite-layer Tate object
used by `tateProfiniteDiagram` / `tateProfiniteTransition` with the concrete
quotient model `layerTateNegOne` of `UniversalNorms.lean` /
`UniversalNormLimits.lean`.

It is the degree-`(-1)` analogue of `profiniteLayerTateZeroIso` /
`profiniteLayerTateZeroIso_naturality` (`LayerTateZeroIso.lean`).  Unlike the
degree-`0` case — where `tateCohomologyZeroIso` presents `Θ⁰(G/U, A^U)` as
`(A^U)^{G/U} / N` and a genuine `invariantsOfInvariantsEquiv` transport is needed
to reach `A^G / N` — the degree-`(-1)` modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U)` already lands in
`{}_{N_{G/U}}(A^U) / I_{G/U}A^U = layerTateNegOne A U` *definitionally*: the norm
kernel `ContinuousCohomology.normKer (Rep.quotientToInvariants A U)` is
`LinearMap.ker (layerNorm A U)`
`= normKer A U` and the augmentation
`Coinvariants.ker (Rep.quotientToInvariants A U).ρ = augSub A U`.
So the identification is just (the inverse of) the modified-homology presentation.

## Nodes

* `profiniteLayerTateNegOneIso A U` — the per-layer degree-`(-1)` Tate
  identification `Θ⁻¹(G/U, A^U) ≅ {}_{N_{G/U}}A^U / I_{G/U}A^U = layerTateNegOne A U`.

* `profiniteLayerTateNegOneIso_naturality` — for `V ≤ U`, the degree-`(-1)`
  deflation transition `tateProfiniteTransition A hVU (-1)` corresponds, under
  `profiniteLayerTateNegOneIso`, to the concrete quotient transition
  `tateNegOneTransition`.

## Reuse

* `modifiedHomologyZeroIsoTateNegOne`, `deflationTateNegOne`, `coeffNormNormKer`
  (`ModifiedHomologyZero.lean` / `Deflation.lean`).
* `compatibleNormKerMap`, `tateCohomologyIsoOfCompatiblePair_negOne_conj`
  (`TateNegOneNaturality.lean`).
* `layerTateNegOne`, `normKer`, `augSub`, `normKerTransition`, `tateNegOneTransition`
  (`UniversalNorms.lean` / `UniversalNormLimits.lean`).
* `normEndo_quotOfQuot_coe` (`DeflationNormBridge.lean`).

-- blueprint.tex cf:flexibility (i = -1 A-side presentation)
-- blueprint.tex profinite-cohom:homology-rk
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G)

/-- **Per-layer degree-`(-1)` Tate identification** (general `k`) for
`cf:flexibility` / `profinite-cohom:homology-rk`: for each open normal `U ≤ G`,
the degree-`(-1)` Tate cohomology of the finite quotient `G/U` with coefficients
in the layer `A^U = Rep.quotientToInvariants A U` is
`{}_{N_{G/U}}(A^U) / I_{G/U}A^U = layerTateNegOne A U`.

It is (the inverse of) the modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U)` — whose source
`modifiedHomologyZero (Rep.quotientToInvariants A U)` is *definitionally* `layerTateNegOne A U`,
since `ContinuousCohomology.normKer (Rep.quotientToInvariants A U) = LinearMap.ker (layerNorm A U)`
`= normKer A U` and `Coinvariants.ker (Rep.quotientToInvariants A U).ρ = augSub A U`. -/
-- blueprint.tex cf:flexibility (i = -1 A-side presentation)
-- blueprint.tex profinite-cohom:homology-rk
-- `@[implicit_reducible]`: a transparent wrapper — an iso relabel, the `.symm` of Mathlib's
-- `modifiedHomologyZeroIsoTateNegOne`.
@[implicit_reducible]
noncomputable def profiniteLayerTateNegOneIso (U : OpenNormalSubgroup G) :
    (_root_.tateCohomologyFunctor (-1)).obj (Rep.quotientToInvariants A (U : Subgroup G)) ≅
      ModuleCat.of k (layerTateNegOne A U) :=
  (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A (U : Subgroup G))).symm

omit [TotallyDisconnectedSpace G] in
/-- `.inv` of `profiniteLayerTateNegOneIso` is (definitionally) the presentation
iso `modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U)`'s `.hom`. -/
theorem profiniteLayerTateNegOneIso_inv (U : OpenNormalSubgroup G) :
    (profiniteLayerTateNegOneIso A U).inv
      = (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A (U : Subgroup G))).hom := rfl

omit [TotallyDisconnectedSpace G] in
/-- `.hom` of `profiniteLayerTateNegOneIso` is (definitionally) the presentation
iso `modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U)`'s `.inv`. -/
theorem profiniteLayerTateNegOneIso_hom (U : OpenNormalSubgroup G) :
    (profiniteLayerTateNegOneIso A U).hom
      = (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A (U : Subgroup G))).inv := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Transition-map compatibility** (general `k`) for `cf:flexibility`: under
the per-layer isos `profiniteLayerTateNegOneIso`, the degree-`(-1)` deflation
transition `tateProfiniteTransition A hVU (-1)` corresponds to the concrete
quotient transition `tateNegOneTransition`.  The degree-`(-1)` analogue of
`profiniteLayerTateZeroIso_naturality`.

The composite unfolds through `deflationTateNegOne` (the coefficient norm on
norm kernels, `coeffNormNormKer`) and the third-isomorphism transport, whose
conjugation `tateCohomologyIsoOfCompatiblePair_negOne_conj` is a `Submodule.mapQ`
of `compatibleNormKerMap`.  On underlying vectors of `A` these compose to the
layer norm `N_{U/V} = layerNormTransition` (`normEndo_quotOfQuot_coe`, and
`infTransCoeffIso` is the identity on `A`-vectors), i.e. to `tateNegOneTransition`. -/
-- blueprint.tex cf:flexibility (i = -1 A-side presentation)
-- blueprint.tex profinite-cohom:homology-rk
theorem profiniteLayerTateNegOneIso_naturality {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (h : V ≤ U) :
    (profiniteLayerTateNegOneIso A V).inv
        ≫ tateProfiniteTransition A hVU (-1) (by norm_num : (-1 : ℤ) ≤ 0)
        ≫ (profiniteLayerTateNegOneIso A U).hom
      = ModuleCat.ofHom (tateNegOneTransition (A := A) h) := by
  set P := TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G) with hP
  set e := (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
      with he
  set φ := TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU with hφ
  -- Unfold through the API equations (no defeq ladder): the transition is
  -- `deflationTateNegOne ≫ transport`.
  rw [tateProfiniteTransition_eq, deflation_apply_negOne, profiniteLayerTateNegOneIso_inv,
    profiniteLayerTateNegOneIso_hom]
  -- Conjugated forms of the two atoms through the presentations
  -- `modifiedHomologyZeroIsoTateNegOne`: both are `Submodule.mapQ`s.
  have hD : (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A (V : Subgroup G))).hom
        ≫ deflationTateNegOne (Rep.quotientToInvariants A (V : Subgroup G)) P
      = ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffNormNormKer (Rep.quotientToInvariants A (V : Subgroup G)) P)
          (coeffNormNormKer_augmentation_le _ P))
        ≫ (modifiedHomologyZeroIsoTateNegOne
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G)) P)).hom := by
    have h := deflationTateNegOne_conj (Rep.quotientToInvariants A (V : Subgroup G)) P
    rw [← Category.assoc] at h
    exact (Iso.comp_inv_eq _).1 h
  simp only [Category.assoc]
  rw [reassoc_of% hD, tateCohomologyIsoOfCompatiblePair_negOne_conj e φ]
  -- Now: mapQ (coeffNormNormKer) ≫ mapQ (compatibleNormKerMap) = mapQ (normKerTransition h).
  -- The two coefficient norm-kernel maps compose to the norm-kernel transition
  -- `normKerTransition h` on underlying vectors of `A`.
  have hcoef : (compatibleNormKerMap e φ).comp (coeffNormNormKer
      (Rep.quotientToInvariants A (V : Subgroup G)) P) = normKerTransition (A := A) h := by
    ext x
    rw [LinearMap.comp_apply, compatibleNormKerMap_coe, normKerTransition_coe]
    -- Both sides are the underlying `A`-vector `∑_{σ ∈ U/V} σ·x`: `φ` is the identity on
    -- `A`-vectors, and `coeffNormNormKer` restricts `normEndo`, matched to
    -- `layerNormTransition` by `normEndo_quotOfQuot_coe`.
    rw [← normEndo_quotOfQuot_coe (A := A) h, hφ, infTransCoeffIso_hom_hom_apply_coe,
      coeffNormNormKer_coe]
  -- Fuse the two `mapQ`s (`Submodule.mapQ_comp`) and rewrite the fused map with `hcoef`.
  rw [← ModuleCat.ofHom_comp, ← Submodule.mapQ_comp, tateNegOneTransition]
  simp only [hcoef]

end ClassFieldTheory
