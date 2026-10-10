/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictionLayerCoeff


/-!
# `FormationModule` restricts to an open subgroup: `formationModule_res`

Given a `FormationModule C` for the profinite group `G` and an **open subgroup**
`U : OpenSubgroup G`, produce a

    FormationModule (Rep.res (U : Subgroup G).subtype C)

over the (profinite, since `U` is open hence closed hence `↥U` compact) group
`↥(U : Subgroup G)`.  This is the standard fact that a **class formation restricts
to every open subgroup** (Serre, *Local Fields*; blueprint `cf:axioms`).

This is the assembly step, mirroring `formationModule_fixed`
(`CFT/ClassFormations/FiniteLayerDeflation.lean`, the quotient-side deflation
assembly).  Where deflation transports the five `cf:axioms` fields across the
deflation layer-identification isos, the restriction assembly transports them
across the restriction layer-identification isos landed in the substrate files:

* `resLayerQuotEquiv` — layer-group `MulEquiv`
  (`CFT/ClassFormations/RestrictionLayerSubstrate.lean`);
* `resLayerIndex_eq` — index equality (same file);
* `resLayerCoeffIso` — coefficient iso
  (`CFT/ClassFormations/RestrictionLayerCoeff.lean`);
* `resLayerCohH1Iso` / `resLayerCohH2Iso` — H¹/H² cohomology isos (same file);
* `resLayerCohH2Iso_naturality_inf` / `_res` — inflation / restriction naturality
  squares (same file).

For an open subgroup `U' ≤ ↥U` the push-forward `resOpen U U' ≤ G` is the
`fixedPreimage` analog; the finite layer quotients `U'/V'` are isomorphic as groups
to the pushed-forward ambient layers `(resOpen U')/(resOpen V')`, so the restriction
isos transport `fm`'s fields at `resOpen U', resOpen V'` exactly onto the fields at
`U', V'`.

## Main result

* `ClassFieldTheory.formationModule_res` — the restricted formation module
  `FormationModule (Rep.res (U : Subgroup G).subtype C)`.

Cites blueprint `cf:axioms` (a class formation restricts to open subgroups;
Serre, *Local Fields*).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

open ContinuousCohomology (inflationMap)

universe u

section FormationModuleRes

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Cast lemma: applying an index-transported `AddEquiv` equals transporting the
applied value. -/
private theorem cyclicTarget_addEquiv_cast_res {A : Type*} [AddCommGroup A] {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (E : A ≃+ cyclicTarget m₁) (y : A) :
    (hm ▸ E) y = hm ▸ E y := by subst hm; rfl

/-- Cast lemma: transporting a cyclic-target element along an index equality does
not change its underlying `ℚ/ℤ`-value. -/
private theorem coe_cyclicTarget_cast_res {m n : ℕ} (h : m = n) (z : cyclicTarget m) :
    ((h ▸ z : cyclicTarget n) : QModZ) = (z : QModZ) := by subst h; rfl

/-- **`inv` field** of the restricted formation module: the invariant isomorphism
`Ĥ²(U'/V', (res_U C)^{V'}) ≃ (1/[U':V'])ℤ/ℤ`, transported from
`fm.inv (resOpen U') (resOpen V')` across the H² restriction iso and the index
equality. -/
-- blueprint.tex cf:axioms — restricted invariant isomorphism
noncomputable def formationModuleResInv (U : OpenSubgroup G)
    {C : Rep k G} (fm : FormationModule C)
    (U' V' : OpenSubgroup ↥(U : Subgroup G)) (hV'U' : V' ≤ U')
    [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal] :
    layerCohH2 (Rep.res (U : Subgroup G).subtype C) U' V' hV'U'
      ≃+ cyclicTarget (layerIndex U' V') := by
  have e := (resLayerCohH2Iso U U' V' C hV'U').toLinearEquiv
  exact (resLayerIndex_eq U U' V') ▸
    (e.toAddEquiv.trans
      (fm.inv (resOpen U U') (resOpen U V') (resOpen_mono U U' V' hV'U')))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`index_ne_zero` field**: each layer `[U':V']` is finite (nonzero), via the
index equality and `fm.index_ne_zero (resOpen U') (resOpen V')`. -/
theorem formationModuleResIndexNeZero (U : OpenSubgroup G)
    {C : Rep k G} (fm : FormationModule C)
    (U' V' : OpenSubgroup ↥(U : Subgroup G)) (hV'U' : V' ≤ U') :
    layerIndex U' V' ≠ 0 :=
  (resLayerIndex_eq U U' V') ▸
    fm.index_ne_zero (resOpen U U') (resOpen U V') (resOpen_mono U U' V' hV'U')

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`h1_trivial` field** (axiom (I)): `Ĥ¹(U'/V', (res_U C)^{V'}) = 0`, transported
from `fm.h1_trivial (resOpen U') (resOpen V')` across the H¹ restriction iso. -/
theorem formationModuleResH1Trivial (U : OpenSubgroup G)
    {C : Rep k G} (fm : FormationModule C)
    (U' V' : OpenSubgroup ↥(U : Subgroup G)) (hV'U' : V' ≤ U')
    [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal] :
    IsZero (layerCohH1 (Rep.res (U : Subgroup G).subtype C) U' V' hV'U') :=
  (fm.h1_trivial (resOpen U U') (resOpen U V') (resOpen_mono U U' V' hV'U')).of_iso
    (resLayerCohH1Iso U U' V' C hV'U')

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Elementwise form of `formationModuleResInv`: strip the `resLayerIndex_eq`
cast off, exposing `fm.inv (resOpen U') (resOpen V')` post-composed with the H²
restriction iso. -/
theorem formationModuleResInv_apply (U : OpenSubgroup G)
    {C : Rep k G} (fm : FormationModule C)
    (U' V' : OpenSubgroup ↥(U : Subgroup G)) (hV'U' : V' ≤ U')
    [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal]
    (x : layerCohH2 (Rep.res (U : Subgroup G).subtype C) U' V' hV'U') :
    formationModuleResInv U fm U' V' hV'U' x
      = resLayerIndex_eq U U' V' ▸
          fm.inv (resOpen U U') (resOpen U V') (resOpen_mono U U' V' hV'U')
            ((resLayerCohH2Iso U U' V' C hV'U').toLinearEquiv.toAddEquiv x) := by
  rw [formationModuleResInv, cyclicTarget_addEquiv_cast_res]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`inf_square` field** (axiom (II), inflation square) of the restricted
formation module.  Diagram-chase transport of
`fm.inf_square (resOpen U') (resOpen V') (resOpen W')` across the restriction H²
iso, using its inflation naturality (`resLayerCohH2Iso_naturality_inf`) and the
index-equality matching of the cyclic-inclusion maps. -/
-- blueprint.tex cf:axioms (restricted axiom (II) inflation square)
theorem formationModuleResInfSquare (U : OpenSubgroup G)
    {C : Rep k G} (fm : FormationModule C)
    (U' V' W' : OpenSubgroup ↥(U : Subgroup G)) (hW'V' : W' ≤ V') (hV'U' : V' ≤ U')
    [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal]
    [(W'.toSubgroup.subgroupOf U'.toSubgroup).Normal]
    (x : layerCohH2 (Rep.res (U : Subgroup G).subtype C) U' V' hV'U') :
    formationModuleResInv U fm U' W' (hW'V'.trans hV'U')
        ((layerInf (Rep.res (U : Subgroup G).subtype C) U' V' W' hW'V' hV'U').hom x)
      = cyclicIncl (layerIndex_dvd_inf hW'V' hV'U')
          (formationModuleResIndexNeZero U fm U' W' (hW'V'.trans hV'U'))
          (formationModuleResInv U fm U' V' hV'U' x) := by
  -- `W'` is normal in `U'` and `W' ≤ V' ≤ U'`, so `W'` is normal in `V'`
  -- (a subgroup normal in the ambient is normal in any intermediate subgroup).
  -- This instance is required by `resLayerCohH2Iso_naturality_inf` (it is not part
  -- of the axiom-(II) inflation-square field, so it is derived here).
  have hWV'norm : (W'.toSubgroup.subgroupOf V'.toSubgroup).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer (OpenSubgroup.toSubgroup_le.mpr hW'V')]
    refine le_trans (OpenSubgroup.toSubgroup_le.mpr hV'U') ?_
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer
      (OpenSubgroup.toSubgroup_le.mpr (hW'V'.trans hV'U'))).mp inferInstance
  -- Element form of the restriction-inflation naturality square: the H²
  -- restriction iso intertwines `layerInf` upstairs on `↥U` (for `res_U C`) with
  -- `layerInf` downstairs on `G` (for `C`) at the pushed-forward subgroups.
  have nat := resLayerCohH2Iso_naturality_inf U U' V' W' C hW'V' hV'U'
  have natx := congrArg (fun m => m x) nat
  simp only [ModuleCat.comp_apply] at natx
  have hbridge :
      (resLayerCohH2Iso U U' W' C (hW'V'.trans hV'U')).hom
          ((layerInf (Rep.res (U : Subgroup G).subtype C) U' V' W' hW'V' hV'U').hom x)
        = (layerInf C (resOpen U U') (resOpen U V') (resOpen U W')
            (resOpen_mono U V' W' hW'V') (resOpen_mono U U' V' hV'U')).hom
            ((resLayerCohH2Iso U U' V' C hV'U').hom x) :=
    natx
  -- The axiom-(II) inflation square downstairs on `G` (`fm.inf_square`), evaluated
  -- at `iso_V x`.
  have infsq := fm.inf_square (resOpen U U') (resOpen U V') (resOpen U W')
      (resOpen_mono U V' W' hW'V') (resOpen_mono U U' V' hV'U')
      ((resLayerCohH2Iso U U' V' C hV'U').hom x)
  -- Reduce to equality of underlying `ℚ/ℤ`-values.
  apply Subtype.ext
  simp only [formationModuleResInv_apply,
    coe_cyclicTarget_cast_res, cyclicIncl, AddSubgroup.coe_inclusion]
  change ((fm.inv (resOpen U U') (resOpen U W')
        (resOpen_mono U U' W' (hW'V'.trans hV'U'))
        ((resLayerCohH2Iso U U' W' C (hW'V'.trans hV'U')).hom
          ((layerInf (Rep.res (U : Subgroup G).subtype C) U' V' W' hW'V' hV'U').hom x)))
        : QModZ)
      = ((fm.inv (resOpen U U') (resOpen U V') (resOpen_mono U U' V' hV'U')
          ((resLayerCohH2Iso U U' V' C hV'U').hom x)) : QModZ)
  rw [hbridge, infsq]
  simp only [cyclicIncl, AddSubgroup.coe_inclusion]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`res_square` field** (axiom (II), restriction square) of the restricted
formation module.  Diagram-chase transport of
`fm.res_square (resOpen U') (resOpen V') (resOpen W')` across the restriction H²
iso, using its restriction naturality (`resLayerCohH2Iso_naturality_res`) and the
index-equality matching of the cyclic-multiplication maps. -/
-- blueprint.tex cf:axioms (restricted axiom (II) restriction square)
theorem formationModuleResResSquare (U : OpenSubgroup G)
    {C : Rep k G} (fm : FormationModule C)
    (U' V' W' : OpenSubgroup ↥(U : Subgroup G)) (hW'V' : W' ≤ V') (hV'U' : V' ≤ U')
    [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal]
    [(W'.toSubgroup.subgroupOf U'.toSubgroup).Normal]
    [(W'.toSubgroup.subgroupOf V'.toSubgroup).Normal]
    (x : layerCohH2 (Rep.res (U : Subgroup G).subtype C) U' W' (hW'V'.trans hV'U')) :
    formationModuleResInv U fm V' W' hW'V'
        ((layerRes (Rep.res (U : Subgroup G).subtype C) U' V' W' hW'V' hV'U').hom x)
      = cyclicMul (layerIndex U' V') (layerIndex V' W')
          (formationModuleResIndexNeZero U fm U' V' hV'U')
          (formationModuleResIndexNeZero U fm V' W' hW'V')
          (layerIndex_mul hW'V' hV'U' ▸
            formationModuleResInv U fm U' W' (hW'V'.trans hV'U') x) := by
  -- naturality of the H² restriction iso along restriction, evaluated at `x`
  have key : (resLayerCohH2Iso U V' W' C hW'V').toLinearEquiv.toAddEquiv
        ((layerRes (Rep.res (U : Subgroup G).subtype C) U' V' W' hW'V' hV'U').hom x)
      = (layerRes C (resOpen U U') (resOpen U V') (resOpen U W')
            (resOpen_mono U V' W' hW'V') (resOpen_mono U U' V' hV'U')).hom
          ((resLayerCohH2Iso U U' W' C (hW'V'.trans hV'U')).toLinearEquiv.toAddEquiv x) := by
    have hnat := resLayerCohH2Iso_naturality_res U U' V' W' C hW'V' hV'U'
    have happ := congrArg (fun f => f x) hnat
    simp only [ModuleCat.comp_apply] at happ
    exact happ
  simp only [formationModuleResInv_apply]
  rw [key, fm.res_square (resOpen U U') (resOpen U V') (resOpen U W')
    (resOpen_mono U V' W' hW'V') (resOpen_mono U U' V' hV'U')]
  apply Subtype.ext
  simp only [coe_cyclicTarget_cast_res, coe_cyclicMul]
  rw [resLayerIndex_eq U U' V']

/-- **The restricted formation module** `FormationModule (Rep.res U.subtype C)`
over the profinite open subgroup `↥U`: assemble the five `cf:axioms` fields from
the restriction transports above.  This is the standard fact that a class
formation restricts to every open subgroup. -/
-- blueprint.tex cf:axioms — a class formation restricts to every open subgroup
noncomputable def formationModule_res (U : OpenSubgroup G)
    {C : Rep k G} (fm : FormationModule C) :
    FormationModule (Rep.res (U : Subgroup G).subtype C) where
  inv := formationModuleResInv U fm
  index_ne_zero := formationModuleResIndexNeZero U fm
  h1_trivial := formationModuleResH1Trivial U fm
  inf_square := formationModuleResInfSquare U fm
  res_square := formationModuleResResSquare U fm

end FormationModuleRes

end ClassFieldTheory
