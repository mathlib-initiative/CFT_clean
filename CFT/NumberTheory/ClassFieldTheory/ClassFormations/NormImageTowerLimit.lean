/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageHomologyFibreSystem


/-!
# Part 9: `UN_U A = varprojlim_V N_{U/V} A^V` at the coefficient level

This module builds, for a fixed `U : OpenNormalSubgroup G`, the cofiltered tower
diagram of `G ⧸ U`-representations

  `normImageTowerDiagram U : {V // V ≤ U} ⥤ Rep k (G ⧸ U.toSubgroup)`
    obj V := layerNormImageRep V.2 = N_{U/V} A^V
    map f := layerNormImageTowerIncl (leOfHom f) W.2

(the norm-image tower `N_{U/V} A^V ↪ N_{U/W} A^W` for `V ≤ W ≤ U`), and exhibits
the per-layer universal-norm carrier `layerUniversalNormsRep A U = UN_U A` as the
categorical **limit** of this diagram, with cone legs
`layerUniversalNormsToNormImage V.2`.  This is the `⋂_V = varprojlim_V`
identification of `\label{cf:universal-norms-lc}` at the coefficient-module level:
`UN_U A = ⋂_V N_{U/V} A^V` (`mem_layerUniversalNorms`) and limits in `Rep k H`
are computed on underlying modules.  Foundational — no compactness or
level-compactness enters here.

## Contents

* `normImageTowerDiagram U : normImageHomIndex U ⥤ Rep k (G ⧸ U.toSubgroup)` —
  the coefficient tower diagram (mirror of `normImageHomologyDiagram` one level
  below homology).
* `layerNormImageTowerIncl_comp_subtype`,
  `layerUniversalNormsToNormImage_comp_subtype` — the inclusions compose with the
  ambient `A^U`-inclusions to the direct inclusions (all underlain by
  `Submodule.inclusion`).
* `normImageTowerCone U` — the cone over `normImageTowerDiagram U` with apex
  `layerUniversalNormsRep A U` and legs `layerUniversalNormsToNormImage V.2`.
* `normImageTowerConeIsLimit U` — the `IsLimit` witness: `UN_U A` is the limit of
  the norm-image tower.

## Reuse

`layerNormImageRep`, `layerNormImageSubtype`, `layerNormImageTowerIncl`,
`layerUniversalNormsRep`, `layerUniversalNormsSubtype`,
`layerUniversalNormsToNormImage` and the identity/composition laws
`layerNormImageTowerIncl_self`/`_comp`,
`layerUniversalNormsToNormImage_comp_towerIncl`;
`mem_layerUniversalNorms`; `Set.Iic` cofiltered structure and its `OrderTop`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- The top element `U` of the cofiltered index `{V // V ≤ U}`, used as the
cofinal top leg from which the limit lift is defined. -/
-- blueprint.tex cf:universal-norms-lc (top element of the varprojlim index)
abbrev topIdx (U : OpenNormalSubgroup G) : normImageHomIndex U := ⟨U, le_refl U⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The top element's `Subgroup`-level `≤ U` witness (`topIdx U = U`), used to feed
`layerNormImageSubtype` / `layerNormImageTowerIncl_comp_subtype` at the top leg. -/
theorem topIdx_le_subgroup (U : OpenNormalSubgroup G) :
    ((topIdx U : OpenNormalSubgroup G) : Subgroup G) ≤ (U : Subgroup G) := le_rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Every index element `V` is `≤` the top `topIdx U = U`. -/
theorem le_topIdx {U : OpenNormalSubgroup G} (V : normImageHomIndex U) : V ≤ topIdx U :=
  V.property

/-! ## Composition of the inclusions with the ambient `A^U`-inclusion -/

/-- The tower inclusion `N_{U/W} A^W ↪ N_{U/V} A^V` followed by the ambient
inclusion `N_{U/V} A^V ↪ A^U` is the direct ambient inclusion
`N_{U/W} A^W ↪ A^U`.  All three morphisms are underlain by `Submodule.inclusion`,
which compose definitionally. -/
-- blueprint.tex cf:flexibility (norm-image tower inclusion ∘ ambient inclusion, i ≤ -2)
theorem layerNormImageTowerIncl_comp_subtype {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    layerNormImageTowerIncl (A := A) hWV hVU ≫ layerNormImageSubtype (A := A) hVU
      = layerNormImageSubtype (A := A) (hWV.trans hVU) :=
  Rep.hom_ext (by ext x; rfl)

/-- The limit-carrier inclusion `UN_U A ↪ N_{U/V} A^V` followed by the ambient
inclusion `N_{U/V} A^V ↪ A^U` is the direct inclusion `UN_U A ↪ A^U`
(`layerUniversalNormsSubtype`). -/
-- blueprint.tex cf:universal-norms-lc (`UN_U A ↪ N_{U/V} A^V ↪ A^U`)
theorem layerUniversalNormsToNormImage_comp_subtype {V U : OpenNormalSubgroup G}
    (hVU : V ≤ U) :
    layerUniversalNormsToNormImage (A := A) hVU ≫ layerNormImageSubtype (A := A) hVU
      = layerUniversalNormsSubtype A U :=
  Rep.hom_ext (by ext x; rfl)

/-! ## The coefficient tower diagram -/

/-- The **coefficient norm-image tower diagram**
`F : {V // V ≤ U} ⥤ Rep k (G ⧸ U)`, `V ↦ layerNormImageRep V.2 = N_{U/V} A^V`,
and a morphism `V ⟶ W` (`V ≤ W`) to the tower inclusion
`layerNormImageTowerIncl (leOfHom f) W.2 : N_{U/V} A^V ↪ N_{U/W} A^W`.
Functoriality is the identity/composition laws
`layerNormImageTowerIncl_self`/`_comp`, exactly as `normImageHomologyDiagram`
one level below homology.  The diagram needs no compactness hypotheses. -/
-- blueprint.tex cf:universal-norms-lc (coefficient varprojlim tower)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- `@[implicit_reducible]`: a transparent wrapper — a `Functor` literal whose `obj`/`map` are
-- known terms (`layerNormImageRep`, `layerNormImageTowerIncl`) and whose laws are Prop fields.
@[implicit_reducible]
noncomputable def normImageTowerDiagram (U : OpenNormalSubgroup G) :
    normImageHomIndex U ⥤ Rep k (G ⧸ U.toSubgroup) where
  obj V := layerNormImageRep (A := A) V.property
  map {_ W} f := layerNormImageTowerIncl (A := A) (leOfHom f) W.property
  map_id V := layerNormImageTowerIncl_self (A := A) V.property
  map_comp {_ _ V₃} f g :=
    (layerNormImageTowerIncl_comp (A := A) (leOfHom f) (leOfHom g) V₃.property).symm

/-- Definitional unfolding of the tower diagram's transition map (a `rfl`-lemma,
to rewrite `F.map f` without unfolding the whole functor). -/
-- blueprint.tex cf:universal-norms-lc (coefficient varprojlim tower)
theorem normImageTowerDiagram_map (U : OpenNormalSubgroup G)
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    (normImageTowerDiagram (A := A) U).map f
      = layerNormImageTowerIncl (A := A) (leOfHom f) W.property :=
  rfl

/-! ## The universal-norms cone -/

/-- The **cone over the coefficient norm-image tower diagram from the
universal-norms carrier** (`\label{cf:universal-norms-lc}`).  Apex
`layerUniversalNormsRep A U = UN_U A`, leg at `V ≤ U` the inclusion
`layerUniversalNormsToNormImage V.2 : UN_U A ↪ N_{U/V} A^V`.  Cone naturality is
the compatibility square `layerUniversalNormsToNormImage_comp_towerIncl`. -/
-- blueprint.tex cf:universal-norms-lc (`UN_U A = varprojlim_V N_{U/V} A^V`)
noncomputable def normImageTowerCone (U : OpenNormalSubgroup G) :
    Limits.Cone (normImageTowerDiagram (A := A) U) where
  pt := layerUniversalNormsRep A U
  π :=
    { app := fun V => layerUniversalNormsToNormImage (A := A) V.property
      naturality := fun V W f => by
        refine (Category.id_comp _).trans ?_
        exact (layerUniversalNormsToNormImage_comp_towerIncl (A := A) (leOfHom f) W.property).symm }

/-! ## `UN_U A` is the limit -/

/-- **`UN_U A = layerUniversalNormsRep A U` is the categorical limit of the
coefficient norm-image tower** (`\label{cf:universal-norms-lc}`; the
`⋂_V = varprojlim_V` identification at the coefficient-module level).

The apex is `UN_U A` and the legs are the inclusions `UN_U A ↪ N_{U/V} A^V`.
Given any cone `s` over the tower, its top leg `s.π.app ⊤` composed with the
ambient inclusion `N_{U/U} A^U ↪ A^U` gives a `G ⧸ U`-morphism
`w : s.pt ⟶ A^U`; cofilteredness (every `V ≤ ⊤ = U`) forces
`w = s.π.app V ≫ (N_{U/V} A^V ↪ A^U)` for every `V`, so `w x ∈ N_{U/V} A^V` for
all `V`, i.e. `w x ∈ ⋂_V N_{U/V} A^V = UN_U A` (`mem_layerUniversalNorms`).  The
lift `s.pt ⟶ UN_U A` is `w` corestricted to `UN_U A`, and its universal
properties (`fac`, `uniq`) hold because the ambient inclusions are mono. -/
-- blueprint.tex cf:universal-norms-lc (`UN_U A = varprojlim_V N_{U/V} A^V`)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
noncomputable def normImageTowerConeIsLimit (U : OpenNormalSubgroup G) :
    Limits.IsLimit (normImageTowerCone (A := A) U) where
  lift s :=
    -- `w := s.π.app (topIdx U) ≫ (N_{U/U} A^U ↪ A^U)`, then corestrict to `UN_U A`.
    let w : s.pt ⟶ Rep.quotientToInvariants A U.toSubgroup :=
      s.π.app (topIdx U) ≫ layerNormImageSubtype (A := A) (topIdx_le_subgroup U)
    -- Underlying value of `w` at `x` equals the ambient value of every leg `s.π.app V x`,
    -- hence lands in `N_{U/V} A^V` for all `V`, i.e. in `UN_U A = ⋂_V N_{U/V}`.
    have hmem : ∀ x, w.hom x ∈ layerUniversalNorms A U := by
      intro x
      rw [mem_layerUniversalNorms]
      intro V
      have hval := congrArg
        (fun t : s.pt ⟶ (normImageTowerDiagram (A := A) U).obj (topIdx U) => (t.hom x).val)
        (s.w (homOfLE (le_topIdx V)))
      have hwv : w.hom x = ((s.π.app V).hom x).val := hval.symm
      rw [hwv]
      exact ((s.π.app V).hom x).property
    Rep.ofHom
      { toLinearMap := LinearMap.codRestrict (layerUniversalNorms A U) w.hom.toLinearMap hmem
        isIntertwining' := fun g => by
          refine LinearMap.ext (fun x => Subtype.ext ?_)
          exact (Rep.hom_comm_apply w g x :
            w.hom ((s.pt.ρ) g x) = (Rep.quotientToInvariants A U.toSubgroup).ρ g (w.hom x)) }
  fac s V := by
    refine Rep.hom_ext ?_
    ext x
    apply Subtype.ext
    exact (congrArg
      (fun t : s.pt ⟶ (normImageTowerDiagram (A := A) U).obj (topIdx U) => (t.hom x).val)
      (s.w (homOfLE (le_topIdx V)))).symm
  uniq s m hm := by
    refine Rep.hom_ext ?_
    ext x
    apply Subtype.ext
    have hval := congrArg
      (fun t : s.pt ⟶ (normImageTowerDiagram (A := A) U).obj (topIdx U) => (t.hom x).val)
      (hm (topIdx U))
    exact hval

end ClassFieldTheory
