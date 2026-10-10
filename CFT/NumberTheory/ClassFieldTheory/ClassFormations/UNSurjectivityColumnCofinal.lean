/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryCone

public import Mathlib.CategoryTheory.Limits.Final

/-!
# Part 9: the cofinality bridge for the faithful `\UN` `δⁿ` boundary cone

Task `class-formations-2-flexfamily-hyp-3-3-3` (deliverable 2 of the parent
`class-formations-2-flexfamily-hyp-3-3`, blueprint `\label{cf:tate-les-lc}`(i),
proof at blueprint.tex ~7440–7470).  This is the blueprint-faithful, `\UN`-based
replacement for `SurjectivityColumnCofinal.lean`, which was built on the OBSOLETE
whole-group `normImage` column and `LevelCompactSurjHyp`.

The faithful `δⁿ` boundary cone `unSurjColumnδCone` is a `Cone` over the
**restricted** flexibility diagram
`(unNormImageSurjProperty A A'' j).ι ⋙ (unResidualFamily …).flexibilityDiagram (n+1)`,
i.e. over the full subcategory of `OpenNormalSubgroup G` cut out by
`UNNormImageSurjAt A A'' j U` (the layers where the faithful surjectivity column is
short exact and `unSurjColumnδ` is defined).  Its `limit.lift` therefore only
lands in the limit over that subsystem.  But the target of the boundary map is the
**full** flexibility limit `(unResidualFamily …).flexibilityLimit (n+1)`, the limit
over ALL open normal subgroups.

The bridge is cofinality: the inclusion `(unNormImageSurjProperty A A'' j).ι` is
`CategoryTheory.Functor.Initial` (so it *preserves limits*), because the
`UNNormImageSurjAt` subsystem is cofinal (downward) in `OpenNormalSubgroup G` —
this is exactly `UNSurjHyp A A'' j` via `exists_cofinal_unNormImageSurj`, and the
poset is cofiltered (has binary meets), so each comma category
`CostructuredArrow ι U` is nonempty and zigzag-connected.

This module provides:

* `unNormImageSurjProperty_ι_initial` — `(unNormImageSurjProperty A A'' j).ι` is
  `Functor.Initial`, carrying `UNSurjHyp A A'' j` as an explicit hypothesis (not
  derivable — see `cf:tate-les-lc-surj`);
* `unFlexibilityLimitRestrictedIso` — the induced limit isomorphism
  `limit (ι ⋙ F.flexibilityDiagram m hm) ≅ F.flexibilityLimit m hm` for any
  `UNFlexibleFamily F` and `m ≤ -1`; and
* `unFlexibilityLimitRestrictedIso_hom_π` — the leg-wise compatibility recovering
  the restricted projection, used to land `limit.lift unSurjColumnδCone` in the
  full faithful `flexibilityLimit A' (n+1)`.

## Reuse

`CategoryTheory.Functor.Initial`, `CategoryTheory.Functor.Initial.limitIso`
(Mathlib `CategoryTheory/Limits/Final.lean`), `exists_cofinal_unNormImageSurj`
(`UNSurjectivityColumn.lean`), `unNormImageSurjProperty`,
`UNFlexibleFamily.flexibilityDiagram`/`flexibilityLimit`/`flexibilityLimitπ`,
`CategoryTheory.zigzag_isConnected`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The `UNNormImageSurjAt` subcategory is cofinal (initial for limits).**
`(unNormImageSurjProperty A A'' j).ι : (…).FullSubcategory ⥤ OpenNormalSubgroup G`
is `CategoryTheory.Functor.Initial` — so precomposition by it preserves limits.
The explicit hypothesis `UNSurjHyp A A'' j` supplies the cofinal system
(`exists_cofinal_unNormImageSurj`); it is genuinely needed (`cf:tate-les-lc-surj`)
and is neither strengthened nor dropped.  Faithful analogue of
`normImageSurjProperty_ι_initial`.

For each `U`, `CostructuredArrow ι U` (pairs `(V, V ≤ U)` with
`UNNormImageSurjAt … V`) is nonempty (cofinality gives `V ∈ S` with `V ≤ U`) and
zigzag-connected: any two such `V₁, V₂` have a common lower bound `W ∈ S` (below
`V₁ ⊓ V₂`, using that `OpenNormalSubgroup G` has binary meets), giving the zigzag
`V₁ ← W → V₂`. -/
-- blueprint.tex cf:tate-les-lc-surj
-- (cofinal `\UN`-surjectivity ⇒ cofinal `UNNormImageSurjAt` index)
theorem unNormImageSurjProperty_ι_initial (A A'' : Rep k G) (j : A ⟶ A'')
    (h : UNSurjHyp A A'' j) :
    (unNormImageSurjProperty A A'' j).ι.Initial := by
  obtain ⟨S, hcof, hsurj⟩ := exists_cofinal_unNormImageSurj A A'' j h
  set P := unNormImageSurjProperty A A'' j with hP
  refine ⟨fun U => ?_⟩
  obtain ⟨V₀, hV₀S, hV₀le⟩ := hcof U
  let objOf : ∀ {V : OpenNormalSubgroup G}, V ∈ S → V ≤ U →
      CostructuredArrow P.ι U := fun {V} hVS hVle =>
    CostructuredArrow.mk (Y := ⟨V, hsurj V hVS⟩)
      (homOfLE hVle : P.ι.obj (⟨V, hsurj V hVS⟩ : P.FullSubcategory) ⟶ U)
  have : Nonempty (CostructuredArrow P.ι U) := ⟨objOf hV₀S hV₀le⟩
  refine zigzag_isConnected (fun a b => ?_)
  have hale : a.left.obj ≤ U := leOfHom a.hom
  have hble : b.left.obj ≤ U := leOfHom b.hom
  obtain ⟨W, hWS, hWle⟩ := hcof (a.left.obj ⊓ b.left.obj)
  have hWa : W ≤ a.left.obj := hWle.trans inf_le_left
  have hWb : W ≤ b.left.obj := hWle.trans inf_le_right
  let c : CostructuredArrow P.ι U := objOf hWS (hWa.trans hale)
  have fca : c ⟶ a :=
    CostructuredArrow.homMk
      (InducedCategory.homMk (homOfLE (show c.left.obj ≤ a.left.obj from hWa)))
      (Subsingleton.elim _ _)
  have fcb : c ⟶ b :=
    CostructuredArrow.homMk
      (InducedCategory.homMk (homOfLE (show c.left.obj ≤ b.left.obj from hWb)))
      (Subsingleton.elim _ _)
  exact (Zigzag.of_inv fca).trans (Zigzag.of_hom fcb)

variable {A : Rep k G}

/-- **The cofinality limit isomorphism** for a `UNFlexibleFamily F` and `m ≤ -1`:
the limit of the flexibility diagram restricted to the cofinal `UNNormImageSurjAt`
subcategory agrees with the full flexibility limit
`F.flexibilityLimit m hm = limit (F.flexibilityDiagram m hm)`.  Induced by
`Functor.Initial.limitIso` from `unNormImageSurjProperty_ι_initial`.  Faithful
analogue of `flexibilityLimitRestrictedIso`. -/
-- blueprint.tex cf:tate-les-lc(i) (cofinal identification of restricted and full limits)
@[implicit_reducible]
noncomputable def unFlexibilityLimitRestrictedIso {B : Rep k G} (A'' : Rep k G) (j : A ⟶ A'')
    (h : UNSurjHyp A A'' j) (F : UNFlexibleFamily B) (m : ℤ) (hm : m ≤ -1) :
    limit ((unNormImageSurjProperty A A'' j).ι ⋙ F.flexibilityDiagram m hm)
      ≅ F.flexibilityLimit m hm :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  Functor.Initial.limitIso _ (F.flexibilityDiagram m hm)

omit [TotallyDisconnectedSpace G] in
/-- **Leg-wise compatibility of the cofinality iso.**  Composing
`unFlexibilityLimitRestrictedIso` with the full flexibility projection at `U.obj`
recovers the restricted limit projection at `U`.  This is the identity turning
`limit.lift unSurjColumnδCone` (a map into the *restricted* limit) into a morphism
into the *full* faithful `flexibilityLimit A' (n+1)`.  Faithful analogue of
`flexibilityLimitRestrictedIso_hom_π`. -/
-- blueprint.tex cf:tate-les-lc(i) (the cofinality bridge, leg-wise)
theorem unFlexibilityLimitRestrictedIso_hom_π {B : Rep k G} (A'' : Rep k G) (j : A ⟶ A'')
    (h : UNSurjHyp A A'' j) (F : UNFlexibleFamily B) (m : ℤ) (hm : m ≤ -1)
    (U : (unNormImageSurjProperty A A'' j).FullSubcategory) :
    (unFlexibilityLimitRestrictedIso A'' j h F m hm).hom
        ≫ F.flexibilityLimitπ m hm U.obj
      = limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ F.flexibilityDiagram m hm) U := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  have hpre : (unFlexibilityLimitRestrictedIso A'' j h F m hm).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ F.flexibilityDiagram m hm) U
      = F.flexibilityLimitπ m hm U.obj := by
    rw [unFlexibilityLimitRestrictedIso, Functor.Initial.limitIso_inv]
    exact limit.pre_π (F.flexibilityDiagram m hm) (unNormImageSurjProperty A A'' j).ι U
  exact (Iso.eq_inv_comp _).mp hpre.symm

end ClassFieldTheory
