/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCorestrictionLimitReindex

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCorestrictionNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionColimit


/-!
# Part 7: assembling the profinite corestriction `tateProfiniteCor` (both regimes)

This module assembles the **final** profinite corestriction morphism

  `ContinuousCohomology.tateProfiniteCor A H i :
      tateProfinite (Rep.res H.subtype A) i ⟶ tateProfinite A i`

for an **open** subgroup `H ≤ G` of a profinite group `G` (blueprint
`\label{profinite-cohom:functor-limit}` clause (c), consumed by
`prop:profinite-cup-compat` (iii)/(iv)).  It has two branches, mirroring
`tateProfiniteMap` (`TateFunctor.lean`):

* `i > 0` (inflation-colimit regime): the map `tateProfiniteCorPos`
  (`CorestrictionColimit.lean`), `colim_{U ⊆ H} cor^{G/U}_{H/U}`;
* `i ≤ 0` (deflation-limit regime): the map `tateProfiniteCorNonpos` built here as
  the cofiltered limit of the per-layer Tate corestrictions
  `tateLayerCor A H U hUH i` (`TateCorestrictionLimit.lean`) over the cofinal
  sub-poset `{U ⊴ G : U ⊆ H}`.

## The `i ≤ 0` assembly

The G-side deflation-limit reindexing `isLimit_whisker_tateProfiniteDiagram`
(`TateCorestrictionLimitReindex.lean`) exhibits `tateProfinite A i` (`i ≤ 0`) as
the limit of the G-side deflation diagram **restricted** to `{U ⊆ H}`.  We build a
cone over that restricted diagram, with apex the H-side limit
`tateProfinite (Rep.res H.subtype A) i`, whose `U`-leg is

  `tateProfiniteπ (A↓H) i hi (H ∩ U)  ≫  tateLayerCor A H U hUH i`

(the H-side deflation-limit projection to the layer `Ĥⁱ(H/(H∩U), (A↓H)^{H∩U})`,
followed by the per-layer Tate corestriction `cor^{G/U}_{H/U}`).  Its cone
condition is exactly the **naturality of Tate corestriction with respect to
deflation** (`tateLayerCorNatTrans`, `profinite-cohom-18-5-2`) together with the
limit-cone compatibility `tateProfiniteπ_comp_transition`.  The corestriction is
then the universal `lift` into the G-side limit.

## Main definitions

* `ContinuousCohomology.corestrictionCone A H i hi` — the cone over the G-side
  restricted deflation diagram with apex `tateProfinite (A↓H) i`.
* `ContinuousCohomology.tateProfiniteCorNonpos A H hH i hi` — the corestriction
  in the deflation-limit regime (`i ≤ 0`).
* `ContinuousCohomology.tateProfiniteCor A H hH i` — the final corestriction,
  both regimes, via `if hi`.

## Reuse

`tateLayerCor` / `tateLayerCorNatTrans` (`TateCorestrictionLimit.lean`);
`subposetLE` / `isLimit_whisker_tateProfiniteDiagram` (`TateCorestrictionLimitReindex.lean`);
`restrictionONS` / `restrictionONS_mono` (`HSideColimit.lean`);
`tateProfiniteπ` / `tateProfiniteπ_comp_transition` / `tateProfinite_of_nonpos`
(`Tate.lean`); `tateProfiniteCorPos` (`CorestrictionColimit.lean`).  No deflation,
`cor`, or transition piece is redefined.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

section Assembly

-- Route P (p15-finite-refactor-6-4): hypothesis binder [Fintype (G ⧸ H)] -> [Finite (G ⧸ H)];
-- enumerations are supplied locally via Fintype.ofFinite (Route-P idiom).
variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [Finite (G ⧸ H)]
  [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]

/-- The `U`-leg of the corestriction cone (`i ≤ 0`): the H-side deflation-limit
projection to the layer `Ĥⁱ(H/(H∩U), (A↓H)^{H∩U})` (at `H ∩ U = restrictionONS H U`),
followed by the per-layer Tate corestriction `tateLayerCor A H U hUH i`
(`cor^{G/U}_{H/U}`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (leg `Ĥⁱ(H,A↓H) → Ĥⁱ(G/U, A^U)`)
-- `@[implicit_reducible]`: a transparent wrapper (the composite of two named maps), so consumers
-- may see through it at `.implicit` transparency (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def corestrictionπApp (i : ℤ) (hi : i ≤ 0)
    (W : (subposetLE H).FullSubcategory) :
    tateProfinite (Rep.res H.subtype A) i ⟶
      ((subposetLE H).ι ⋙ tateProfiniteDiagram A i hi).obj W :=
  haveI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
  tateProfiniteπ (Rep.res H.subtype A) i hi (restrictionONS H W.obj)
    ≫ tateLayerCor A H (W.obj : Subgroup G) W.property i

/-- **The corestriction cone** (`i ≤ 0`): a cone over the G-side deflation diagram
restricted to `{U ⊆ H}` (`(subposetLE H).ι ⋙ tateProfiniteDiagram A i hi`), with
apex the H-side profinite Tate limit `tateProfinite (A↓H) i`.  Its `U`-leg is
`corestrictionπApp` and its cone condition is the naturality of Tate corestriction
with respect to deflation (`tateLayerCorNatTrans`) plus the limit-cone
compatibility of the H-side projections (`tateProfiniteπ_comp_transition`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (the corestriction cone over `{U ⊆ H}`)
-- `@[implicit_reducible]`: a transparent wrapper (`Cone.mk` of the named apex `tateProfinite` and
-- legs `corestrictionπApp`, plus the naturality proof), like `ShortComplex.mk` of known maps;
-- `tateProfiniteCorNonpos` needs `(corestrictionCone A H i hi).pt` to be its apex at `.implicit`.
@[implicit_reducible]
noncomputable def corestrictionCone (i : ℤ) (hi : i ≤ 0) :
    Cone ((subposetLE H).ι ⋙ tateProfiniteDiagram A i hi) where
  pt := tateProfinite (Rep.res H.subtype A) i
  π :=
  { app := corestrictionπApp A H i hi
    naturality := by
      intro W W' φ
      have hWW' : (W.obj : Subgroup G) ≤ (W'.obj : Subgroup G) :=
        leOfHom ((subposetLE H).ι.map φ)
      have : (W.obj : Subgroup G).Normal := W.obj.isNormal'
      have : (W'.obj : Subgroup G).Normal := W'.obj.isNormal'
      -- The CorIndex morphism `⟨W.obj⟩ ⟶ ⟨W'.obj⟩` and the deflation-naturality
      -- square of `tateLayerCorNatTrans`.
      have nat := (tateLayerCorNatTrans A H i hi).naturality
        (X := ⟨W.obj, W.property⟩) (Y := ⟨W'.obj, W'.property⟩) (homOfLE hWW')
      simp only [tateLayerCorNatTrans_app] at nat
      -- The source/target diagram maps are the reindexed / restricted deflation
      -- transitions; unfold them.
      change tateProfiniteTransition (Rep.res H.subtype A)
            (restrictionONS_mono H hWW') i hi
          ≫ tateLayerCor A H (W'.obj : Subgroup G) W'.property i
        = tateLayerCor A H (W.obj : Subgroup G) W.property i
          ≫ tateProfiniteTransition A hWW' i hi at nat
      -- The cone condition `app W ≫ transition A = app W'`, from the deflation
      -- naturality of the layer corestriction and `tateProfiniteπ_comp_transition`.
      have hcone : corestrictionπApp A H i hi W ≫ tateProfiniteTransition A hWW' i hi
          = corestrictionπApp A H i hi W' := by
        change (tateProfiniteπ (Rep.res H.subtype A) i hi (restrictionONS H W.obj)
            ≫ tateLayerCor A H (W.obj : Subgroup G) W.property i)
              ≫ tateProfiniteTransition A hWW' i hi
          = tateProfiniteπ (Rep.res H.subtype A) i hi (restrictionONS H W'.obj)
            ≫ tateLayerCor A H (W'.obj : Subgroup G) W'.property i
        rw [Category.assoc]
        rw [← nat]
        rw [← Category.assoc,
          tateProfiniteπ_comp_transition (Rep.res H.subtype A) i hi
            (restrictionONS_mono H hWW')]
      have hmap : ((subposetLE H).ι ⋙ tateProfiniteDiagram A i hi).map φ
          = tateProfiniteTransition A hWW' i hi := rfl
      simp only [Functor.const_obj_map, hmap]
      exact hcone.symm }

omit [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H] in
/-- The legs of `corestrictionCone` are `corestrictionπApp`: the API consumers rewrite with
instead of unfolding the cone (a structure carrying a naturality proof). -/
@[simp] theorem corestrictionCone_π_app (i : ℤ) (hi : i ≤ 0)
    (W : (subposetLE H).FullSubcategory) :
    (corestrictionCone A H i hi).π.app W = corestrictionπApp A H i hi W := rfl

/-- **The profinite corestriction morphism in the deflation-limit regime**
(`profinite-cohom:functor-limit` clause (c), `i ≤ 0`; consumed by
`prop:profinite-cup-compat` (iii)/(iv)).  For an **open** subgroup `H ≤ G` of a
profinite group `G` and `i ≤ 0`,

  `tateProfiniteCorNonpos A H hH i hi :
      tateProfinite (Rep.res H.subtype A) i ⟶ tateProfinite A i`

is `cor^G_H = varprojlim_{U ⊆ H} cor^{G/U}_{H/U}`, assembled as the universal map
into the G-side profinite Tate limit `tateProfinite A i = lim_{U ⊆ H, def} Ĥⁱ(G/U, A^U)`
(`isLimit_whisker_tateProfiniteDiagram`) determined by the corestriction cone
`corestrictionCone`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (profinite corestriction, `i ≤ 0`)
noncomputable def tateProfiniteCorNonpos (hH : IsOpen (H : Set G)) (i : ℤ) (hi : i ≤ 0) :
    tateProfinite (Rep.res H.subtype A) i ⟶ tateProfinite A i :=
  (isLimit_whisker_tateProfiniteDiagram A H hH i hi).some.lift
      (corestrictionCone A H i hi)
    ≫ eqToHom (tateProfinite_of_nonpos A i hi).symm

/-- **The profinite corestriction morphism** (`profinite-cohom:functor-limit`
clause (c); consumed by `prop:profinite-cup-compat` (iii)/(iv)).  For an **open**
subgroup `H ≤ G` of a profinite group `G`,

  `tateProfiniteCor A H hH i : tateProfinite (Rep.res H.subtype A) i ⟶ tateProfinite A i`

with the two regimes assembled via `if hi`, mirroring `tateProfiniteMap`:

* `i ≤ 0`: the deflation-limit corestriction `tateProfiniteCorNonpos`;
* `i > 0`: the inflation-colimit corestriction `tateProfiniteCorPos`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (profinite corestriction `cor^G_H`)
noncomputable def tateProfiniteCor (hH : IsOpen (H : Set G)) (i : ℤ) :
    tateProfinite (Rep.res H.subtype A) i ⟶ tateProfinite A i :=
  if hi : i ≤ 0 then tateProfiniteCorNonpos A H hH i hi
  else tateProfiniteCorPos A H i hH hi

theorem tateProfiniteCor_of_nonpos (hH : IsOpen (H : Set G)) (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteCor A H hH i = tateProfiniteCorNonpos A H hH i hi := by
  rw [tateProfiniteCor]
  simp only [hi, ↓reduceDIte]

theorem tateProfiniteCor_of_pos (hH : IsOpen (H : Set G)) (i : ℤ) (hi : ¬ i ≤ 0) :
    tateProfiniteCor A H hH i = tateProfiniteCorPos A H i hH hi := by
  rw [tateProfiniteCor]
  simp only [hi, ↓reduceDIte]

end Assembly

end ContinuousCohomology
