/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepLayerPPartIso

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers


/-!
# Part 10: inflation-side (`i ≥ 1`) naturality in `U` of the layerwise `p`-primary iso

Inflation-compatibility half of the naturality-in-`U` packaging of the layerwise
coefficient-side `p`-primary iso `layerPPrimaryIso` (blueprint.tex
`\label{dual:abstract}` (ii) Step 3, lines ~8578–8580; child `dual-5-1-2-3-2-2-1-1`).

The consumer `dual-5-1-2-3-3` passes the per-`U` layerwise isos to the filtered
colimit along **inflation** (`profinite-cohom:colim`) in positive degrees.  For
that it needs the layerwise `p`-primary iso `layerPPrimaryIso` to be **natural in
`U`** along the inflation transition maps: for comparable open normal `U ≤ V`
(both with `A^U = A`, `A^V = A`) and each degree `i ≥ 1`, the square
```
    Ĥⁱ(G/V, Hom(A/T_{p'},C)^V)(p) --inflP--> Ĥⁱ(G/U, Hom(A/T_{p'},C)^U)(p)
         | layerPPrimaryQMap V                     | layerPPrimaryQMap U
    Ĥⁱ(G/V, Hom(A,C)^V)(p)       --inflP--> Ĥⁱ(G/U, Hom(A,C)^U)(p)
```
commutes.

## Route (three genuine steps, each fully proved)

1. **Coefficient-naturality of the ordinary finite-layer inflation**
   (`inflationMap_functor_naturality`): for a `G`-morphism `φ : M ⟶ N` and open
   normal `V ≤ U`, the finite-layer inflation `inflationMap` commutes with the
   coefficient-functor maps `φ^U`, `φ^V`.  Both diagonals collapse (via
   `groupCohomology.map_comp`) to a single `groupCohomology.map` over the SAME
   quotient map `G/V ↠ G/U`, so equality is `groupCohomology.map_congr`,
   reducing to an underlying-linear-map identity (both send a `U`-fixed vector
   `v ↦ φ v`).  This is the arithmetic crux, previously absent on `main`.

2. **Tate-level inflation transition** (`layerInflTate`): for `i = n ≥ 1` the
   Mathlib iso `Ĥⁿ ≅ Hⁿ` (`tateCohomologyIsoGroupCohomology`, natural in the
   coefficient over a *fixed* group) conjugates `inflationMap` into a transition
   on Tate cohomology.  Its coefficient-naturality (`layerInflTate_naturality`)
   transports step 1 across the two per-group naturality squares of the iso.

3. **`p`-primary descent** (`layerPPrimaryQMap_inflP_naturality`): restrict step 2
   to `p`-primary components (via `primaryComponentMap`), giving the target square
   for `layerPPrimaryQMap`.

## Reuse

* `inflationMap` / `fixedIncl` (`CFT/ProfiniteCohomology/FiniteLayers.lean`);
  `groupCohomology.map_comp` / `groupCohomology.functor` (Mathlib);
  `groupCohomology.map_congr` (`CFT/Foundations/ChangeOfGroup.lean`).
* `TateCohomology.isoGroupCohomology` /
  `TateCohomology.tateCohomologyIsoGroupCohomology` (Mathlib / `CFT/Foundations/Tate.lean`).
* `layerPPrimaryQMap` / `qStarU` / `homRepLayerSES`
  (`CFT/Duality/HomRepLayerPPartIso.lean`, `HomRepLayerSES.lean`);
  `primaryComponentMap` (`CFT/ClassFormations/ProfinitePSylow.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation
open TateCohomology ClassFieldTheory ContinuousCohomology

namespace TateCohomology

universe u

section OrdinaryNaturality

variable {G : Type} [Group G] {M N : Rep ℤ G} (φ : M ⟶ N)

-- BUMP: A.1 (`respectTransparency.types`), per-declaration knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Coefficient-naturality of the finite-layer inflation** (ordinary group
cohomology).  For a `G`-morphism `φ : M ⟶ N` and open normal `V ≤ U`, the
inflation `Hⁿ(G/U, ·^U) ⟶ Hⁿ(G/V, ·^V)` commutes with the coefficient-functor
maps `φ^U := (·)^U φ`, `φ^V := (·)^V φ`.

Both composites collapse (via `groupCohomology.map_comp`) to a single
`groupCohomology.map` over the quotient map `G/V ↠ G/U`; equality is then
`groupCohomology.map_congr`, reducing to the underlying-linear-map identity `v ↦ φ v`
(inclusion-then-`φ` = `φ`-then-inclusion on `U`-fixed vectors). -/
-- blueprint.tex profinite-cohom:colim (coefficient-naturality of inflation)
@[reassoc]
theorem inflationMap_functor_naturality {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (n : ℕ) :
    inflationMap (A := M) h n ≫
        (groupCohomology.functor ℤ (G ⧸ V) n).map
          ((Rep.quotientToInvariantsFunctor (k := ℤ) V).map φ)
      = (groupCohomology.functor ℤ (G ⧸ U) n).map
          ((Rep.quotientToInvariantsFunctor (k := ℤ) U).map φ)
        ≫ inflationMap (A := N) h n := by
  rw [inflationMap, inflationMap, groupCohomology.functor_map, groupCohomology.functor_map]
  refine (groupCohomology.map_comp
      (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h))
      (MonoidHom.id (G ⧸ V)) (fixedIncl h)
      (show Rep.res (MonoidHom.id (G ⧸ V)) (Rep.quotientToInvariants M V) ⟶
          Rep.quotientToInvariants N V from
        (Rep.quotientToInvariantsFunctor (k := ℤ) V).map φ) n).symm.trans ?_
  refine Eq.trans ?_ (groupCohomology.map_comp
      (MonoidHom.id (G ⧸ U))
      (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h))
      (show Rep.res (MonoidHom.id (G ⧸ U)) (Rep.quotientToInvariants M U) ⟶
          Rep.quotientToInvariants N U from
        (Rep.quotientToInvariantsFunctor (k := ℤ) U).map φ) (fixedIncl h) n)
  exact groupCohomology.map_congr (by ext g; rfl) rfl n

end OrdinaryNaturality

section TateLevel

variable {G : Type} [Group G] {M N : Rep ℤ G} (φ : M ⟶ N)
  {U V : Subgroup G} [U.Normal] [V.Normal]
  [Finite (G ⧸ U)] [Finite (G ⧸ V)]

omit [Finite (G ⧸ U)] [Finite (G ⧸ V)] in
/-- The finite-layer ordinary inflation `inflationMap`, retyped through the
coefficient-functor object spelling `(quotientToInvariantsFunctor _).obj M` (defeq
to `fixedRep M _`).  This keeps every object spelling uniform along the
conjugation, avoiding `fixedRep`-vs-`.obj` transparency friction. -/
noncomputable def inflObj (M : Rep ℤ G) (h : U ≤ V) (n : ℕ) :
    (groupCohomology.functor ℤ (G ⧸ V) n).obj
        ((Rep.quotientToInvariantsFunctor (k := ℤ) V).obj M) ⟶
      (groupCohomology.functor ℤ (G ⧸ U) n).obj
        ((Rep.quotientToInvariantsFunctor (k := ℤ) U).obj M) :=
  inflationMap (A := M) h n

omit [Finite (G ⧸ U)] [Finite (G ⧸ V)] in
/-- Coefficient-naturality of `inflObj` — the `.obj`-spelled restatement of
`inflationMap_functor_naturality`. -/
@[reassoc]
theorem inflObj_naturality (h : U ≤ V) (n : ℕ) :
    inflObj M h n ≫ (groupCohomology.functor ℤ (G ⧸ U) n).map
          ((Rep.quotientToInvariantsFunctor (k := ℤ) U).map φ)
      = (groupCohomology.functor ℤ (G ⧸ V) n).map
          ((Rep.quotientToInvariantsFunctor (k := ℤ) V).map φ) ≫ inflObj N h n :=
  inflationMap_functor_naturality φ h n

/-- **The Tate-level inflation transition** in degree `n ≥ 1`, for open normal
`U ≤ V`.  Since `Ĥⁿ ≅ Hⁿ` for `n ≥ 1` (natural in the coefficient over a fixed
group, `TateCohomology.isoGroupCohomology`), the ordinary finite-layer inflation
`inflationMap` conjugates to a transition on Tate cohomology
`Ĥⁿ(G/V, M^V) ⟶ Ĥⁿ(G/U, M^U)`. -/
-- blueprint.tex profinite-cohom:colim (Tate-level inflation, `n ≥ 1`)
@[implicit_reducible]
noncomputable def layerInflTate (M : Rep ℤ G) (h : U ≤ V) (n : ℕ) [NeZero n] :
    (_root_.tateCohomologyFunctor (n : ℤ)).obj
        ((Rep.quotientToInvariantsFunctor (k := ℤ) V).obj M) ⟶
      (_root_.tateCohomologyFunctor (n : ℤ)).obj
        ((Rep.quotientToInvariantsFunctor (k := ℤ) U).obj M) :=
  (TateCohomology.isoGroupCohomology n).hom.app
      ((Rep.quotientToInvariantsFunctor (k := ℤ) V).obj M)
    ≫ inflObj M h n
    ≫ (TateCohomology.isoGroupCohomology n).inv.app
      ((Rep.quotientToInvariantsFunctor (k := ℤ) U).obj M)

/-- **Coefficient-naturality of the Tate-level inflation transition** in degree
`n ≥ 1`.  Transports `inflationMap_functor_naturality` across the two per-group
naturality squares of `TateCohomology.isoGroupCohomology`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (Tate-level inflation coeff-naturality, i ≥ 1)
theorem layerInflTate_naturality (h : U ≤ V) (n : ℕ) [NeZero n] :
    layerInflTate M h n ≫
        (_root_.tateCohomologyFunctor (n : ℤ)).map
          ((Rep.quotientToInvariantsFunctor (k := ℤ) U).map φ)
      = (_root_.tateCohomologyFunctor (n : ℤ)).map
          ((Rep.quotientToInvariantsFunctor (k := ℤ) V).map φ)
        ≫ layerInflTate N h n := by
  simp only [layerInflTate, Category.assoc]
  rw [← (TateCohomology.isoGroupCohomology n).inv.naturality
        ((Rep.quotientToInvariantsFunctor (k := ℤ) U).map φ),
      inflObj_naturality_assoc φ h n,
      ← (TateCohomology.isoGroupCohomology n).hom.naturality_assoc
        ((Rep.quotientToInvariantsFunctor (k := ℤ) V).map φ)]

end TateLevel

section PPrimarySquare

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- **The `p`-primary inflation transition** on the layerwise coefficient rep `M`
(degree `n ≥ 1`), i.e. `layerInflTate` restricted to `p`-primary components. -/
-- blueprint.tex dual:abstract (ii) Step 3 (p-primary inflation transition, i ≥ 1)
@[implicit_reducible]
noncomputable def layerPPrimaryInflMap (M : Rep ℤ G) (U V : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (V : Subgroup G))]
    (h : (U : Subgroup G) ≤ V) (n : ℕ) [NeZero n] :
    AddCommGroup.primaryComponent
        ((_root_.tateCohomologyFunctor (n : ℤ)).obj
          ((Rep.quotientToInvariantsFunctor (k := ℤ) (V : Subgroup G)).obj M)) p →+
      AddCommGroup.primaryComponent
        ((_root_.tateCohomologyFunctor (n : ℤ)).obj
          ((Rep.quotientToInvariantsFunctor (k := ℤ) (U : Subgroup G)).obj M)) p :=
  primaryComponentMap (layerInflTate M h n).hom.toAddMonoidHom p

omit [TotallyDisconnectedSpace G] in
/-- **Inflation-side naturality in `U` of the layerwise `p`-primary iso**
(degree `i ≥ 1`).  For comparable open normal `U ≤ V` the inflation squares
commute with the layerwise coefficient-side `p`-primary map `layerPPrimaryQMap`.
This is the packaged square consumed by `dual-5-1-2-3-3` when passing the
layerwise isos to the filtered colimit along inflation in positive degrees. -/
-- blueprint.tex dual:abstract (ii) Step 3 (inflation-side naturality in U, i ≥ 1)
theorem layerPPrimaryQMap_inflP_naturality
    (U V : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] [Finite (G ⧸ (V : Subgroup G))]
    (h : (U : Subgroup G) ≤ V) (n : ℕ) [NeZero n] :
    (layerPPrimaryQMap p hp A C U (n : ℤ)).comp
        (layerPPrimaryInflMap p
          (homRep (quotientByPrimeToPTorsion p hp A) C) U V h n)
      = (layerPPrimaryInflMap p (homRep A C) U V h n).comp
        (layerPPrimaryQMap p hp A C V (n : ℤ)) := by
  have hsq := layerInflTate_naturality (qStar p hp A C) h n
  ext z
  exact congrArg (fun m => (ModuleCat.Hom.hom m) z.val) hsq

end PPrimarySquare

end TateCohomology
