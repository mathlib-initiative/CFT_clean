/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsionTateVanish

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow


/-!
# Part 10: the A-side `p`-primary iso via `q`, discrete regime `j ≥ 1`

This module proves the discrete-torsion half of Step 3 of the abstract duality
theorem (blueprint.tex `\label{dual:abstract}` (ii) Step 3, first half, lines
~8531–8541): for a finitely generated discrete `A : Rep ℤ G` and a prime `p`, the
quotient map `q : A ⟶ A ⧸ T_{p'}` induces a `p`-primary **isomorphism**
`Ĥʲ(G,A)(p) ≅ Ĥʲ(G, A ⧸ T_{p'})(p)` in every degree `j ≥ 1`, where `X(p)` is the
`AddCommGroup.primaryComponent` (`Ĥʲ(G,M)` is a discrete torsion group for
`j ≥ 1`; `CFT/Duality/PrimaryComponent.lean`, `tateAPrimaryComponent`).

## Route (all cruxes already on `main`)

1. **Underlying `Function.Exact` at two spots** of the positive-degree profinite
   Tate LES for the SES `primeToPTorsionSES : 0 → T_{p'} → A → A ⧸ T_{p'} → 0`
   (`dual-5-1-2-1`):
   * at `Ĥʲ(G,A)`: `Function.Exact i_* q_*` from `tateProfiniteLES_exact₂_pos_general`;
   * at `Ĥʲ(G,A/T)`: `Function.Exact q_* δ` from `tateProfiniteLES_exact₃_pos_general`
     with `δ = tateProfiniteδPosDisc`.
   The categorical `ShortComplex.Exact` (in `ModuleCat ℤ`) is converted to
   `Function.Exact` on the underlying additive maps via
   `ShortComplex.Exact.moduleCat_range_eq_ker` + `LinearMap.exact_iff` (the same
   `bridge` pattern as `CFT/ClassFormations/TateLESStatementPPart.lean`).
2. **Functor exactness.** `exact_primaryComponentMap`
   (`CFT/ClassFormations/ProfinitePSylow.lean`) turns each underlying
   `Function.Exact f g` with torsion source (positive-degree Tate groups are
   torsion, `isTorsion_tateProfinite_general`) into
   `Function.Exact (primaryComponentMap f p) (primaryComponentMap g p)`.
3. **Kill the flanking terms.** `primeToPTorsion_tate_primaryComponent_eq_bot`
   (`CFT/Duality/PrimeToPTorsionTateVanish.lean`) gives
   `primaryComponent (TateDisc T_{p'} j) p = ⊥` for every `j`; the source of
   `primaryComponentMap i_*` is trivial ⇒ `primaryComponentMap q_*` **injective**,
   and the target of `primaryComponentMap δ` is trivial ⇒ `primaryComponentMap q_*`
   **surjective** (via exactness).
4. **Package** the bijective `primaryComponentMap q_*` as an `AddEquiv`
   (`AddEquiv.ofBijective`), per degree `j ≥ 1`.

## Reuse

* `tateProfiniteLES_exact₂_pos_general` / `tateProfiniteLES_exact₃_pos_general` /
  `tateProfiniteδPosDisc` (`CFT/ProfiniteCohomology/TatePositiveExact.lean`).
* `exact_primaryComponentMap` / `primaryComponentMap`
  (`CFT/ClassFormations/ProfinitePSylow.lean`).
* `isTorsion_tateProfinite_general` (`CFT/ProfiniteCohomology/Tate.lean`).
* `primeToPTorsionSES` / `primeToPTorsionSES_shortExact` / discreteness
  (`CFT/Duality/PrimeToPTorsion.lean`) and
  `primeToPTorsion_tate_primaryComponent_eq_bot`
  (`CFT/Duality/PrimeToPTorsionTateVanish.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

universe u

-- Pin the `Rep`-carried `ℤ`-module structure `Rep.hV2` (matching
-- `CFT/Duality/PrimeToPTorsion.lean` and `CFT/Duality/PrimeToPTorsionTateVanish.lean`)
-- so the `Module.Finite ℤ A.V` hypothesis synthesized here uses the same `Module ℤ`
-- instance as the upstream vanishing lemmas (avoids the ℤ-module diamond
-- `Rep.hV2` vs `AddCommGroup.toIntModule`).

section ExactHelpers

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- **Injectivity from exactness with a trivial source.** If `Function.Exact F Q`
and the domain of `F` is subsingleton (e.g. it is a `⊥` primary component), then
`Q` is injective: every `y` with `Q y = 0` lies in `range F = {0}`. -/
theorem injective_of_exact_subsingleton_left (F : X →+ Y) (Q : Y →+ Z)
    (h : Function.Exact F Q) [Subsingleton X] : Function.Injective Q := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, hx⟩ := (h y).mp hy
  rw [← hx, Subsingleton.elim x 0, map_zero]

/-- **Surjectivity from exactness with a trivial subsequent target.** If
`Function.Exact Q D` and the codomain of `D` is subsingleton (e.g. it is a `⊥`
primary component), then `Q` is surjective: every `y` has `D y = 0`, hence lies in
`range Q`. -/
theorem surjective_of_exact_subsingleton_right (Q : X →+ Y) (D : Y →+ Z)
    (h : Function.Exact Q D) [Subsingleton Z] : Function.Surjective Q := by
  intro y
  exact (h y).mp (Subsingleton.elim _ _)

end ExactHelpers

section IsoDisc

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The categorical middle-node `ShortComplex.Exact` gives `Function.Exact` of the
underlying additive maps. Same bridge as
`CFT/ClassFormations/TateLESStatementPPart.lean`. -/
private theorem exact_bridge {M N P : ModuleCat.{0} ℤ} (f : M ⟶ N) (g : N ⟶ P)
    (hz : f ≫ g = 0) (hE : (ShortComplex.mk f g hz).Exact) :
    Function.Exact f.hom.toAddMonoidHom g.hom.toAddMonoidHom :=
  (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hE).symm

variable (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)

/-- The additive map `q_* : Ĥʲ(G,A) →+ Ĥʲ(G, A ⧸ T_{p'})` underlying the profinite
Tate functoriality of the quotient morphism `q`, restricted to `p`-primary
components. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q_*` on `p`-parts, discrete regime)
@[implicit_reducible] noncomputable def aSidePrimaryComponentQMap (j : ℤ) :
    ↥(AddCommGroup.primaryComponent ↥(tateProfinite A j) p) →+
      ↥(AddCommGroup.primaryComponent
        ↥(tateProfinite (quotientByPrimeToPTorsion p hp A) j) p) :=
  primaryComponentMap
    (tateProfiniteMap A (quotientByPrimeToPTorsion p hp A)
      (quotientMap p hp A) j).hom.toAddMonoidHom p

/-- **Injectivity of `q_*` on `p`-primary components** (`j ≥ 1`).  Exactness at
`Ĥʲ(G,A)` (`tateProfiniteLES_exact₂_pos_general`) gives
`Function.Exact i_* q_*`; the source of the `p`-primary `i_*` is
`primaryComponent (Ĥʲ(G,T_{p'})) p = ⊥` (`primeToPTorsion_tate_primaryComponent_eq_bot`),
so `q_*` is injective on `p`-parts. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q_*` injective on `p`-parts, j ≥ 1)
theorem aSidePrimaryComponentQMap_injective [Module.Finite ℤ A.V] (hA : IsDiscrete A)
    (j : ℤ) (hj : 1 ≤ j) :
    Function.Injective (aSidePrimaryComponentQMap p hp A j) := by
  have hSE : (primeToPTorsionSES p hp A).ShortExact := primeToPTorsionSES_shortExact p hp A
  have hd₁ : IsDiscrete (primeToPTorsionSubrep p hp A) :=
    isDiscrete_primeToPTorsionSubrep p hp A hA
  have hd₃ : IsDiscrete (quotientByPrimeToPTorsion p hp A) :=
    isDiscrete_quotientByPrimeToPTorsion p hp A hA
  -- `Function.Exact i_* q_*` on the underlying additive groups.
  have hexact := exact_bridge _ _ _
    (tateProfiniteLES_exact₂_pos_general (primeToPTorsionSES p hp A) hSE hd₁ hA hd₃ j hj)
  -- Pass to `p`-primary components (source `Ĥʲ(G,T_{p'})` is torsion).
  have hpexact := exact_primaryComponentMap
    (isTorsion_tateProfinite_general (primeToPTorsionSubrep p hp A) hj) hp _ _ hexact
  -- The source `p`-primary component `primaryComponent (Ĥʲ(G,T_{p'})) p` is `⊥`.
  have hbot : AddCommGroup.primaryComponent
      ↥(tateProfinite (primeToPTorsionSubrep p hp A) j) p = ⊥ :=
    primeToPTorsion_tate_primaryComponent_eq_bot p hp A j
  have : Subsingleton
      ↥(AddCommGroup.primaryComponent ↥(tateProfinite (primeToPTorsionSubrep p hp A) j) p) := by
    rw [hbot]; infer_instance
  exact injective_of_exact_subsingleton_left _ _ hpexact

/-- **Surjectivity of `q_*` on `p`-primary components** (`j ≥ 1`).  Exactness at
`Ĥʲ(G, A ⧸ T_{p'})` (`tateProfiniteLES_exact₃_pos_general`) gives
`Function.Exact q_* δ`; the target of the `p`-primary connecting map `δ` is
`primaryComponent (Ĥʲ⁺¹(G,T_{p'})) p = ⊥`
(`primeToPTorsion_tate_primaryComponent_eq_bot`), so `q_*` is surjective on
`p`-parts. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q_*` surjective on `p`-parts, j ≥ 1)
theorem aSidePrimaryComponentQMap_surjective [Module.Finite ℤ A.V] (hA : IsDiscrete A)
    (j : ℤ) (hj : 1 ≤ j) :
    Function.Surjective (aSidePrimaryComponentQMap p hp A j) := by
  have hSE : (primeToPTorsionSES p hp A).ShortExact := primeToPTorsionSES_shortExact p hp A
  have hd₁ : IsDiscrete (primeToPTorsionSubrep p hp A) :=
    isDiscrete_primeToPTorsionSubrep p hp A hA
  have hd₃ : IsDiscrete (quotientByPrimeToPTorsion p hp A) :=
    isDiscrete_quotientByPrimeToPTorsion p hp A hA
  -- `Function.Exact q_* δ` on the underlying additive groups.
  have hexact := exact_bridge _ _ _
    (tateProfiniteLES_exact₃_pos_general (primeToPTorsionSES p hp A) hSE hd₁ hA hd₃ j hj)
  -- Pass to `p`-primary components (source `Ĥʲ(G,A)` is torsion).
  have hpexact := exact_primaryComponentMap
    (isTorsion_tateProfinite_general A hj) hp _ _ hexact
  -- The target `p`-primary component `primaryComponent (Ĥʲ⁺¹(G,T_{p'})) p` is `⊥`.
  have hbot : AddCommGroup.primaryComponent
      ↥(tateProfinite (primeToPTorsionSES p hp A).X₁ (j + 1)) p = ⊥ :=
    primeToPTorsion_tate_primaryComponent_eq_bot p hp A (j + 1)
  have : Subsingleton
      ↥(AddCommGroup.primaryComponent
        ↥(tateProfinite (primeToPTorsionSES p hp A).X₁ (j + 1)) p) := by
    rw [hbot]; infer_instance
  exact surjective_of_exact_subsingleton_right _ _ hpexact

/-- **The A-side `p`-primary isomorphism via `q`, discrete regime `j ≥ 1`.**
For a finitely generated discrete `A : Rep ℤ G` and a prime `p`, the quotient map
`q : A ⟶ A ⧸ T_{p'}` induces a `p`-primary isomorphism
`Ĥʲ(G,A)(p) ≃+ Ĥʲ(G, A ⧸ T_{p'})(p)` in every degree `j ≥ 1`, where `X(p)` is the
discrete `p`-primary component `AddCommGroup.primaryComponent`.  Packaged as an
`AddEquiv` from the bijective `primaryComponentMap q_*` via `AddEquiv.ofBijective`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (A-side p-primary iso via q, discrete regime j≥1)
noncomputable def aSidePPrimaryIsoDisc [Module.Finite ℤ A.V] (hA : IsDiscrete A)
    (j : ℤ) (hj : 1 ≤ j) :
    AddCommGroup.primaryComponent (TateDisc A j) p ≃+
      AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) j) p :=
  AddEquiv.ofBijective (aSidePrimaryComponentQMap p hp A j)
    ⟨aSidePrimaryComponentQMap_injective p hp A hA j hj,
     aSidePrimaryComponentQMap_surjective p hp A hA j hj⟩

end IsoDisc

end TateCohomology
