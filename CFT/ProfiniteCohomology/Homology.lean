/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-!
# Part 7: Group homology and its duality with (Tate) cohomology

This module records the finite-group homology node
`profinite-cohom:homology` of the blueprint (`\label{sec:profinite-cohom}`), as
a thin, well-namespaced (`CFT.ProfiniteCohomology`) API over Mathlib's
`groupHomology` and the `TateCohomology` package.

Throughout `G` is finite (the blueprint states this subsection for finite `G`).

## Nodes

* `CFT.ProfiniteCohomology.homology` — the `n`-th group homology
  `Hₙ(G, A) = Hₙ((P• ⊗ A)_G)`. Thin wrapper over `groupHomology`.
  -- blueprint.tex profinite-cohom:homology (Def. 7.4)

* `CFT.ProfiniteCohomology.homologyZeroIso` — `H₀(G, A) ≅ A_G` (coinvariants),
  the degree-zero clause of the definition. Reuse of `groupHomology.H0Iso`.

* `CFT.ProfiniteCohomology.tateNegIsoHomology` — for `n ≥ 1`, the natural
  identification `Ĥ^{-n-1}(G, A) ≅ Hₙ(G, A)` of the modified homology with
  negative-degree Tate cohomology (`Ĥₙ ≅ Θ^{-n-1}`). Reuse of
  `TateCohomology.isoGroupHomology`.

## Reuse

Per `skeleton.md`, `profinite-cohom:homology` is `reuse(partial)` over
`Mathlib/RepresentationTheory/Homological/GroupHomology/Basic.lean`
(`groupHomology`) and the Tate package
(`TateCohomology.isoGroupHomology`). The `Ĥ^{-n-1} ≅ Hₙ` identification for
`n ≥ 1` is reused directly; the degree-`0` clause of modified homology
(`Ĥ₀ = {}_{N}A / I_G A ≅ Θ^{-1}`) and the cohomology–homology *duality*
`Hⁱ(G, A*) ≅ Hᵢ(G, A)*` (a `build` node needing the character-module dual
`A* = Hom(A, ℚ/ℤ)` as a `G`-representation) are deferred to follow-up tasks
`profinite-cohom-1-4` / `profinite-cohom-1-5`.
-/

open CategoryTheory

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- Group homology `Hₙ(G, A) = Hₙ((P• ⊗ A)_G)` of a `k`-linear `G`-representation
`A`, defined as the `n`-th homology of the complex of inhomogeneous chains. Thin
wrapper over `groupHomology`; not a new definition. -/
-- blueprint.tex profinite-cohom:homology (Def. 7.4)
noncomputable abbrev homology (A : Rep k G) (n : ℕ) : ModuleCat k :=
  groupHomology A n

/-- The degree-zero clause of `profinite-cohom:homology`: `H₀(G, A) ≅ A_G`, the
coinvariants of the representation on `A`. Reuse of `groupHomology.H0Iso`. -/
-- blueprint.tex profinite-cohom:homology (Rmk. 7.5: `H₀ = A_G`)
noncomputable abbrev homologyZeroIso (A : Rep k G) :
    homology A 0 ≅ (Rep.coinvariantsFunctor k G).obj A :=
  groupHomology.H0Iso A

/-- The identification of modified homology with negative-degree Tate cohomology
in positive degrees: for `n ≥ 1` (encoded as `NeZero n`) and `m = -(n+1)`,
`Θ^{m}(G, A) ≅ Hₙ(G, A)`, i.e. `Ĥₙ(G, A) ≅ Θ^{-n-1}(G, A)`. Reuse of
`TateCohomology.isoGroupHomology`. -/
-- blueprint.tex profinite-cohom:homology (modified homology: `Ĥₙ ≅ Θ^{-n-1}`)
noncomputable abbrev tateNegIsoHomology [Fintype G] (A : Rep k G) (m : ℤ) (n : ℕ)
    (hmn : m = -(n + 1)) [NeZero n] :
    (tateCohomologyFunctor m).obj A ≅ homology A n :=
  (TateCohomology.isoGroupHomology m n hmn).app A

/-- **Coefficient-naturality of the modified-homology identification**
(single source of truth).  Over a finite group `G`, for any `f : X ⟶ Y` of
`Rep k G` and `m = -(n+1)`, `n ≥ 1`, the ℤ-graded Tate coefficient map
`Θᵐ.map f` corresponds, under the presentation iso `tateNegIsoHomology`, to the
ℕ-graded homology functoriality `Hₙ.map f = groupHomology.map (𝟙 G) f n`:

  `Θᵐ.map f ≫ (tateNegIsoHomology Y …).hom`
  `  = (tateNegIsoHomology X …).hom ≫ groupHomology.map (𝟙 G) f n`.

This is just the naturality of the natural iso `TateCohomology.isoGroupHomology`,
packaged **once** next to `tateNegIsoHomology` so that both the profinite
coefficient-mediating file and `ClassFormations.GeneralDegreePresentation` consume
a single lemma instead of re-deriving the square inline. -/
-- blueprint.tex profinite-cohom:homology (naturality of `Ĥₙ ≅ Θ^{-n-1}`)
theorem tateNegIsoHomology_naturality [Fintype G] {X Y : Rep k G} (f : X ⟶ Y)
    (m : ℤ) (n : ℕ) (hmn : m = -((n : ℤ) + 1)) [NeZero n] :
    (tateCohomologyFunctor m).map f ≫ (tateNegIsoHomology Y m n hmn).hom
      = (tateNegIsoHomology X m n hmn).hom
        ≫ groupHomology.map (MonoidHom.id G) f n := by
  have hnat := (TateCohomology.isoGroupHomology (R := k) (G := G) m n hmn).hom.naturality f
  simp only [groupHomology.functor_map] at hnat
  exact hnat

/-- **Conjugation form** of `tateNegIsoHomology_naturality`: the ℕ-graded
coefficient map on group homology is the conjugate of the ℤ-graded Tate
coefficient map by the degree-alignment iso `tateNegIsoHomology` (`m = -(n+1)`,
`n ≥ 1`).  The reusable form consumed by the profinite coefficient-mediating
file. -/
-- blueprint.tex profinite-cohom:homology (naturality of `Ĥₙ ≅ Θ^{-n-1}`)
theorem groupHomology_map_eq_tateNegIsoHomology_conj [Fintype G] {X Y : Rep k G}
    (f : X ⟶ Y) (m : ℤ) (n : ℕ) (hmn : m = -((n : ℤ) + 1)) [NeZero n] :
    groupHomology.map (MonoidHom.id G) f n
      = (tateNegIsoHomology X m n hmn).inv
        ≫ (tateCohomologyFunctor m).map f
        ≫ (tateNegIsoHomology Y m n hmn).hom := by
  rw [tateNegIsoHomology_naturality f m n hmn, Iso.inv_hom_id_assoc]

end CFT.ProfiniteCohomology
