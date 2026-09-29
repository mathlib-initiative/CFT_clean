/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Deflation

/-!
# Base-degree (`n = 0`) `H0Iso` characterization of the deflation factor

This module carries FACTOR-1 (deflation) of the base-degree (`n = 0`) homology
Mackey bridge (task
`profinite-cohom-…-1-2-1-2-1-1`, a child of the base-degree invariants-side
parent `…-1-2-1-2-1`).  It records the value of the first transport factor
`deflationHomology A U 0` after transporting through `groupHomology.H0Iso`:

```
(groupHomology.H0Iso (Rep.quotientToInvariants A U)).hom.hom
    ((deflationHomology A U 0).hom
      ((groupHomology.H0Iso A).inv.hom (Representation.Coinvariants.mk A.ρ x)))
  = Representation.Coinvariants.mk (Rep.quotientToInvariants A U).ρ ⟨normEndo A U x, _⟩
```

i.e. the coinvariants class of the genuine `A^U`-norm lift `⟨normEndo A U x⟩`
(equivalently `coeffNorm A U` applied to `Coinvariants.mk _ x`).

## Route

`deflationHomology_as_map` (`Deflation.lean`) folds `deflationHomology A U 0`
into a single `groupHomology.map (mk' U) (toCoinvariantsMkQ ≫ resFunctor.map
coeffNorm) 0`.  We then push it through `H0Iso` at `n = 0` with the three
functoriality bridges

* `groupHomology.coinvariantsMk_comp_H0Iso_inv` (`(coinvariantsMk).app ≫ H0Iso.inv
  = H0π`),
* `groupHomology.H0π_comp_map` (`H0π ≫ map f φ 0 = φ.toModuleCatHom ≫ H0π`,
  Functoriality),
* `groupHomology.H0π_comp_H0Iso_hom` (`H0π ≫ H0Iso.hom = (coinvariantsMk).app`),

and identify the resulting coinvariants value via `coeffNorm_hom_apply_mk`
(`(coeffNorm A U).hom (Coinvariants.mk _ x) = ⟨normEndo A U x⟩`).

## Reuse

`deflationHomology` / `deflationHomology_as_map` / `coeffNorm` /
`coeffNorm_hom_apply_mk` / `normEndo` / `normEndo_mem_invariants` (`Deflation.lean`),
`groupHomology.H0Iso` / `H0π` / `coinvariantsMk_comp_H0Iso_inv` / `H0π_comp_map`
/ `H0π_comp_H0Iso_hom` (Mathlib `GroupHomology.LowDegree` + `Functoriality`).

-- blueprint.tex profinite-cohom:deflation (clause (i)); profinite-cohom:functor-limit (b)
-/

open CategoryTheory Rep Representation

namespace CFT.ProfiniteCohomology

universe u

-- Route P (p15-finite-refactor-6-2): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied locally, per declaration, via `Fintype.ofFinite`
-- (PORT_STANDARD.md rule 1: no file-level `attribute [local instance]`).
variable {k G : Type u} [CommRing k] [Group G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite ↥U]

/-- **Base-degree (`n = 0`) `H0Iso` characterization of `deflationHomology`.**

Transporting the degree-`0` deflation `deflationHomology A U 0` through
`groupHomology.H0Iso` sends the coinvariants class `[x]` of `x ∈ A` to the
coinvariants class of the genuine `A^U`-norm lift `⟨N_U x⟩ = ⟨normEndo A U x⟩`
(equivalently `coeffNorm A U` applied to `[x]`).

Proof: fold `deflationHomology A U 0` into the single change-of-group map
`groupHomology.map (mk' U) (toCoinvariantsMkQ ≫ resFunctor.map (coeffNorm A U)) 0`
(`deflationHomology_as_map`), then push the `H0Iso` identification through the
map with `coinvariantsMk_comp_H0Iso_inv`, `H0π_comp_map` and `H0π_comp_H0Iso_hom`.
The coefficient morphism acts as `[x] ↦ [x] ↦ ⟨N_U x⟩` on underlying vectors
(`coeffNorm_hom_apply_mk`), so the resulting coinvariants class is that of the
norm lift. -/
-- blueprint.tex profinite-cohom:deflation (clause (i)); profinite-cohom:functor-limit (b)
theorem deflationHomology_H0Iso_base (x : A.V) :
    (groupHomology.H0Iso (Rep.quotientToInvariants A U)).hom.hom
        ((deflationHomology A U 0).hom
          ((groupHomology.H0Iso A).inv.hom (Representation.Coinvariants.mk A.ρ x)))
      = Representation.Coinvariants.mk (Rep.quotientToInvariants A U).ρ
          (⟨normEndo A U x, normEndo_mem_invariants A U x⟩ : (Rep.quotientToInvariants A U).V) := by
  -- Fold the two factors of `deflationHomology` into one change-of-group map.
  rw [deflationHomology_as_map]
  -- Push the `H0Iso` identification through each factor at `n = 0`.
  -- (BUMP.md B.5: `coinvariantsMk_comp_H0Iso_inv_apply` now states
  -- `(H0Iso A).inv (Coinvariants.mk A.ρ x)` directly, so no `show … from rfl`
  -- bridge is needed.)
  rw [groupHomology.coinvariantsMk_comp_H0Iso_inv_apply,
    groupHomology.H0π_comp_map_apply,
    groupHomology.H0π_comp_H0Iso_hom_apply]
  -- The remaining value is `[⟨N_U x⟩]`; the two subtype proofs agree by irrelevance.  This last
  -- step unfolds our wrappers `coeffNorm` / `normToInvariants`; the repair is
  -- `@[implicit_reducible]` on both (verified to clear the seam) in
  -- `CFT/ProfiniteCohomology/Deflation.lean`, blocked on that module's rule-1 debt — task
  -- port-profinitecohomology-contcochain-api-2-1.  It cannot be routed through the existing API
  -- lemmas `coeffNorm_hom_apply_mk` / `normToInvariants_coe`: after `deflationHomology_as_map`
  -- the goal is not type-correct at `implicit` transparency, so `rw` refuses to fire.
  set_option backward.isDefEq.respectTransparency false in
  rfl

end CFT.ProfiniteCohomology
