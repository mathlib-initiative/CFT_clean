/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Homology

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupHomologyDelta


/-!
# `tateNegIsoHomology` intertwines `TateCohomology.δ` with the group-homology connecting map

For a short exact sequence `S` of `Rep k G` (with `G` finite) and a degree
`i ≤ -3`, written `i = -(n + 1)` with `n ≥ 2`, the homology-duality isomorphism
`ContinuousCohomology.tateNegIsoHomology` (`Θ^{-(n+1)} ≅ Hₙ`) carries the Tate
connecting map `TateCohomology.δ hS i` (from `Ĥⁱ` to `Ĥⁱ⁺¹`) over to the
group-homology connecting map `groupHomology.δ` of `S` (from `Hₙ(G, X₃)` to
`H_{n-1}(G, X₁)`).

This is the δ-compatibility of the natural isomorphism
`TateCohomology.isoGroupHomology` viewed as an isomorphism of `δ`-functors.  It
is a thin re-indexing of the strictly-negative-range comparison
`TateCohomology.tateδ_comp_isoGroupHomology`
(`CFT/Foundations/TateGroupHomologyDelta.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- **`tateNegIsoHomology` intertwines `TateCohomology.δ` with `groupHomology.δ`.**

For `S : ShortComplex (Rep k G)` short exact, `i ≤ -3` written `i = -(n + 1)`
with `n ≥ 2` (so both `Hₙ` and `H_{n-1}` sit in the strictly-negative Tate range,
whence `[NeZero n]` and `[NeZero (n - 1)]`), the commuting square

```
Ĥⁱ(S.X₃) --TateCohomology.δ--> Ĥⁱ⁺¹(S.X₁)
   |                    |
 ≅ | tateNegIsoHomology | ≅ tateNegIsoHomology
   v                    v
Hₙ(S.X₃) ----δ------> H_{n-1}(S.X₁)
```

holds, i.e. conjugating `TateCohomology.δ hS i` by the duality isomorphisms yields
`groupHomology.δ hS n (n - 1)`. -/
-- blueprint.tex profinite-cohom:homology (modified homology `Ĥₙ ≅ Θ^{-n-1}`) is
--   an iso of δ-functors, intertwining the Tate and group-homology connecting maps.
theorem tateNegIsoHomology_intertwines_δ {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (n : ℕ) [NeZero n] [NeZero (n - 1)] (i : ℤ) (hmn : i = -((n : ℤ) + 1))
    (hmn' : i + 1 = -(((n - 1 : ℕ) : ℤ) + 1)) :
    (tateNegIsoHomology S.X₃ i n hmn).inv ≫ TateCohomology.δ hS i
        ≫ (tateNegIsoHomology S.X₁ (i + 1) (n - 1) hmn').hom =
      groupHomology.δ hS n (n - 1) (by have := NeZero.ne n; omega) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  have : NeZero m := inferInstanceAs (NeZero (m + 1 - 1))
  -- `tateNegIsoHomology _ _ _ = tateCohomologyIsoGroupHomology _ _ _` definitionally,
  -- and `m + 1 - 1 = m`; the Foundations lemma is stated for a free degree `i`.
  have H := TateCohomology.tateδ_comp_isoGroupHomology hS m i (by rw [hmn]; push_cast; ring)
  rw [Iso.inv_comp_eq]
  exact H.symm

end ContinuousCohomology
