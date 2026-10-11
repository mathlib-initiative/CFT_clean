/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNDimShift



/-!
# Iso-carrying Tate long-exact-sequence connecting map (Tate-acyclic middle)

This module supplies the **abstract iso piece** of the relative Tate dimension
shift: for a genuine short exact sequence `S : 0 → X₁ → X₂ → X₃ → 0` of
`Rep ℤ Q` over a finite group `Q` **whose middle term `X₂` is Tate-acyclic**, the
Tate long-exact-sequence connecting map

  `δ : Ĥⁱ(Q, X₃) ⟶ Ĥⁱ⁺¹(Q, X₁)`

is an **isomorphism** in every degree.  Indeed the Tate LES segment

  `0 = Ĥⁱ(Q, X₂) → Ĥⁱ(Q, X₃) --δ--> Ĥⁱ⁺¹(Q, X₁) → Ĥⁱ⁺¹(Q, X₂) = 0`

forces `δ` to be both mono and epi, hence an iso in the abelian category
`ModuleCat ℤ`.

This is the general-`ShortComplex` analogue of the ind-specialised connecting
isos `TateCohomology.tateShiftUpStepIso` / `tateShiftDownStepIso`
(`CFT/Foundations/DimensionShift.lean`), and the iso-carrying companion of the
finiteness lemma `finite_tateCohomology_shift_of_finite_middle`
(`CFT/ClassFormations/RelativeTNDimShift.lean`), which only gives
`Finite ↔ Finite`.

## Scope note (important for the relative Hom-side shift)

An iso-carrying connecting map requires a *genuine* short exact sequence over
`Q = Γ ⧸ N`.  The `N`-fixed-layer functor `(-)^N : Rep ℤ Γ → Rep ℤ (Γ ⧸ N)` is
only **left** exact, so applying it to a short exact sequence of `Rep ℤ Γ` does
**not** produce a short exact sequence of `Rep ℤ (Γ ⧸ N)`: the image/cokernel
splitting `invariantsSESImage` / `invariantsSESCokernel` picks up a genuine
cokernel error term `C` (embedding into `H¹(N, res X₁)`), which is finite but
**not zero** in general (see `finite_invariantsCokernel` and the discussion in
`RelativeTNDimShift.lean`).  This lemma applies verbatim to the *image* SES
`invariantsSESImage` (whose middle is the Tate-acyclic `X₂^N`), giving a genuine
iso `Ĥⁱ⁻¹(K) ≅ Ĥⁱ(X₁^N)`; it does **not**, on its own, promote the full relative
Hom-side dimension shift to an iso, because the second (cokernel) SES has a
nonzero third term.

blueprint.tex foundations:tate-les (Thm. 1.12); tn:nakayama-tate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, module-local: Mathlib's Tate API binds `[Fintype _]`, while this
module binds `[Finite _]` (`port-source`'s signatures; replaces its file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteRelativeTNDimShiftIso (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **Iso-carrying Tate connecting map for a Tate-acyclic middle term.**  For a
finite group `Q` and a short exact sequence `S : 0 → X₁ → X₂ → X₃ → 0` of
`Rep ℤ Q` whose middle term `X₂` is **Tate-acyclic** (`Ĥʲ(Q, X₂) = 0` in every
degree `j`), the Tate long-exact-sequence connecting map

  `δ : Ĥⁱ(Q, X₃) ⟶ Ĥⁱ⁺¹(Q, X₁)`

is an isomorphism, packaged as the `ModuleCat ℤ`-iso
`Ĥⁱ(Q, X₃) ≅ Ĥⁱ⁺¹(Q, X₁)`.

Proof (mirrors `TateCohomology.tateShiftDownStepIso`): with the two neighbouring
middle groups `Ĥⁱ(Q, X₂)` and `Ĥⁱ⁺¹(Q, X₂)` both zero, exactness of the Tate LES
at `Ĥⁱ(Q, X₃)` (`tate_exact₃`) makes `δ` a mono and exactness at
`Ĥⁱ⁺¹(Q, X₁)` (`tate_exact₁`) makes `δ` an epi; mono + epi in the abelian
category `ModuleCat ℤ` gives an iso. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12); tn:nakayama-tate.
noncomputable def tateδIsoOfMiddleTateTrivial
    {Q : Type} [Group Q] [Finite Q] {S : ShortComplex (Rep ℤ Q)}
    (hS : S.ShortExact)
    (hmid : ∀ j : ℤ, IsZero ((_root_.tateCohomologyFunctor j).obj S.X₂))
    (i : ℤ) :
    (_root_.tateCohomologyFunctor i).obj S.X₃ ≅
      (_root_.tateCohomologyFunctor (i + 1)).obj S.X₁ := by
  -- `Ĥⁱ(X₂) = 0` makes the map `Ĥⁱ(X₂) → Ĥⁱ(X₃)` zero, so `δ` is mono
  -- (exactness at `Ĥⁱ(X₃)`).
  have hmono : Mono (TateCohomology.δ hS i) :=
    (TateCohomology.exact₃ hS i).mono_g ((hmid i).eq_zero_of_src _)
  -- `Ĥⁱ⁺¹(X₂) = 0` makes the map `Ĥⁱ⁺¹(X₁) → Ĥⁱ⁺¹(X₂)` zero, so `δ` is epi
  -- (exactness at `Ĥⁱ⁺¹(X₁)`).
  have hepi : Epi (TateCohomology.δ hS i) :=
    (TateCohomology.exact₁ hS i).epi_f ((hmid (i + 1)).eq_zero_of_tgt _)
  haveI : IsIso (TateCohomology.δ hS i) :=
    @isIso_of_mono_of_epi (ModuleCat ℤ) _ _ _ _ _ hmono hepi
  exact asIso (TateCohomology.δ hS i)

end ClassFieldTheory
