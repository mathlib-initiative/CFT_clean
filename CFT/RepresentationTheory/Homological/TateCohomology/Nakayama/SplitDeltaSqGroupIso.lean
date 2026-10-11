/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.SplittingModuleGroupIso


/-!
# Change-of-group naturality of `splitDeltaSq` (`δ²`)

Let `e : G₁ ≃* G₂` be an isomorphism of finite groups, `C₂ : Rep ℤ G₂` with a
`2`-cocycle `c₂`, `C₁ : Rep ℤ G₁` with a `Rep`-iso `φ : C₁ ≅ Rep.res e C₂`, and
`c₁ := splittingCocycleRelabel e C₂ c₂ C₁ φ` the transported cocycle.

The iterated connecting / cup-with-`γ` map
`splitDeltaSq C c ⊤ n : Ĥⁿ(⊤, ℤ) ⟶ Ĥⁿ⁺²(⊤, C)`
(`CFT/TateNakayama/Theorem.lean`, blueprint `tn:cup-delta-gamma`) is
`δ² = δ₂ ∘ δ₁ ∘ (degree normalisation)`, the composite of the two Tate
connecting maps of the `⊤`-restricted short exact sequences
`splittingSes1` (`0 → I_G → ℤ[G] → ℤ → 0`) and `splittingSes2`
(`0 → C → C(γ) → I_G → 0`).

This file records the **change-of-group naturality square** for `splitDeltaSq`
at `H = ⊤`: the degree-`n`/`n+2` relabel isos
`tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e) …` intertwine
`splitDeltaSq C₂ c₂ ⊤ n` with `splitDeltaSq C₁ c₁ ⊤ n`.  The proof is a pure
assembly: the two per-SES δ-naturality theorems
`splittingSes1_top_δ_naturality` and `splittingSes2_top_δ_naturality`
(`SplittingModuleGroupIso.lean`, from the Foundations engine
`tateCohomologyIsoOfCompatiblePair_δ_naturality`) chain over the shared middle
object `I_G`, and an `eqToHom` naturality glue transports the degree
normalisation `(n + 1) + 1 = n + 2` through the target relabel iso.

Because `δ²` is cup-with-`γ` (`splitDeltaSq_eq_cup`) and the transported cocycle
`c₁` carries the transported fundamental class `γ₁`, this square is where the
`γ`-transport enters at the level of `δ²`.

## Reuse

Everything is imported: the per-SES δ-naturality squares, the compatible-pair
component isos, and the connecting-map naturality engine.  No new mathematics is
restated here — this is the `δ² = δ₂ ∘ δ₁` bookkeeping of two commuting squares.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace TateCohomology

variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
  [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]
variable (e : G₁ ≃* G₂)
variable (C₂ : Rep ℤ G₂) (c₂ : cocycles₂ C₂)
variable (C₁ : Rep ℤ G₁) (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)

open TateCohomology

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **`eqToHom` naturality of the compatible-pair relabel iso family.**  For a
fixed compatible pair `(splittingTopEquiv e, ψ)`, the relabel iso
`tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e) ψ ·` commutes with the
degree-normalisation `eqToHom`s induced by a propositional degree equality
`p = q`.  Used to transport the `(n + 1) + 1 = n + 2` seam of `splitDeltaSq`
through the target relabel iso. -/
lemma tateCohomologyIsoOfCompatiblePair_eqToHom_naturality
    {A₂ : Rep ℤ ↥(⊤ : Subgroup G₂)} {A₁ : Rep ℤ ↥(⊤ : Subgroup G₁)}
    (ψ : Rep.res (splittingTopEquiv e).toMonoidHom A₂ ≅ A₁) {p q : ℤ} (h : p = q) :
    (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e) ψ p).hom
        ≫ eqToHom (by rw [h])
      = eqToHom (by rw [h])
          ≫ (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e) ψ q).hom := by
  subst h
  simp

/-- **Change-of-group naturality of `splitDeltaSq` (`δ²`) at `H = ⊤`.**  The
degree-`n` and degree-`n + 2` compatible-pair relabel isos intertwine
`splitDeltaSq C₂ c₂ ⊤ n` with `splitDeltaSq C₁ c₁ ⊤ n`, where
`c₁ = splittingCocycleRelabel e C₂ c₂ C₁ φ`.  This is `δ² = δ₂ ∘ δ₁` applied to
the two per-SES δ-naturality squares
(`splittingSes1_top_δ_naturality`, `splittingSes2_top_δ_naturality`), glued at
the shared middle object `I_G` and transported through the degree-normalisation
`eqToHom`. -/
-- blueprint.tex tn:cup-delta-gamma (change-of-group naturality of `δ²`)
theorem splitDeltaSq_top_naturality (n : ℤ) :
    (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
          (resTopRelabel e (resTrivialRelabel e)) n).hom
        ≫ splitDeltaSq C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) ⊤ n
      = splitDeltaSq C₂ c₂ ⊤ n
          ≫ (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
              (resTopRelabel e φ.symm) (n + 2)).hom := by
  -- δ² = δ₂ ∘ δ₁, glued from the two per-SES naturality squares and the `eqToHom` square.
  simp only [splitDeltaSq]
  rw [reassoc_of% (splittingSes1_top_δ_naturality e n),
    reassoc_of% (splittingSes2_top_δ_naturality e C₂ c₂ C₁ φ (n + 1)),
    tateCohomologyIsoOfCompatiblePair_eqToHom_naturality e (resTopRelabel e φ.symm)
      (show (n + 1) + 1 = n + 2 by ring)]
  simp only [Category.assoc]

end TateCohomology
