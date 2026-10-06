/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.TateNakayama.SplittingModuleGroupIso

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

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace CFT.TateNakayama

variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
  [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]
variable (e : G₁ ≃* G₂)
variable (C₂ : Rep ℤ G₂) (c₂ : cocycles₂ C₂)
variable (C₁ : Rep ℤ G₁) (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)

open CFT.Foundations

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
  -- The two per-SES δ-naturality squares chain over the shared middle object
  -- `I_G`; the `eqToHom` glue transports `(n+1)+1 = n+2` through the target iso.
  -- Because the two `TateCohomology.δ`s of `splitDeltaSq` compose only up to a defeq of the
  -- middle object presentations, the assembly is done in term mode (checked at
  -- default transparency) rather than by `rw`/`slice` (which recheck at the
  -- restrictive `instances` transparency and reject the defeq).
  simp only [splitDeltaSq]
  set T := (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
    (resTopRelabel e (resTrivialRelabel e)) n).hom with hT
  set Cout := (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
    (resTopRelabel e φ.symm) (n + 2)).hom with hCout
  set d1g1 := TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G₁).subtype).2
    (splittingSes1_shortExact (G := G₁))) n with hd1g1
  set d1g2 := TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G₂).subtype).2
    (splittingSes1_shortExact (G := G₂))) n with hd1g2
  set d2g1 := TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G₁).subtype).2
    (splittingSes2_shortExact C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ))) (n + 1) with hd2g1
  set d2g2 := TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G₂).subtype).2
    (splittingSes2_shortExact C₂ c₂)) (n + 1) with hd2g2
  set A := (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
    (resTopRelabel e (splitAugIdealGroupIso e)) (n + 1)).hom with hA
  set C' := (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
    (resTopRelabel e φ.symm) ((n + 1) + 1)).hom with hC'
  set e1 := eqToHom (show tateCohomology
      (Rep.res (⊤ : Subgroup G₁).subtype C₁) ((n + 1) + 1)
      = tateCohomology (Rep.res (⊤ : Subgroup G₁).subtype C₁) (n + 2)
      by congr 1; ring) with he1
  set e2 := eqToHom (show tateCohomology
      (Rep.res (⊤ : Subgroup G₂).subtype C₂) ((n + 1) + 1)
      = tateCohomology (Rep.res (⊤ : Subgroup G₂).subtype C₂) (n + 2)
      by congr 1; ring) with he2
  have h1 : T ≫ d1g1 = d1g2 ≫ A := splittingSes1_top_δ_naturality e n
  have h2 : A ≫ d2g1 = d2g2 ≫ C' := splittingSes2_top_δ_naturality e C₂ c₂ C₁ φ (n + 1)
  have h3 : C' ≫ e1 = e2 ≫ Cout :=
    tateCohomologyIsoOfCompatiblePair_eqToHom_naturality e (resTopRelabel e φ.symm)
      (show (n + 1) + 1 = n + 2 by ring)
  exact
    (Category.assoc T d1g1 (d2g1 ≫ e1)).symm.trans <|
    (congrArg (· ≫ d2g1 ≫ e1) h1).trans <|
    (Category.assoc d1g2 A (d2g1 ≫ e1)).trans <|
    (congrArg (d1g2 ≫ ·)
      ((Category.assoc A d2g1 e1).symm.trans <|
        (congrArg (· ≫ e1) h2).trans <|
        (Category.assoc d2g2 C' e1).trans <|
        congrArg (d2g2 ≫ ·) h3)).trans <|
    (congrArg (d1g2 ≫ ·) (Category.assoc d2g2 e2 Cout).symm).trans
    (Category.assoc d1g2 (d2g2 ≫ e2) Cout).symm

end CFT.TateNakayama
