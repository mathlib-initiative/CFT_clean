/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamZeroRepr


/-!
# Seam route-(1): degree-`0` seam representative at an *arbitrary* layer `W ≤ UT`

blueprint.tex `prop:profinite-cup-compat` (v'-β) / `profinite-cohom:tate-les`
(seam) / `cup:tate`.

This is the layer-parametrized variant of `exists_seamZeroRepr_layerDescent`
(`CompatDeltaBothPosDiscSeamZeroRepr.lean`), needed by the seam route-(1)
chain-Leibniz building block `dual-5-2-2-4-3-compat-lc-3-3-1-4-3-1-2`.  The
original producer *fixes* `W = UT` (`refine ⟨UT, le_rfl, …⟩`); but to intersect
the seam negative datum with the positive `S`-continuity layer we must be able to
read the degree-`0` seam representative at a **common finer** open normal
`W ≤ UT`.  The construction (surjectivity of `homologyπ`, projective lift along
`g^W`, `liftFromProjective` along the mono `f^W`, degree-normalized descent core)
never uses `W = UT` beyond `hWU`, so it goes through verbatim for an arbitrary
`W ≤ UT`.  Both are now instances of the layer-independent
`exists_deflLayerClass_snakeZero`.

Faithful to blueprint `prop:profinite-cup-compat` (v'-β).  No new `sorry`/`axiom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

/-- Element-level unfolding of the `forget₂ (ModuleCat ℤ) Ab` functor on a morphism
(a local copy of the private helper in `CompatDeltaBothPosDiscSeamZeroRepr.lean`). -/
private lemma forget₂Ab_apply' {M N : ModuleCat ℤ} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat ℤ) Ab).map f x = f.hom x := rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **Degree-`0` seam representative + finite-layer descent at a fixed layer
`W ≤ UT`** (layer-parametrized seam route-(1) core).

Same conclusion as `exists_seamZeroRepr_layerDescent`, but with the open normal
`W ≤ UT` supplied as an explicit parameter rather than existentially produced (it
is chosen `= UT` there).  This lets a downstream common-layer assembly read the
seam representative at the *same* layer where the positive `S`-side continuous
cochains are `W`-continuous. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cohom:tate-les (seam) / cup:tate
theorem exists_seamZeroRepr_layerDescent_at
    (T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (UT : Subgroup G))
    (α : tateProfinite T.X₃ 0) :
    ∃ (b'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
          ⟶ Rep.quotientToInvariants T.X₃ (W : Subgroup G))
      (hcb'' : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).d
            0 (0 + 1))
          b'' = 0)
      (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
          ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
      (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
          ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
      (hcb : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
            1 (1 + 1))
          b_conn = 0),
      b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = b'' ∧
      b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
          = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ b_lift ∧
      deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb''
          = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α ∧
      deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn hcb
          = (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU) 0).hom
              (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb'') := by
  -- The layer-independent degree-`0` snake data `exists_deflLayerClass_snakeZero`, read at the
  -- layer `W` (its short exact sequence is `layerShortExact … W hWU`).
  exact exists_deflLayerClass_snakeZero (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU)
    ((tateProfiniteπ T.X₃ 0 le_rfl W).hom α)

end ContinuousCohomology
