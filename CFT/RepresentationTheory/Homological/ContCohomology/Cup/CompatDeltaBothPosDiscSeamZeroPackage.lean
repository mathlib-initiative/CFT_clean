/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamZeroRepr

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat


/-!
# Seam route-(1): assemble the level-`W` `Ĥ⁰` seam representative package

blueprint.tex `prop:profinite-cup-compat` (v'-β) / `profinite-cohom:tate-les`
(seam) / `cup:tate`.

This is the final assembly building block `dual-5-2-2-4-3-compat-lc-3-3-1-4-3-1-1-3`
of the `m = 1` seam route-(1) task `…-4-3-1-1`.  It is the seam (Tate degree-`0`)
analog of `negConn_eq_tateProfiniteπ_tateProfiniteδ`
(`CompatDeltaBothPosDiscStage2NegFactor.lean`): it packages the degree-`0` seam
representative + finite-layer descent of `…-1-1-2`
(`exists_seamZeroRepr_layerDescent`) into the existential output consumed by
`…-4-3-1-2`/`…-4-3-1-3`, together with the two class identifications:

* **`class(b'') = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α`** (directly from `…-1-1-2`);
* **the whole-group `H¹` connecting identification**

      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁ W) 1).hom
        ≫ colimit.ι (finiteLayerSystem T.X₁ 1) (Opposite.op W)
        ≫ eqToHom (tateProfinite_of_pos T.X₁ 1 (by norm_num)).symm
      applied to  deflLayerClass (Rep.quotientToInvariants T.X₁ W) 1 b_conn hcb
        =  (tateProfiniteδSeam T hT UT hT₁ hT₂ hT₃).hom α .

## SPEC CORRECTION (π → ι at the degree-`1` target)

The parent `…-4-3-1-1` deliverable wrote the second identification as
`class(b_conn) = (tateProfiniteπ T.X₁ 1 …).hom (δSeam α)`.  That is **ill-typed**:
`tateProfiniteπ A i (hi : i ≤ 0) U` (`CFT/ProfiniteCohomology/Tate.lean:494`)
requires `i ≤ 0`, and `1 ≤ 0` is false — the profinite Tate object at degree `1`
is `H¹`, a filtered **colimit** over the finite layers (`finiteLayerSystem T.X₁ 1`),
NOT an inverse limit.  The correct statement uses the degree-`1` colimit inclusion
`colimit.ι (finiteLayerSystem T.X₁ 1) (op W)` bridged by
`tateCohomologyIsoGroupCohomology … 1`, i.e. exactly the composite appearing in the
definition of `tateProfiniteδSeam` (`TateLES.lean:1642`).  This is the whole-group
form the descent task `…-4-3-1-3` actually needs.

## Route

The whole-group `H¹` identification is obtained by rewriting
`deflLayerClass … b_conn` via the finite-layer descent of `…-1-1-2`
(`= TateCohomology.δ(layer W) 0 (class b'')`), then `class b'' = π_W α`, and finally applying
the seam layer factorization `tateProfiniteδSeam_peel` (`…-1-1-1`, `Compat.lean`),
which is exactly `tateProfiniteδSeam T` in its `W`-factored composite form
`π_W ≫ TateCohomology.δ(layer W) 0 ≫ (H¹ iso) ≫ colimit.ι_W ≫ eqToHom`.

Faithful to blueprint `prop:profinite-cup-compat` (v'-β).  No new `sorry`/`axiom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped Classical in
omit [TotallyDisconnectedSpace G] in
/-- **Level-`W` `Ĥ⁰` seam representative package (seam route-(1) assembly).**

For `T : ShortComplex (Rep ℤ G)` short exact with trivializing `UT` and
`α : tateProfinite T.X₃ 0`, there is an open normal `W ≤ UT` and level-`W`
`completeStandardComplex ℤ (G ⧸ W)` cochain data `(b'', b_lift, b_conn)` — a
degree-`0` seam cocycle `b''` for `α`, a lift `b_lift` of `b''` along `g^W`, and a
connecting cochain `b_conn` for `∂ b_lift` along `f^W` — such that

* `deflLayerClass (Rep.quotientToInvariants T.X₃ W) 0 b'' = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α`,
* the whole-group `H¹` connecting identification

      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁ W) 1).hom
        ≫ colimit.ι (finiteLayerSystem T.X₁ 1) (op W)
        ≫ eqToHom (tateProfinite_of_pos T.X₁ 1 _).symm
      applied to  deflLayerClass (Rep.quotientToInvariants T.X₁ W) 1 b_conn
        =  (tateProfiniteδSeam T hT UT hT₁ hT₂ hT₃).hom α .

Seam analog of `negConn_eq_tateProfiniteπ_tateProfiniteδ`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cohom:tate-les (seam) / cup:tate
theorem exists_seamZeroRepr_package
    (T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (α : tateProfinite T.X₃ 0) :
    ∃ (W : OpenNormalSubgroup G) (_hWU : (W : Subgroup G) ≤ (UT : Subgroup G))
      (b'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
          ⟶ Rep.quotientToInvariants T.X₃ (W : Subgroup G))
      (hcb'' : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex
              (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).d 0 (0 + 1))
              b'' = 0)
      (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
          ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
      (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
          ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
      (hcb : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex
              (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 1 (1 + 1))
              b_conn = 0),
      b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = b'' ∧
      b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
          = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ b_lift ∧
      deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb''
          = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α ∧
      ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1).hom
          ≫ colimit.ι (finiteLayerSystem T.X₁ 1) (Opposite.op W)
          ≫ eqToHom (tateProfinite_of_pos T.X₁ 1 (by norm_num)).symm).hom
        (deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn hcb)
      = (tateProfiniteδSeam T hT UT hT₁ hT₂ hT₃).hom α := by
  classical
  obtain ⟨W, hWU, b'', hcb'', b_lift, b_conn, hcb, hbg, hbf, hd1, hd2⟩ :=
    exists_seamZeroRepr_layerDescent T hT UT hT₁ hT₂ hT₃ α
  refine ⟨W, hWU, b'', hcb'', b_lift, b_conn, hcb, hbg, hbf, hd1, ?_⟩
  -- Whole-group `H¹` connecting identification: rewrite the connecting class via
  -- the finite-layer descent (`hd2`), the `Ĥ⁰` class identification (`hd1`), and
  -- the seam layer factorization of `tateProfiniteδSeam` (`tateProfiniteδSeam_peel`).
  rw [hd2, hd1, tateProfiniteδSeam_peel T hT UT hT₁ hT₂ hT₃ W hWU]
  -- BUMP (Mathlib v4.36): the `simp only` now closes the goal; the former explicit `rfl`
  -- is redundant.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]

end ContinuousCohomology
