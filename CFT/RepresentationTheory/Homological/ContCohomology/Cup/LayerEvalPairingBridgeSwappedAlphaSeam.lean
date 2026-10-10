/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridge


/-!
# Part 10/5/3/3/2: the seam cupAlpha both-positive layer evaluation-pairing bridge

This module supplies the SEAM sub-regime (`m = 1`, so `q = 1`) of the
swapped-orientation cupAlpha bridge
(`dual-5-2-2-4-3-compat-lc-3-3-2-bridgealpha-2`).

At the seam `m = 1` (`m + q = 2` forces `q = 1`) the peel `cupAlpha_layer_peel_seam`
(`CFT/ProfiniteCup/CompatEvalDeltaDivisiblePosLC.lean`) produces — unlike the
`2 ≤ m` branch — the UNswapped, positive-both finite-layer cup

    profiniteLayerCupPos (groupCohomology.dualSC SA C).X₃ SA.X₁ C
      (groupCohomology.evalPairing SA.X₁ C) m q … V

with the dualiser `(groupCohomology.dualSC SA C).X₃ = homRep SA.X₁ C` FIRST at `m = 1`, the
module `SA.X₁` SECOND at `q = 1`, both in POSITIVE degree, and with the PLAIN
evaluation pairing (no braiding). This is already the driver's factor order
(dualiser first, module second), so no graded-commutativity swap is needed at the
seam.

The bridge `profiniteLayerCupPos_evalPairing_bridge` below is the exact
both-positive analogue of the free-side `profiniteLayerCup_evalPairing_bridge`
(`CFT/ProfiniteCup/LayerEvalPairingBridge.lean`).  It reuses that bridge directly
after relating `profiniteLayerCupPos` to the Tate-first `profiniteLayerCup` at a
positive first degree via the comparison isomorphism
`tateCohomologyIsoGroupCohomology` on the first (internal-Hom) factor: because the
first factor is already at positive degree `p ≥ 1`, the two differ only by the
`Ĥ^p ≅ H^p` comparison on that factor, and the carrier bridge `jHom` on the
dualiser factor is threaded on the *same* side as the free bridge.

## Reuse

* `profiniteLayerCup_evalPairing_bridge`, `layerHomFixedRepIso` —
  `ContinuousCohomology.LayerEvalPairingBridge` / `HomLayerFinGenRep`
  (`profinite-cup-10-5-3-3-2`, `-3-3-1`).
* `profiniteLayerCupPos`, `profiniteLayerCup` — `ContinuousCohomology.Basic`
  (`cor:profinite-cup-pairing`).
* `layerUniversalNormsRep`, `layerUniversalNormsSubtype` — `ClassFieldTheory`.

blueprint.tex prop:profinite-cup-compat (ii), cup:delta-both-tate (a)(b),
rem:profinite-cup-fingen
-/

@[expose] public section

open CategoryTheory MonoidalCategory Representation
open TateCohomology (homRep)
open ClassFieldTheory (layerUniversalNormsRep layerUniversalNormsSubtype)

namespace ContinuousCohomology


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (M C : Rep ℤ G) (V : OpenNormalSubgroup G)
  (hVfix : ∀ (m : ↑M) (g : (V.toSubgroup : Subgroup G)), M.ρ g m = m)

set_option linter.unusedSectionVars false in
/-- Definitional unfolding of `profiniteLayerCupPos` as `profiniteLayerCup`
precomposed with the comparison isomorphism `Ĥ^p ≅ H^p` on the first (positive)
factor.  This is exactly the body of the definition
(`CFT/ProfiniteCup/Basic.lean`), extracted as a morphism identity so the seam
bridge can rewrite `profiniteLayerCupPos` into `profiniteLayerCup`. -/
private lemma profiniteLayerCupPos_eq_isoGC_comp_profiniteLayerCup
    (A B D : Rep ℤ G) (φ : A ⊗ B ⟶ D) (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (U : OpenNormalSubgroup G) [NeZero p.toNat] :
    profiniteLayerCupPos A B D φ p q hp hq U
      = MonoidalCategory.tensorHom
          ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants A U.toSubgroup) p.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ p)]))
          (𝟙 (groupCohomology (Rep.quotientToInvariants B U.toSubgroup) q.toNat)) ≫
        profiniteLayerCup A B D φ p q hq (by omega) U :=
  rfl

/-- **The both-positive layer evaluation-cup bridge, seam orientation**
(`dual-5-2-2-4-3-compat-lc-3-3-2-bridgealpha-2`, cohomology level).

For a finitely generated `ℤ`-free discrete `G`-module `M`, a coefficient `C` and
an open normal `V` fixing `M` (`hVfix`), and both degrees positive (`1 ≤ p`,
`1 ≤ q`), the both-positive finite-layer cup
`profiniteLayerCupPos (homRep M C) M C (evalPairing M C) p q … V` — after
restricting its first (internal-Hom) factor along the carrier bridge
`jHom = layerHomFixedRepIso M C V ≫ layerUniversalNormsSubtype (homRep M C) V`
composed with the comparison iso `Ĥ^p ≅ H^p` (`profinite-cup-10-5-3-3-1`) —
equals the block 10-5-2 finite Tate cup over `G ⧸ V` with first carrier
`homRep (M^V) (N_V C)`, second factor `M^V`, target `C^V`, and coefficient
pairing `evalPairing (M^V) (N_V C) ≫ (N_V C ↪ C^V)`, up to the same
`tateCohomologyIsoGroupCohomology`/degree `eqToHom` folds carried by
`profiniteLayerCup` on its positive second factor and target.

This is the exact both-positive analogue of `profiniteLayerCup_evalPairing_bridge`;
at the seam it is instantiated with `M := SA.X₁`, `p := m = 1`, `q = 1`.  Its
right-hand side is literally the right-hand side of the free-side bridge with
`i := p`, `m := q`, so the driver's second summand
`tateCup_layerUniversalNorms_delta_both_eval_pushC` (`p := m`, `q := q - 1`)
re-reads directly through it. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (both-positive finite-layer identification)
-- blueprint.tex cup:delta-both-tate (a) (seam bidegree, both positive)
-- blueprint.tex rem:profinite-cup-fingen (first-factor carrier re-reading)
theorem profiniteLayerCupPos_evalPairing_bridge [Module.Finite ℤ M] [Module.Free ℤ M]
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    [NeZero p.toNat] [NeZero q.toNat] [NeZero (p + q).toNat] :
    MonoidalCategory.tensorHom
          ((tateCohomologyFunctor p).map
              ((layerHomFixedRepIso M C V hVfix).hom ≫
                layerUniversalNormsSubtype (homRep M C) V) ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ p)]) ≫
            (TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (homRep M C) V.toSubgroup) p.toNat).hom)
          (𝟙 (groupCohomology (Rep.quotientToInvariants M V.toSubgroup) q.toNat)) ≫
        profiniteLayerCupPos (homRep M C) M C (groupCohomology.evalPairing M C) p q hp hq V
      = MonoidalCategory.tensorHom
            (𝟙 (tateCohomology
              (homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)) p))
            ((TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants M V.toSubgroup) q.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q)])) ≫
          groupCohomology.tateCup
              (homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))
              (Rep.quotientToInvariants M V.toSubgroup) (Rep.quotientToInvariants C V.toSubgroup)
              (groupCohomology.evalPairing (Rep.quotientToInvariants M V.toSubgroup)
                  (layerUniversalNormsRep C V) ≫
                layerUniversalNormsSubtype C V) p q ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ p + q)]) ≫
              (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants C V.toSubgroup) (p + q).toNat).hom := by
  -- Unfold `profiniteLayerCupPos` into `profiniteLayerCup` precomposed with the
  -- first-factor comparison iso `κ = isoGC.inv ≫ eqToHom`, then combine the two
  -- first-factor tensor legs into a single composite `F ≫ κ`.
  rw [profiniteLayerCupPos_eq_isoGC_comp_profiniteLayerCup (homRep M C) M C
    (groupCohomology.evalPairing M C) p q hp hq V, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  -- The first factor collapses: `map jHom ≫ eqToHom ≫ isoGC.hom ≫ isoGC.inv ≫ eqToHom`
  -- `= map jHom` (`isoGC.hom ≫ isoGC.inv = 𝟙`, and the two degree casts cancel).
  conv_lhs =>
    simp only [Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  -- Now the left-hand side is exactly the free-side bridge's left-hand side.
  exact profiniteLayerCup_evalPairing_bridge M C V hVfix p q hq (by omega)

end ContinuousCohomology
