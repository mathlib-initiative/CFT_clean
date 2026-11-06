/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerCodomainBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposLayerNatural


/-!
# STEP B factor `f3` — codomain-square compatibility (`class-formations-10-1-2-2-5-2`)

This module proves the **codomain-square commutation** consumed by STEP B's final
assembly (`class-formations-10-1-2-2-6`): the A-side dualisation factor `f3`
(`cofinalNonposASideFactor`, `NakayamaTateNonposLayerNatural.lean`) of the per-`U`
cofinal degree-`0` Nakayama–Tate `MulEquiv`
`cofinalHomSideNonposLayerPontryaginEquiv (Rep.trivial ℤ G ℤ) _ fm 0 (le_refl 0) U hAU`,
post-composed by `cofinalCodomainBridge U hAU`
(`CofinalLayerCodomainBridge.lean`, LANDED by `-5-1`), telescopes to a single
`pontryaginDualLayerCongr` of the A-side collapse iso
`cofinalCodomainCollapseIso U : Ĥ²(G/U, ℤ) ≅ Ĥ²((G/U)/N, (ℤ^U)^N)` followed by the
finite heart's `characterModulePontryaginDualEquiv`/`tnTargetDual` codomain bridge.
So the assembled STEP B target reads as `Additive (Group.Abelianization (G ⧸ U))`.

The proof is pure `MulEquiv` bookkeeping on top of the telescoping law
`pontryaginDualLayerCongr_trans_symm` (`CofinalLayerCodomainBridge.lean`): both
`cofinalNonposASideFactor` and `cofinalCodomainBridge` are built from
`pontryaginDualLayerCongr` of an explicit layer iso, so `f3.trans
(cofinalCodomainBridge)` collapses to `(pontryaginDualLayerCongr
(cofinalCodomainCollapseIso U)).trans (finite codomain bridge)`.

No new axioms; `A = ℤ`, `i = 0` exact.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology ContinuousCohomology

namespace ClassFieldTheory


variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **A-side collapse iso for STEP B's `f3` codomain square.**  The single layer
iso `Ĥ²(G/U, ℤ) ≅ Ĥ²((G/U)/N, (ℤ^U)^N)` (`N = U.map (mk' U)`) obtained by
telescoping the `Ĥ² ↔ H²` comparison of `cofinalCodomainBridge`'s `eCoh` (read
backwards, via `trivialQuotInvIso` for the `(ℤ)^U ≅ ℤ` collapse) with the A-side
dualisation iso `e3` of `cofinalNonposASideFactor` (Noether-III collapse
`tateCohomologyIsoOfCompatiblePair` + `Ĥ² ↔ H²` + degree relabel).  Reconstructs
`eCoh.symm ≪≫ e3` from the two source `let`s so it is definitionally the composite
that `pontryaginDualLayerCongr_trans_symm` produces. -/
-- blueprint.tex tn:nakayama-tate, foundations:H-2-ab (f3 codomain A-side collapse iso)
noncomputable def cofinalCodomainCollapseIso (U : OpenNormalSubgroup G) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2
      ≅ (_root_.tateCohomologyFunctor (2 - (0 : ℤ))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) := by
  -- Length (PORT_STANDARD rule 7, 43 lines): necessary — the body deliberately re-states the
  -- two `let`-chains of `cofinalCodomainBridge` (`eCoh`) and `cofinalNonposASideFactor` (`e3`)
  -- verbatim so the composite is the one `pontryaginDualLayerCongr_trans_symm` produces; most
  -- lines are instance `haveI`s the types need.  No lemma to extract; the construction-level fix
  -- (name `eCoh`/`e3` as defs in their modules) is not needed now that the four wrappers are
  -- `implicit_reducible` (seamcheck: consumer needs only Mathlib's `groupCohomology.functor`).
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  haveI : Finite ↥(tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2) :=
    TateCohomology.finite_tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2
  haveI := neZero_twoSubToNat (le_refl (0 : ℤ))
  have hdeg2 : (((2 - (0 : ℤ)).toNat : ℤ)) = 2 - 0 := Int.toNat_of_nonneg (by omega)
  haveI hN : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  -- `eCoh` reconstructed from `cofinalCodomainBridge` (-5-1).
  let c1 : (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)
      ≅ groupCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2 :=
    (groupCohomology.functor ℤ (G ⧸ (U : Subgroup G)) 2).mapIso
      (trivialQuotInvIso (U : Subgroup G))
  let eCoh : (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)
      ≅ tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2 :=
    c1 ≪≫ (TateCohomology.tateCohomologyIsoGroupCohomology
             (Zrep (G := G ⧸ (U : Subgroup G))) 2).symm
  -- `e3` reconstructed from `cofinalNonposASideFactor` (`f3`, at `i = 0`).
  let aIso :=
    TateCohomology.tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G) (U : Subgroup G)
        (le_refl _)).symm
      (TateCohomology.infTransCoeffIso (Rep.trivial ℤ G ℤ) (U : Subgroup G)
        (U : Subgroup G) (le_refl _)) (2 - (0 : ℤ))
  let hcast :
      tateCohomology (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
          (((2 - (0 : ℤ)).toNat : ℤ))
        ≅ tateCohomology (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
            (2 - (0 : ℤ)) :=
    eqToIso (by rw [hdeg2])
  let e3 : (finiteLayerSystem (Rep.trivial ℤ G ℤ) (2 - (0 : ℤ)).toNat).obj (Opposite.op U)
      ≅ (_root_.tateCohomologyFunctor (2 - (0 : ℤ))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))) :=
    (TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G)) (2 - (0 : ℤ)).toNat).symm
      ≪≫ hcast ≪≫ aIso.symm
  exact eCoh.symm ≪≫ e3

-- Transparent wrapper (`PORT_STANDARD.md` §5): the composite `eCoh.symm ≪≫ e3` of
-- known layer isos.  See
-- `dashboard/definitions/ClassFieldTheory.cofinalCodomainCollapseIso.json`.
attribute [implicit_reducible] cofinalCodomainCollapseIso

/-- **STEP B `f3` residual codomain bridge.**  Bundled RHS of the codomain-square
commutation: the A-side collapse iso `cofinalCodomainCollapseIso U` dualised, then
the finite heart's codomain bridge (`characterModulePontryaginDualEquiv` +
`tnTargetDual (G := G ⧸ U)`), landing on `Additive (Group.Abelianization (G ⧸ U))`.  As a
`def` (finiteness `haveI` in the body) its *type* mentions no `tateCohomology`, so it
stays globally well-formed and matches the codomain of `cofinalNonposASideFactor`. -/
-- blueprint.tex tn:nakayama-tate, foundations:H-2-ab (f3 residual codomain bridge)
noncomputable def cofinalCodomainBridgeResidual (U : OpenNormalSubgroup G)
    (_hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G)) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    PontryaginDual (Multiplicative
        ↥((_root_.tateCohomologyFunctor (2 - (0 : ℤ))).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ)
                (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))))
      ≃* Multiplicative (Additive (Group.Abelianization (G ⧸ (U : Subgroup G)))) := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  haveI : Finite ↥(tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2) :=
    TateCohomology.finite_tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2
  exact (pontryaginDualLayerCongr (cofinalCodomainCollapseIso U)).trans
    ((ContinuousCohomology.characterModulePontryaginDualEquiv
        ↥(tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2)).symm.trans
      (AddEquiv.toMultiplicative
        (ClassFieldTheory.tnTargetDual
          (G := G ⧸ (U : Subgroup G))).toLinearEquiv.toAddEquiv))

-- Transparent wrapper (`PORT_STANDARD.md` §5): `pontryaginDualLayerCongr` of
-- `cofinalCodomainCollapseIso` composed with the fixed codomain tail.  See
-- `dashboard/definitions/ClassFieldTheory.cofinalCodomainBridgeResidual.json`.
attribute [implicit_reducible] cofinalCodomainBridgeResidual

omit [TotallyDisconnectedSpace G] in
/-- **STEP B `f3` codomain-square commutation (`class-formations-10-1-2-2-5-2`).**
The A-side dualisation factor `f3 = cofinalNonposASideFactor (ℤ,0,U)`, post-composed
by `cofinalCodomainBridge U hAU`, telescopes to `cofinalCodomainBridgeResidual U hAU`:
a single `pontryaginDualLayerCongr` of the A-side collapse iso
`cofinalCodomainCollapseIso U`, followed by the finite heart's codomain bridge
(`characterModulePontryaginDualEquiv` reconciliation + `tnTargetDual (G := G ⧸ U)`),
landing on `Additive (Group.Abelianization (G ⧸ U))`.

This is the codomain half of STEP B's final assembly (`-6`): it isolates all the
change-of-group content of `f3` into the single collapse iso, and exhibits the tail
in exactly the `charDual`/`tnTargetDual` shape the finite heart
(`nakayamaTatePontryaginEquiv_zrep_zero_eq_reciprocityIso`) is phrased in. -/
-- blueprint.tex tn:nakayama-tate, foundations:H-2-ab, def:finrec-rec (f3 codomain square)
theorem cofinalNonposASideFactor_trans_cofinalCodomainBridge (U : OpenNormalSubgroup G)
    (hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G)) :
    (cofinalNonposASideFactor (Rep.trivial ℤ G ℤ) 0 (le_refl 0) U).trans
        (cofinalCodomainBridge U hAU)
      = cofinalCodomainBridgeResidual U hAU := by
  classical
  unfold cofinalNonposASideFactor cofinalCodomainBridge cofinalCodomainBridgeResidual
    cofinalCodomainCollapseIso
  -- Both sides are `pontryaginDualLayerCongr` of an explicit layer iso, sharing the
  -- `characterModulePontryaginDualEquiv`/`tnTargetDual` tail; the telescoping law
  -- collapses `f3` and the `cofinalCodomainBridge` dualiser into one.
  exact pontryaginDualLayerCongr_symm_trans_tail _ _ _

end ClassFieldTheory
