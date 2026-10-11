/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PosFunctorialitySquares

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.EvalCupModuleCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepPrimeToPTorsion


/-!
# Part 10: the pos (`i ≥ 2`) `θ`-level pairing compatibility square for `q`

Task `dual-5-2-2-4-5-1` — the positive-degree (`i ≥ 2`, swapped pairing) analog of
the nonpos child `dual-5-1-2-4-2`.  This is the swapped-orientation profinite
`θ`-level pairing compatibility square for the quotient map
`q : A ⟶ A ⧸ T_{p'}` (blueprint `dual:ii-content` Step 3,
`cor:profinite-cup-pairing-swapped`, `prop:profinite-cup-compat` functoriality in
the module variable).

## Main declaration (namespace `TateCohomology`)

* `TateCohomology.thetaGeTwoCts_qStar_compat` — the commuting square identifying, at
  the `θ`-level for `i ≥ 2`, the pairing value of `q*φ` against a target class `w`
  on the `A` side with the value of `φ` against `q_* w` on the `A ⧸ T_{p'}` side:

      ⟨ q*φ , w ⟩_A  =  ⟨ φ , q_* w ⟩_{A/T'} .

  The capstone `dual-5-2-2-4-5-2` restricts this to `p`-primary components.

## Reuse

The whole mathematical content is inherited, at the *swapped* orientation, from
two already-completed pieces of infrastructure:

* `TateCohomology.profiniteEvalCupSwapped_functoriality`
  (`CFT/Duality/PosFunctorialitySquares.lean`) — the module-variable naturality of
  the swapped profinite evaluation cup along a coefficient map `h : X ⟶ Y`, pos
  bidegree `(i, 2-i)` (positive Hom-factor first, negative module-factor second).
  Instantiated at `h = quotientMap p hp A`, so the Hom-side leg is the
  contravariant pullback `(pre q)_* = qStar` (via `precompHomRep_eq_pre`) and the
  `A`-side leg is the covariant `q_* = tateProfiniteMap`.
* `TateCohomology.thetaGeTwoCts_eq_invG_swappedCup`
  (`CFT/Duality/TopologicalPairingSwappedBridge.lean`, `dual-5-2-2-3-1-1`) — the
  whole-group pos swapped-cup `θ`-bridge `θᵢ x w = inv_G(cupSwapped(x ⊗ w))`,
  which turns the `θ`-level identity into the cup naturality square in `H²(G,C)`.

The target-side incarnation transport is `eTgt_tateProfiniteProfiniteGrpMap`
(`CFT/Duality/GeneralBijectivityPosPrimary.lean`): the `ProfiniteGrp`-level
functoriality morphism `tateProfiniteProfiniteGrpMap q (2-i)` corresponds, through
the projection-compatible incarnations `eTgtA`/`eTgtQ`, to the `ModuleCat`-level
`tateProfiniteMap A (A ⧸ T_{p'}) q (2-i)` (`profinite-cohom:tate-les`).

Faithful to `blueprint.tex` `dual:ii-content` Step 3,
`cor:profinite-cup-pairing-swapped` at `i ≥ 2`.  Fully general in `A` (no torsion
hypothesis).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ClassFieldTheory
  ContinuousCohomology
open scoped TensorProduct

namespace TateCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- `A ⧸ T_{p'}` inherits `Module.Finite ℤ` on the `Rep`-carrier coercion (the
`ProfiniteGrp`/duality API demands the coercion form `Module.Finite ℤ ↑(A/T')`,
not only the `.V` form supplied by `quotientByPrimeToPTorsion_finiteModule`). -/
instance instModuleFiniteQuotientByPrimeToPTorsion (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)
    [Module.Finite ℤ A] : Module.Finite ℤ (quotientByPrimeToPTorsion p hp A) := by
  -- `quotientByPrimeToPTorsion_finiteModule` needs the `A.hV2`-pinned finiteness
  -- (`homRep_finite_hV2`); the conclusion is bridged back across the `Module ℤ`
  -- diamond through `AddGroup.FG` (diamond-agnostic).
  have := homRep_finite_hV2 A
  exact moduleFinite_of_addGroupFG _
    (addGroupFG_of_moduleFinite (quotientByPrimeToPTorsion_finiteModule p hp A))

/-- **Pos (`i ≥ 2`, swapped pairing) `θ`-level pairing compatibility square for the
quotient map `q : A ⟶ A ⧸ T_{p'}`** (blueprint `dual:ii-content` Step 3,
`cor:profinite-cup-pairing-swapped`, `prop:profinite-cup-compat` functoriality in
the module variable).

For a finitely generated discrete `A`, a formation module `C`, `p` prime, and
`i ≥ 2` (so the `A`-side degree `2 - i ≤ 0`), the pairing value of the pulled-back
coefficient class `q*φ` against a target class `w` on the `A` side equals the
pairing value of `φ` against the pushed-forward class `q_* w` on the
`A ⧸ T_{p'}` side:

    ⟨ q*φ , w ⟩_A  =  ⟨ φ , q_* w ⟩_{A/T'} ,

where `q*` on the coefficient side is `tateProfiniteMap … (qStar p hp A C)` (the
contravariant pullback `Hom(A/T',C) ⟶ Hom(A,C)`) and `q_*` on the `A`-side target
is the `ProfiniteGrp`-level functoriality morphism
`tateProfiniteProfiniteGrpMap (quotientMap p hp A) (2-i)`.

Content: the swapped-cup module-variable naturality
`profiniteEvalCupSwapped_functoriality` (at `h = q`) reduced to `H²(G,C)` via the
whole-group swapped-cup `θ`-bridge `thetaGeTwoCts_eq_invG_swappedCup`, with the
`A`-side target incarnation transported by `eTgt_tateProfiniteProfiniteGrpMap`.
Fully general in `A`.  The capstone `dual-5-2-2-4-5-2` restricts it to `p`-parts. -/
-- blueprint.tex dual:ii-content Step 3 / cor:profinite-cup-pairing-swapped (i ≥ 2)
-- blueprint.tex prop:profinite-cup-compat (ii) (swapped θ-level pairing compat square for q)
-- Length (~45 lines): necessary, and almost all of it is argument plumbing.  The content is
-- already extracted (`profiniteEvalCupSwapped_functoriality`, the θ-bridge
-- `thetaGeTwoCts_eq_invG_swappedCup`, the carrier transport
-- `eTgt_tateProfiniteProfiniteGrpMap`, `precompHomRep_eq_pre`); what is left is
-- instantiating the naturality square at the two swapped cups (≈ 15 lines of explicit
-- degree arguments) and evaluating it on one pure tensor.  No construction is wrong and the
-- strategy is direct (no circularity).
theorem thetaGeTwoCts_qStar_compat (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgtA (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgtQ : Additive ↥(tateProfiniteProfiniteGrp (quotientByPrimeToPTorsion p hp A) (2 - i) hj)
        ≃+ ↥(tateProfinite (quotientByPrimeToPTorsion p hp A) (2 - i)))
    (hTgtπQ : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp (quotientByPrimeToPTorsion p hp A) (2 - i) hj)),
        (tateProfiniteπ (quotientByPrimeToPTorsion p hp A) (2 - i) hj U)
            (eTgtQ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram (quotientByPrimeToPTorsion p hp A) (2 - i) hj
                ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : TateDisc (homRep (quotientByPrimeToPTorsion p hp A) C) i)
    (w : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj)) :
    thetaGeTwoCts A C fmC hCd i hi hj eTgtA hTgtπA
        ((tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
            (qStar p hp A C) i).hom x) w
      = thetaGeTwoCts (quotientByPrimeToPTorsion p hp A) C fmC hCd i hi hj eTgtQ hTgtπQ
          x (Additive.ofMul
              ((tateProfiniteProfiniteGrpMap (quotientMap p hp A) (2 - i) hj)
                (Additive.toMul w))) := by
  classical
  have hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2 := by
    rw [show i + (2 - i) = 2 from by ring]
  -- The `A`-side target incarnation transport: `eTgtQ (q_* w) = q_* (eTgtA w)`.
  have hcarrier :
      eTgtQ (Additive.ofMul
          ((tateProfiniteProfiniteGrpMap (quotientMap p hp A) (2 - i) hj) (Additive.toMul w)))
        = (tateProfiniteMap A (quotientByPrimeToPTorsion p hp A) (quotientMap p hp A)
            (2 - i)).hom (eTgtA w) :=
    eTgt_tateProfiniteProfiniteGrpMap (quotientMap p hp A) (2 - i) hj eTgtA hTgtπA eTgtQ hTgtπQ w
  -- The swapped-cup module-variable naturality square along `q`.
  have heng := profiniteEvalCupSwapped_functoriality
    (X := A) (Y := quotientByPrimeToPTorsion p hp A) C (quotientMap p hp A) i (2 - i)
    (by omega) (by omega) (by omega)
    (ContinuousCohomology.profiniteCupSwapped (homRep A C) A C (groupCohomology.evalPairing A C)
      i (2 - i)
      (by omega) (by omega) (by omega))
    (ContinuousCohomology.profiniteCupSwapped (homRep (quotientByPrimeToPTorsion p hp A) C)
      (quotientByPrimeToPTorsion p hp A) C
      (groupCohomology.evalPairing (quotientByPrimeToPTorsion p hp A) C) i (2 - i)
      (by omega) (by omega) (by omega))
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep A C) A C
      (groupCohomology.evalPairing A C) i (2 - i)
      (by omega) (by omega) (by omega))
    (isProfiniteEvalCupPairing_profiniteCupSwapped (homRep (quotientByPrimeToPTorsion p hp A) C)
      (quotientByPrimeToPTorsion p hp A) C
      (groupCohomology.evalPairing (quotientByPrimeToPTorsion p hp A) C) i (2 - i)
      (by omega) (by omega) (by omega))
  -- Evaluate the naturality square on the pure tensor `x ⊗ eTgtA w`.
  have hcupeq := congrArg (fun t => ModuleCat.Hom.hom t
      ((x ⊗ₜ[ℤ] eTgtA w :
        ↑(MonoidalCategory.tensorObj
            (tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i)
            (tateProfinite A (2 - i)))))) heng
  simp only [ModuleCat.comp_apply] at hcupeq
  -- Reduce both `θ`-values to `inv_G` of the swapped cup and identify `qStar = (pre q)_*`.
  apply QModZd.equiv.injective
  rw [thetaGeTwoCts_eq_invG_swappedCup A C fmC hCd i hi hj eTgtA hTgtπA hdeg
        ((tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
            (qStar p hp A C) i).hom x) w,
      thetaGeTwoCts_eq_invG_swappedCup (quotientByPrimeToPTorsion p hp A) C fmC hCd i hi hj
        eTgtQ hTgtπQ hdeg x
        (Additive.ofMul
          ((tateProfiniteProfiniteGrpMap (quotientMap p hp A) (2 - i) hj) (Additive.toMul w)))]
  rw [qStar, precompHomRep_eq_pre]
  simp only [TateDisc.equiv_apply, ModuleCat.comp_apply, hcarrier]
  exact congrArg (fun z => invG C fmC hCd (ModuleCat.Hom.hom (eqToHom hdeg) z)) hcupeq

end TateCohomology
