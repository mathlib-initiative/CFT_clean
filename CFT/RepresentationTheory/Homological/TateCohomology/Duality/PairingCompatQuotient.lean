/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.EvalCupModuleCompat


/-!
# Part 10: profinite θ-level pairing compatibility square for the quotient map `q`

This module carries Step 2 of the `dual-5-1-2-4` capstone (blueprint.tex
`\label{dual:abstract}` (ii) Step 3, `\label{prop:profinite-cup-compat}` (ii)):
the compatibility of the **profinite Tate duality pairing** `dualityPairing`
with the quotient map `q : A ⟶ A ⧸ T_{p'}`, in the regime `i ≤ 0` (so the
`A`-side degree `2 - i ≥ 2`).

## Main declaration (namespace `TateCohomology`)

* `TateCohomology.dualityPairing_qStar_compat` — for a finitely generated discrete
  `A : Rep ℤ G`, formation module `C`, and `i ≤ 0`, the adjunction

      ⟨q* φ, y⟩_A = ⟨φ, q_* y⟩_{A/T'}

  where `q* = tateProfiniteMap … (qStar p hp A C) i` is the coefficient-side
  functoriality (source → target `Hom(A/T',C) → Hom(A,C)`) and
  `q_* = tateProfiniteMap … (quotientMap p hp A) (2-i)` is the `A`-side
  functoriality (`A → A/T'`).

## Route / reuse

`dualityPairing A C … x y = invG C (cup(x ⊗ y))` for any profinite evaluation cup
(`dualityPairing_eq_invG_cup`, `CFT/Duality/TopologicalDual.lean`), so the
pairing identity reduces to the naturality square of the two evaluation cups.
That square is exactly the coefficient-variable functoriality of the profinite
evaluation cup, already proved as
`TateCohomology.profiniteEvalCup_functoriality`
(`CFT/Duality/TopologicalDual.lean`, two applications of
`ContinuousCohomology.profiniteCup_compat_naturality` through the middle pairing),
instantiated at the module map `h := quotientMap p hp A`.  Its Hom-side leg is
`(MonoidalClosed.pre q).app C`, which is `qStar p hp A C` via
`TateCohomology.precompHomRep_eq_pre` (Step 1, `dual-5-1-2-4-1`).  Composing the
square with the fixed additive invariant map `invG` yields the pairing identity.

Concrete `IsProfiniteEvalCupPairing` cups are produced by
`ContinuousCohomology.exists_isProfiniteEvalCupPairing` (`p = i ≤ 0`, `q = 2-i ≥ 1`
regime); their first clause supplies the `IsProfiniteCupPairing` characterization
`profiniteEvalCup_functoriality` consumes, and the same cup feeds
`dualityPairing_eq_invG_cup`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ClassFieldTheory ContinuousCohomology
open scoped TensorProduct

namespace TateCohomology

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G) [Module.Finite ℤ A]

/-- **Profinite Tate pairing compatibility square for the quotient map `q`**
(blueprint `prop:profinite-cup-compat` (ii); `dual:abstract` Step 3, `i ≤ 0`).

For a finitely generated discrete `A`, a formation module `C`, and `i ≤ 0` (so
the `A`-side degree `2 - i ≥ 2`), the profinite duality pairing satisfies the
adjunction relating the pairing for `A` and for `A ⧸ T_{p'}`:

    ⟨q* φ, y⟩_A = ⟨φ, q_* y⟩_{A/T'} ,

i.e. pushing the coefficient class `φ ∈ Ĥⁱ(G, Hom(A/T',C))` forward through the
Hom-side pullback `q* = tateProfiniteMap … (qStar p hp A C) i` and pairing with
`y ∈ Ĥ²⁻ⁱ(G, A)` equals pairing `φ` directly with the pushforward of `y` along
`q_* = tateProfiniteMap … (quotientMap p hp A) (2-i)` on the `A`-side.

Proof: `dualityPairing = invG ∘ cup` for any profinite evaluation cup
(`dualityPairing_eq_invG_cup`), so the identity reduces to the coefficient-side
naturality square of the two evaluation cups `profiniteEvalCup_functoriality`
(`h := quotientMap p hp A`), whose Hom-side leg `(pre q).app C` is `qStar` by
`precompHomRep_eq_pre` (`dual-5-1-2-4-1`).  Applying the square to the pure
tensor `φ ⊗ y` and composing with the fixed additive `invG` gives the result. -/
-- blueprint.tex prop:profinite-cup-compat (ii) / dual:abstract (ii) Step 3
-- (profinite pairing compat square for q, i ≤ 0)
theorem dualityPairing_qStar_compat
    [Module.Finite ℤ (quotientByPrimeToPTorsion p hp A)]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (x : ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i))
    (y : ↥(tateProfinite A (2 - i))) :
    dualityPairing A C fmC hCd i hi
        (ModuleCat.Hom.hom
          (tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
            (qStar p hp A C) i) x) y
      = dualityPairing (quotientByPrimeToPTorsion p hp A) C fmC hCd i hi
          x (ModuleCat.Hom.hom
              (tateProfiniteMap A (quotientByPrimeToPTorsion p hp A)
                (quotientMap p hp A) (2 - i)) y) := by
  classical
  have hm : (1 : ℤ) ≤ 2 - i := by omega
  have hq : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2 := by
    rw [show i + (2 - i) = (2 : ℤ) from by ring]
  -- Concrete evaluation cups for `A` and for `A ⧸ T_{p'}` (Tate-first regime).
  obtain ⟨cupA, hcupA⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairing
    (homRep A C) A C (groupCohomology.evalPairing A C) i (2 - i) hi hm hq
  obtain ⟨cup', hcup'⟩ := ContinuousCohomology.exists_isProfiniteEvalCupPairing
    (homRep (quotientByPrimeToPTorsion p hp A) C) (quotientByPrimeToPTorsion p hp A) C
    (groupCohomology.evalPairing (quotientByPrimeToPTorsion p hp A) C) i (2 - i) hi hm hq
  -- Reduce both `dualityPairing`s to `invG ∘ cup`.
  rw [dualityPairing_eq_invG_cup A C fmC hCd i hi cupA hcupA hdeg]
  rw [dualityPairing_eq_invG_cup (quotientByPrimeToPTorsion p hp A) C fmC hCd i hi
      cup' hcup' hdeg]
  -- The coefficient-variable naturality square of the two evaluation cups.
  have hnat := profiniteEvalCup_functoriality
    (X := A) (Y := quotientByPrimeToPTorsion p hp A) C (quotientMap p hp A)
    i (2 - i) hi hm hq cupA cup' (hcupA.1 hi hm hq) (hcup'.1 hi hm hq)
  -- Identify the Hom-side leg `(pre q).app C` with `qStar`.
  have hqs : (MonoidalClosed.pre (quotientMap p hp A)).app C = qStar p hp A C := by
    rw [qStar, precompHomRep_eq_pre]
  rw [hqs] at hnat
  -- Apply the categorical square to the pure tensor `x ⊗ y`.
  have happ := congrArg (fun m => ModuleCat.Hom.hom m (x ⊗ₜ[ℤ] y)) hnat
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply, ModuleCat.id_apply] at happ
  -- Compose the cup identity with the degree cast and the fixed additive `invG`.
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, happ]

end TateCohomology
