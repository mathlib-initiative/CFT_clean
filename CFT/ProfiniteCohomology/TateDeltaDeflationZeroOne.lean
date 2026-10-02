/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateDeltaDeflationNegOne
import CFT.ProfiniteCohomology.FiniteLayers
import CFT.ProfiniteCohomology.DeflationH0Seam

/-!
# The degree-`0/1` clause of Tate-δ change-of-group (`0 → 1` assembly)

The change-of-group deflation `deflation A P i` (`Deflation.lean`) is defined only
for `i ≤ 0`, and the deflation δ-naturality square `tateδ_comp_deflation`
(`TateDeltaDeflationNegOne.lean`) covers only `i ≤ -1`.  The `0 → 1` boundary is
asymmetric: at degree `0` the source `Ĥ⁰` is the *modified* Tate `H⁰` and the
change-of-group map down to `G ⧸ P` is the degree-`0` deflation
`deflationTateZero`; at degree `1` the natural change-of-group map is
**inflation** `Ĥ¹(G ⧸ P, A^P) ⟶ Ĥ¹(G, A)` (going *up*, `G ⧸ P → G`), not a
`deflation` (which does not exist at degree `1`).

This module supplies:

* `tateInflationTateOne A P : Ĥ¹(G ⧸ P, A^P) ⟶ Ĥ¹(G, A)` — the degree-`1` Tate
  inflation at the general-finite-group level, defined by transporting the
  ordinary group-cohomology inflation `canonicalInf A P 1`
  (`FiniteLayers.lean`) across the comparison iso
  `tateCohomologyIsoGroupCohomology _ 1` (`Ĥ¹ ≅ H¹`).  It is the general-finite
  analogue of the topological layer map `tateInflationMapH1`
  (`TateSeamH1System.lean`, over `ℤ`), specialised here to the pair `⊥ ≤ P` /
  `A ↦ A^P` over `G ⧸ P → G`.

* `tateδ_comp_deflationTateZero_inflation` — the degree-`0/1` "deflate–boundary
  –inflate" identity

    `tateδ hT 0 = deflationTateZero T.X₃ P ≫ tateδ hT' 0 ≫ tateInflationTateOne T.X₁ P`

  connecting `δ` over `G` and over `G ⧸ P`.

This is `profinite-cohom-tatedelta-deg01-square`.
-/

universe u

open CategoryTheory Rep Representation CategoryTheory.Limits

namespace CFT.ProfiniteCohomology

open CFT.Foundations

section TateDeltaDeflationZeroOne

-- `Fintype` out of `[Finite]`: the source carried a section-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `TateDeltaDeflationNegOne.lean`).
private noncomputable local instance instFintypeOfFiniteTateDeltaDeflZeroOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k : Type u} [CommRing k]
variable {G : Type u} [Group G] [Finite G]
  {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
  (P : Subgroup G) [P.Normal] [Finite P]
  (hT' : (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).ShortExact)

/-- **The degree-`1` Tate inflation map** `Ĥ¹(G ⧸ P, A^P) ⟶ Ĥ¹(G, A)` at the
general-finite-group level, defined by transporting the ordinary group-cohomology
inflation `canonicalInf A P 1 : H¹(G ⧸ P, A^P) ⟶ H¹(G, A)` (`FiniteLayers.lean`)
across the comparison isomorphism `tateCohomologyIsoGroupCohomology _ 1`
(`Ĥ¹ ≅ H¹`, `Tate.lean`).

This is the general-finite analogue of the topological layer inflation map
`tateInflationMapH1` (`TateSeamH1System.lean`, over `ℤ`), which is the
change-of-group map the `0 → 1` boundary consumes (going *up*, `G ⧸ P → G`,
since no `deflation` exists at degree `1`). -/
-- blueprint.tex profinite-cohom:tate-les (Ĥ¹ change-of-group: inflation)
-- blueprint.tex foundations:tate-les (Ĥ¹ ≅ H¹, n = 1)
noncomputable def tateInflationTateOne (A : Rep k G) (P : Subgroup G) [P.Normal] :
    tateCohomology (Rep.quotientToInvariants A P) (1 : ℤ) ⟶
      tateCohomology A (1 : ℤ) :=
  (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A P) 1).hom
    ≫ canonicalInf A P 1
    ≫ (tateCohomologyIsoGroupCohomology A 1).inv

-- `rw [reassoc_of% hseam']` must unify across the
-- `Rep.quotientToInvariants T.X₃ P ≡ (T.map (quotientToInvariantsFunctor k P)).X₃` object seam
-- (`tasks/sources/BUMP.md` §A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Degree-`0/1` clause** of Tate-δ change-of-group: the "deflate–boundary
–inflate" identity connecting the Tate connecting map `tateδ` over `G` and over
`G ⧸ P` at degrees `0 → 1`.  The source change-of-group leg (degree `0`) is the
degree-`0` deflation `deflationTateZero` (down, `G → G ⧸ P`); the target leg
(degree `1`) is the Tate inflation `tateInflationTateOne` (up, `G ⧸ P → G`).

This is the `0 → 1` boundary clause missing from `tateδ_comp_deflation` (which
covers only `i ≤ -1`); the asymmetry is the norm-cokernel bridge across the
`-1 → 0 → 1` seam. -/
-- blueprint.tex profinite-cohom:tate-les (δ change-of-group, 0 → 1 clause)
-- blueprint.tex foundations:tate-les
theorem tateδ_comp_deflationTateZero_inflation :
    TateCohomology.δ hT 0
      = deflationTateZero T.X₃ P
          ≫ TateCohomology.δ hT' 0
          ≫ tateInflationTateOne T.X₁ P := by
  -- `tateH0ToTateZero T.X₃ : H⁰(G,X₃) ↠ Ĥ⁰(G,X₃)` is an epimorphism
  -- (`tateTyingExactRight`), so it suffices to prove the identity after
  -- precomposing by it.
  have : Epi (CFT.Foundations.tateH0ToTateZero T.X₃) := (tateTyingExactRight T.X₃).2
  refine (cancel_epi (CFT.Foundations.tateH0ToTateZero T.X₃)).mp ?_
  -- LHS: the degree-0 seam compatibility of `tateδ` (`tateH0ToTateZero_comp_tateδ`)
  -- turns the Tate connecting map into the ordinary `groupCohomology.δ` transported
  -- by `(Ĥ¹ ≅ H¹).inv`.
  have hlhs : CFT.Foundations.tateH0ToTateZero T.X₃ ≫ TateCohomology.δ hT 0
      = groupCohomology.δ hT 0 1 rfl ≫ (tateCohomologyIsoGroupCohomology T.X₁ 1).inv :=
    CFT.Foundations.tateH0ToTateZero_comp_tateδ hT
  -- RHS: push `tateH0ToTateZero T.X₃` through `deflationTateZero` (child -1),
  -- apply the same seam compatibility on the `G ⧸ P` leg, unfold
  -- `tateInflationTateOne` and cancel the `(Ĥ¹ ≅ H¹).inv ≫ .hom` legs, then finish
  -- with the ordinary group-cohomology inflation δ-naturality at `0 → 1` (child -2).
  have hrhs : CFT.Foundations.tateH0ToTateZero T.X₃
        ≫ (deflationTateZero T.X₃ P ≫ TateCohomology.δ hT' 0
            ≫ tateInflationTateOne T.X₁ P)
      = groupCohomology.δ hT 0 1 rfl ≫ (tateCohomologyIsoGroupCohomology T.X₁ 1).inv := by
    -- Child -1's seam square (natural `fixedRep` form), matching the `A^P`
    -- coefficient of `deflationH0`/`tateH0ToTateZero`/`tateInflationTateOne`.
    have hd1 :
        CFT.Foundations.tateH0ToTateZero T.X₃ ≫ deflationTateZero T.X₃ P
        = deflationH0 T.X₃ P ≫ CFT.Foundations.tateH0ToTateZero (Rep.quotientToInvariants T.X₃ P) :=
      tateH0ToTateZero_comp_deflationTateZero T.X₃ P
    -- Seam compatibility of `tateδ` on the `G ⧸ P` leg, written in `fixedRep`
    -- form (defeq to `(T.map F).Xᵢ`).
    have hseam' :
        CFT.Foundations.tateH0ToTateZero (Rep.quotientToInvariants T.X₃ P)
          ≫ TateCohomology.δ hT' 0
        = groupCohomology.δ hT' 0 1 rfl
            ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁ P) 1).inv :=
      CFT.Foundations.tateH0ToTateZero_comp_tateδ hT'
    -- Cancel the `(Ĥ¹ ≅ H¹).inv ≫ .hom` legs inside `tateInflationTateOne`.
    have hcancel :
        (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁ P) 1).inv
          ≫ tateInflationTateOne T.X₁ P
        = canonicalInf T.X₁ P 1 ≫ (tateCohomologyIsoGroupCohomology T.X₁ 1).inv := by
      rw [tateInflationTateOne, Iso.inv_hom_id_assoc]
    -- The `G ⧸ P` leg from `tateH0ToTateZero` down through `tateδ` and up through
    -- the degree-1 inflation, collapsed to `δ hT' ≫ canonicalInf ≫ (Ĥ¹≅H¹).inv`.
    -- `congrArg` is used for the final step so no `rw` motive has to typecheck
    -- the `groupCohomology.δ hT'`–`canonicalInf` composite across the
    -- `fixedRep`–`(T.map F)` defeq seam.
    have hbig :
        CFT.Foundations.tateH0ToTateZero (Rep.quotientToInvariants T.X₃ P)
          ≫ TateCohomology.δ hT' 0 ≫ tateInflationTateOne T.X₁ P
        = groupCohomology.δ hT' 0 1 rfl
            ≫ canonicalInf T.X₁ P 1 ≫ (tateCohomologyIsoGroupCohomology T.X₁ 1).inv := by
      rw [reassoc_of% hseam']
      exact congrArg (fun m => groupCohomology.δ hT' 0 1 rfl ≫ m) hcancel
    -- Expand `δ hT` on the RHS via child -2, push `tateH0ToTateZero` through
    -- `deflationTateZero` via child -1, then finish with `hbig` under
    -- `deflationH0 T.X₃ P ≫ -` (again via `congrArg`).
    rw [reassoc_of% (δ_eq_deflationH0_comp_δ_comp_canonicalInf P hT hT'),
      reassoc_of% hd1]
    exact congrArg (fun m => deflationH0 T.X₃ P ≫ m) hbig
  exact hlhs.trans hrhs.symm

end TateDeltaDeflationZeroOne

end CFT.ProfiniteCohomology
