/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestriction


/-!
# Degree-`0` `H⁰`-deflation and the `tateH0ToTateZero` seam square

This module supplies the FIRST of the two clean group-cohomology sub-facts
consumed by the degree-`0/1` Tate-δ change-of-group square
(`profinite-cohom-tatedelta-deg01-square`).

* `deflationH0 A P : H⁰(G, A) ⟶ H⁰(G ⧸ P, A^P)` — the ordinary degree-`0`
  deflation, defined FAITHFULLY as the map induced on `H⁰` by the coefficient
  identity `invariantsInclToFixed A P : A^G → (A^P)^{G/P} = A^G`
  (`Deflation.lean`), i.e. conjugating `invariantsInclToFixed` by the Mathlib iso
  `groupCohomology.H0Iso` (`H⁰(G, A) ≅ A.ρ.invariants`) on both sides.

* `H0Iso_inv_comp_tateH0ToTateZero` — the presentation bridge
  `(H0Iso A).inv ≫ tateH0ToTateZero A = tateZeroπ A`, i.e. the two degree-`0`
  presentations `Ĥ⁰ ≅ A^G / N_G A` agree (reusing
  `ContinuousCohomology.tateH0Class_eq_tateZeroπ`).

* `tateH0ToTateZero_comp_deflationTateZero` — the seam square
    `tateH0ToTateZero A ≫ deflationTateZero A P
       = deflationH0 A P ≫ tateH0ToTateZero (Rep.quotientToInvariants A P)`,
  i.e. the natural degree-`0` change-of-group comparison intertwining the ordinary
  `H⁰`-deflation with the modified `Ĥ⁰`-deflation across the tying map `H⁰ ↠ Ĥ⁰`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open TateCohomology ContinuousCohomology

namespace ContinuousCohomology

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/Deflation.lean`).
noncomputable local instance instFintypeOfFiniteDeflationH0Seam (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (P : Subgroup G) [P.Normal] [Finite P]

/-- **Ordinary degree-`0` deflation** `H⁰(G, A) ⟶ H⁰(G ⧸ P, A^P)`
(`profinite-cohom:deflation` (ii), unmodified `H⁰` form): the map induced on `H⁰`
by the coefficient identity `invariantsInclToFixed A P : A^G → (A^P)^{G/P}`
(`Deflation.lean`), i.e. conjugating `invariantsInclToFixed` by
`groupCohomology.H0Iso` (`H⁰ ≅ (-)ᴳ`) on both sides.  Since `(A^P)^{G/P} = A^G`
this is the natural degree-`0` change-of-group comparison; it is the `H⁰`
companion of the modified-`Ĥ⁰` map `deflationTateZero A P`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (ordinary H⁰ degree-0 deflation)
-- blueprint.tex foundations:tate-def (Def. 1.11)
@[implicit_reducible]
noncomputable def deflationH0 :
    groupCohomology.H0 A ⟶ groupCohomology.H0 (Rep.quotientToInvariants A P) :=
  (groupCohomology.H0Iso A).hom ≫
    ModuleCat.ofHom (invariantsInclToFixed A P) ≫
    (groupCohomology.H0Iso (Rep.quotientToInvariants A P)).inv

omit [Finite G] [Finite P] in
lemma deflationH0_eq :
    deflationH0 A P =
      (groupCohomology.H0Iso A).hom ≫
        ModuleCat.ofHom (invariantsInclToFixed A P) ≫
        (groupCohomology.H0Iso (Rep.quotientToInvariants A P)).inv :=
  rfl

/-- **Presentation bridge for the degree-`0` tying map.**  Precomposing the
`H⁰ ↠ Ĥ⁰` tying map `tateH0ToTateZero A` (built from the cokernel presentation
`tateCohomologyIsoNormQuotient`) with the inverse of `H⁰ ≅ A^G` (`H0Iso`) is the
canonical surjection `tateZeroπ A : A^G ↠ Ĥ⁰(G, A)` (built from the
submodule-quotient presentation `tateCohomologyZeroIso`).  Both present the
blueprint identification `Ĥ⁰ ≅ A^G / N_G A`; the agreement is the element-level
`ContinuousCohomology.tateH0Class_eq_tateZeroπ`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) / profinite-cohom:deflation (ii)
theorem H0Iso_inv_comp_tateH0ToTateZero :
    (groupCohomology.H0Iso A).inv ≫ TateCohomology.tateH0ToTateZero A = tateZeroπ A := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [show (TateCohomology.tateH0ToTateZero A).hom ((groupCohomology.H0Iso A).inv.hom x)
        = groupCohomology.tateH0Class A x from rfl, ContinuousCohomology.tateH0Class_eq_tateZeroπ]

/-- **Degree-`0` `H⁰`-deflation seam square** (first clean group-cohomology
sub-fact of the degree-`0/1` Tate-δ change-of-group square).  The ordinary
`H⁰`-deflation `deflationH0 A P` and the modified-`Ĥ⁰`-deflation
`deflationTateZero A P` are intertwined by the tying map `H⁰ ↠ Ĥ⁰`
(`tateH0ToTateZero`):

  `tateH0ToTateZero A ≫ deflationTateZero A P
     = deflationH0 A P ≫ tateH0ToTateZero (Rep.quotientToInvariants A P)`.

Both legs are induced by the identity coefficient inclusion
`invariantsInclToFixed A P : A^G → (A^P)^{G/P}`; the proof pushes `tateH0ToTateZero`
into the `A^G` model via `H0Iso_inv_comp_tateH0ToTateZero` and applies the
morphism-level compatibility `tateZeroπ_comp_deflationTateZero`. -/
-- blueprint.tex profinite-cohom:deflation (ii) / foundations:tate-def (Def. 1.11)
theorem tateH0ToTateZero_comp_deflationTateZero :
    TateCohomology.tateH0ToTateZero A ≫ deflationTateZero A P
      = deflationH0 A P ≫ TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants A P) := by
  -- Push both tying maps into the `A^G` / `(A^P)^{G/P}` models.
  have hA : TateCohomology.tateH0ToTateZero A
      = (groupCohomology.H0Iso A).hom ≫ tateZeroπ A := by
    rw [← H0Iso_inv_comp_tateH0ToTateZero A, Iso.hom_inv_id_assoc]
  have hP : TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants A P)
      = (groupCohomology.H0Iso (Rep.quotientToInvariants A P)).hom ≫
          tateZeroπ (Rep.quotientToInvariants A P) := by
    rw [← H0Iso_inv_comp_tateH0ToTateZero (Rep.quotientToInvariants A P), Iso.hom_inv_id_assoc]
  rw [hA, deflationH0_eq, hP]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [tateZeroπ_comp_deflationTateZero A P]

omit [Finite G] [Finite P] in
/-- **Degree-`0` deflation is a section of degree-`0` inflation.**  At degree `0`
both `deflationH0 A P : H⁰(G, A) ⟶ H⁰(G ⧸ P, A^P)` and the canonical inflation
`canonicalInf A P 0 : H⁰(G ⧸ P, A^P) ⟶ H⁰(G, A)` reduce (under `H0Iso`) to the
identity `A^G = (A^P)^{G/P}` on underlying vectors, so their composite is the
identity.  This is the load-bearing iso fact used by the ordinary group-cohomology
δ-naturality below to turn the inflation-side `map (mk' P)` at degree `0` into the
deflation `deflationH0`. -/
-- blueprint.tex foundations:inf (degree-0 inflation) / profinite-cohom:deflation (ii)
theorem deflationH0_comp_canonicalInf :
    deflationH0 A P ≫ canonicalInf A P 0 = 𝟙 (groupCohomology.H0 A) := by
  have hci : canonicalInf A P 0
      = groupCohomology.map (QuotientGroup.mk' P)
          (Rep.ofHom (A.ρ.quotientToInvariants_lift P)) 0 := rfl
  have hmono : Mono (groupCohomology.shortComplexH0 A).f := by
    rw [ModuleCat.mono_iff_injective]
    exact Submodule.injective_subtype _
  have hiso : Mono (groupCohomology.H0Iso A).hom := inferInstance
  -- Cancel the two monos `(H0Iso A).hom` (iso) and `(shortComplexH0 A).f`
  -- (invariants subtype) one at a time to avoid a composite-`Mono` synthesis.
  rw [← cancel_mono (groupCohomology.H0Iso A).hom]
  refine (cancel_mono (groupCohomology.shortComplexH0 A).f).mp ?_
  -- Work at the element level: both sides send `x` to the subtype inclusion
  -- `A^G ↪ A.V` of its underlying vector; `map_H0Iso_hom_f_apply` computes the
  -- degree-`0` inflation through `H0Iso`, and `Iso.inv_hom_id_apply` cancels the
  -- `(H0Iso (Rep.quotientToInvariants A P)).inv ≫ .hom` legs.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [deflationH0_eq, hci, Category.id_comp, Category.assoc]
  -- `erw` kept: both lemmas fail as `rw` (the goal carries `ModuleCat.Hom.hom'`/`Rep.Hom.hom`
  -- spellings of the composite that only default-transparency `kabstract` matches).
  erw [groupCohomology.map_H0Iso_hom_f_apply, Iso.inv_hom_id_apply]
  rfl

omit [Finite G] [Finite P] in
/-- **Ordinary group-cohomology inflation δ-naturality at degrees `0 → 1`**
(second clean sub-fact of the degree-`0/1` Tate-δ change-of-group square).  The
long-exact-sequence connecting map `groupCohomology.δ` at `0 → 1` for the SES
`T` over `G` factors, via the degree-`0` deflation `deflationH0`, through the
connecting map of the invariants SES `T.map (quotientToInvariantsFunctor k P)`
over `G ⧸ P` followed by the canonical inflation `canonicalInf _ 1`:

  `groupCohomology.δ hT 0 1 rfl
     = deflationH0 T.X₃ P ≫ groupCohomology.δ hT' 0 1 rfl ≫ canonicalInf T.X₁ P 1`.

This is exactly `map_comm_δ` (general cross-group δ-naturality of
`groupCohomology.map`) along `f = QuotientGroup.mk' P : G →* G ⧸ P`, with the
coefficient lifts `quotientToInvariants_lift` and their naturality squares
`quotientToInvariants_lift_naturality`, precomposed by the degree-`0` inverse
`deflationH0_comp_canonicalInf` that turns the inflation-side degree-`0` leg into
the deflation. -/
-- blueprint.tex profinite-cohom:tate-les (0→1 δ change-of-group)
-- blueprint.tex foundations:inf (inflation commutes with δ)
theorem δ_eq_deflationH0_comp_δ_comp_canonicalInf {T : ShortComplex (Rep k G)}
    (hT : T.ShortExact)
    (hT' : (T.map (Rep.quotientToInvariantsFunctor k P)).ShortExact) :
    groupCohomology.δ hT 0 1 rfl
      = deflationH0 T.X₃ P ≫ groupCohomology.δ hT' 0 1 rfl ≫ canonicalInf T.X₁ P 1 := by
  have hcomm := TateCohomology.map_comm_δ (QuotientGroup.mk' P) hT' hT
    (Rep.ofHom (T.X₁.ρ.quotientToInvariants_lift P))
    (Rep.ofHom (T.X₂.ρ.quotientToInvariants_lift P))
    (Rep.ofHom (T.X₃.ρ.quotientToInvariants_lift P))
    (TateCohomology.quotientToInvariants_lift_naturality P T.f)
    (TateCohomology.quotientToInvariants_lift_naturality P T.g)
    0 1 rfl
  -- `canonicalInf _ _ n = groupCohomology.map (mk' P) (ofHom lift) n` and
  -- `les_δ = groupCohomology.δ` both definitionally, so `hcomm.symm` already has
  -- the required type up to defeq.
  have key : groupCohomology.δ hT' 0 1 rfl ≫ canonicalInf T.X₁ P 1
      = canonicalInf T.X₃ P 0 ≫ groupCohomology.δ hT 0 1 rfl := hcomm.symm
  -- Precompose `key` by `deflationH0` in term mode (avoids a `rw` motive that
  -- would re-typecheck the defeq `(T.map _).X₁ = Rep.quotientToInvariants T.X₁ P` composite).
  have step : deflationH0 T.X₃ P ≫ groupCohomology.δ hT' 0 1 rfl ≫ canonicalInf T.X₁ P 1
      = deflationH0 T.X₃ P ≫ canonicalInf T.X₃ P 0 ≫ groupCohomology.δ hT 0 1 rfl :=
    congrArg (fun m => deflationH0 T.X₃ P ≫ m) key
  refine Eq.trans ?_ step.symm
  rw [← Category.assoc, deflationH0_comp_canonicalInf, Category.id_comp]

end ContinuousCohomology
