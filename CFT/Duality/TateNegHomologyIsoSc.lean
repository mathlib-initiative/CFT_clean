/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Homology
import CFT.HomologicalAlgebra.HomologyIsoSc
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-!
# Duality — bridge identity: `tateNegIsoHomology` as a `homologyIsoSc'` reindexing

This module is step 1b of the deep deflation reconciliation
(`dual-3-2-2-2-1-3-3-2-1-2-1-3` assembly, child `dual-3-2-2-2-1-3-3-2-1-2-1-2`).

It exposes the `ConnectData`-based modified-homology iso
`tateNegIsoHomology M (-(n+1)) n rfl : Ĥ⁻ⁿ⁻¹(G,M) ≅ Hₙ(G,M)`
(`= TateCohomology.isoGroupHomology`, on the nose `(tateComplexConnectData M).homologyIsoNeg`)
as a `homologyIsoSc'` composite that isolates the `tateComplex M`-side `sc'`
short complex, so the downstream assembly can split its `homologyMap`.

## IMPORTANT: the naïvely-stated bridge identity is ILL-TYPED

The parent task proposed the identity in the form

  `(tateNegIsoHomology M (-(n+1)) n _).hom
     = ((tateComplex M).homologyIsoSc' (-(n+2)) (-(n+1)) (-n) _ _).hom
       ≫ ((inhomogeneousChains M).homologyIsoSc' (n+1) n (n-1) _ _).inv`

**This does not typecheck for symbolic `n`.**  The middle object of the composite
would have to be both `((tateComplex M).sc' (-(n+2)) (-(n+1)) (-n)).homology` (target
of the first factor) and `((inhomogeneousChains M).sc' (n+1) n (n-1)).homology`
(source of the second factor), and these are **not** definitionally equal:
`(tateComplex M).X (-(n+1))` does not reduce to `(inhomogeneousChains M).X n` for
symbolic `n` (`-(↑n+1)` is not in `Int.negSucc _` normal form).  This is exactly the
"DEFEQ MINEFIELD" flagged in the parent notes.

## The correction factor (this is what the assembly must absorb)

The reindexing between the two `sc'` short complexes is precisely the content of
Mathlib's `HomologicalComplex.restrictionHomologyIso`, out of which
`ConnectData.homologyIsoNeg` is built.  The *correct*, well-typed bridge inserts:

* `restriction.sc'Iso` — identifying `((tateComplex M).restriction e).sc'` with
  `(tateComplex M).sc'` on the negative-degree window (`e = embeddingUpIntLE (-1)`);
* the restricted-complex `homologyIsoSc'`;
* `homologyMap (tateComplexConnectData M).restrictionLEIso.hom` — identifying the
  restricted complex with `inhomogeneousChains M` (hence `homology n = groupHomology n`).

`tateNegIsoHomology_hom_eq_homologyIsoSc'_comp` below is the resulting compiling
identity.  Faithful to blueprint `profinite-cohom:homology` (modified homology,
`Ĥₙ ≅ Θ^{-n-1}`).
-/

open CategoryTheory groupCohomology groupHomology CochainComplex HomologicalComplex

namespace CFT.Duality

-- Mathlib's Tate API binds `[Fintype G]`; `cft` binds `[Finite G]` here and pinned the adapter
-- with a file-level `attribute [local instance] Fintype.ofFinite` (its "Finite refactor",
-- p15-finite-refactor-10).  The port standard forbids file-level attributes (rule 1: they change
-- instance selection for every statement in the file), and the statements below *mention* the
-- `Fintype G` instance (`tateComplex`, `tateComplexConnectData`, `tateNegIsoHomology` all bind
-- `[Fintype G]`), so the adapter cannot simply be moved into the proofs.  We therefore bind
-- `[Fintype G]` as Mathlib does: every statement below is the `cft` statement generalised over
-- the instance, and `cft`'s pinned form is the instantiation at `Fintype.ofFinite G` — which is
-- what a `[Finite G]` consumer's instance search supplies.
variable {R G : Type} [CommRing R] [Group G] [Fintype G] (M : Rep R G)

/-- **Bridge identity (step 1b), corrected form.**

`tateNegIsoHomology M (-(n+1)) n rfl` (`Ĥ⁻ⁿ⁻¹(G,M) ≅ Hₙ(G,M)`, on the nose
`(tateComplexConnectData M).homologyIsoNeg`) factors as the `tateComplex M`-side
`homologyIsoSc'` followed by the `restrictionHomologyIso` reindexing correction
that identifies `(tateComplex M).sc' (-(n+1)-1) (-(n+1)) (-(n+1)+1)` with the
homology of `inhomogeneousChains M` in degree `n`.

This replaces the parent's naïve `homologyIsoSc'(tate) ≫ homologyIsoSc'(inhomog)⁻¹`
composite, which is ill-typed (see the module docstring): the correction factor
`homologyMapIso (restriction.sc'Iso …) ≫ restricted homologyIsoSc'⁻¹ ≫
homologyMap restrictionLEIso` is exactly what the downstream assembly child
(`dual-3-2-2-2-1-3-3-2-1-2-1-3`) must absorb in place of that inverse. -/
-- blueprint.tex profinite-cohom:homology (modified homology, `Ĥₙ ≅ Θ^{-n-1}`;
--  ConnectData `homologyIsoNeg` = `homologyIsoSc'` + `restrictionHomologyIso` reindexing)
theorem tateNegIsoHomology_hom_eq_homologyIsoSc'_comp (n : ℕ) [NeZero n] :
    (CFT.ProfiniteCohomology.tateNegIsoHomology M (-(n + 1)) n rfl).hom
      = ((tateComplex M).homologyIsoSc' (-(n + 1 : ℤ) - 1) (-(n + 1 : ℤ)) (-(n + 1 : ℤ) + 1)
            (by simp) (by simp)).hom
        ≫ (ShortComplex.homologyMapIso
              (HomologicalComplex.restriction.sc'Iso (tateComplex M)
                (ComplexShape.embeddingUpIntLE (-1)) (n + 1) n (n - 1)
                (by simp; ring)
                (by simp; ring)
                (by
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
                  simp; ring)
                (by simp) (by simp))).inv
          ≫ (((tateComplex M).restriction (ComplexShape.embeddingUpIntLE (-1))).homologyIsoSc'
                (n + 1) n (n - 1) (by simp)
                (by obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n); simp)).inv
            ≫ HomologicalComplex.homologyMap
                (tateComplexConnectData M).restrictionLEIso.hom n := by
  -- `tateNegIsoHomology = TateCohomology.isoGroupHomology = ConnectData.homologyIsoNeg`
  -- (cf. `tateNegIsoHomology_eq_homologyIsoNeg`), definitionally.
  rw [show (CFT.ProfiniteCohomology.tateNegIsoHomology M (-(n + 1)) n rfl)
        = (tateComplexConnectData M).homologyIsoNeg n (-(n + 1)) rfl from rfl]
  -- Unfold `homologyIsoNeg` (built from `restrictionHomologyIso` + `restrictionLEIso`);
  -- the two sides then coincide after distributing `.hom`/`.inv` over the `≪≫`.
  simp only [CochainComplex.ConnectData.homologyIsoNeg,
    HomologicalComplex.restrictionHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, Category.assoc, HomologicalComplex.homologyMapIso_hom]
  rfl

/-- Congruence of `homologyIsoSc'.hom` in the neighbouring indices `i`, `l`: since
`homologyIsoSc'` depends on the choice-of-neighbours proofs only propositionally,
re-expressing the (propositionally equal) neighbour indices gives the same map up
to the `eqToHom` transport of the (equal) `.sc'` codomains. -/
private lemma homologyIsoSc'_hom_congr {ι : Type*} {cc : ComplexShape ι} {D : Type*}
    [CategoryTheory.Category D] [CategoryTheory.Limits.HasZeroMorphisms D]
    [CategoryTheory.CategoryWithHomology D] (K : HomologicalComplex D cc)
    {i₁ i₂ j l₁ l₂ : ι} (hi : i₁ = i₂) (hl : l₁ = l₂)
    (p₁ : cc.prev j = i₁) (q₁ : cc.next j = l₁) (p₂ : cc.prev j = i₂) (q₂ : cc.next j = l₂) :
    (K.homologyIsoSc' i₁ j l₁ p₁ q₁).hom
      = (K.homologyIsoSc' i₂ j l₂ p₂ q₂).hom ≫ eqToHom (by rw [hi, hl]) := by
  subst hi hl; simp

set_option backward.isDefEq.respectTransparency false in
-- Declared seam (`upstream`; annotation
-- key `CFT.Duality.TateNegHomologyIsoSc::backward.isDefEq.respectTransparency=false`
-- `::correction_tail_eq`).
-- Removal attempt (this session): the three `embeddingUpIntLE` index side goals no longer need the
-- flag — they now go through Mathlib's generated `ComplexShape.embeddingUpIntLE_f` instead of
-- `simp [ComplexShape.embeddingUpIntLE]` (unfolding the `Embedding.mk'` literal).  What remains is
-- purely Mathlib-side unification: with the flag off, `ext <;> simp` leaves the `τ₁` component of
-- `ShortComplex.isoMk (eqToIso _) … ≫ shortComplexFunctor'.map restrictionLEIso.hom = 𝟙` open, and
-- the following `rw [ShortComplex.homologyMap_id]` then fails with "did not find
-- `ShortComplex.homologyMap (𝟙 ?S)`" on a goal that displays exactly that term — the mismatch is in
-- `HasHomology`/`CategoryWithHomology` instance arguments of `(tateComplex M).sc' …` versus
-- `((tateComplex M).restriction e).sc' …`, which agree only up to unfolding `restriction`, `sc'`,
-- `homologyIsoSc'`. No CFT definition is load-bearing (`seamcheck` reports this module clean at
-- `.implicit` with the flag on), so the seam is Mathlib's `restriction`/`sc'` design, not ours.
private lemma correction_tail_eq (m : ℕ) :
    (ShortComplex.homologyMapIso
        (HomologicalComplex.restriction.sc'Iso (tateComplex M)
          (ComplexShape.embeddingUpIntLE (-1)) (m + 1 + 1) (m + 1) (m + 1 - 1)
          (i' := -((↑(m + 1) : ℤ) + 1) - 1) (j' := -((↑(m + 1) : ℤ) + 1))
          (k' := -((↑(m + 1) : ℤ) + 1) + 1)
          (by simp [ComplexShape.embeddingUpIntLE_f]; ring)
          (by simp [ComplexShape.embeddingUpIntLE_f]; ring)
          (by simp [ComplexShape.embeddingUpIntLE_f]; ring)
          (by rw [CochainComplex.prev]) (by rw [CochainComplex.next]))).inv
      ≫ (((tateComplex M).restriction (ComplexShape.embeddingUpIntLE (-1))).homologyIsoSc'
            (m + 1 + 1) (m + 1) (m + 1 - 1) (by simp) (by simp)).inv
        ≫ HomologicalComplex.homologyMap (tateComplexConnectData M).restrictionLEIso.hom (m + 1)
      = ((groupHomology.inhomogeneousChains M).homologyIsoSc'
          (m + 1 + 1) (m + 1) (m + 1 - 1) (by simp) (by simp)).inv := by
  rw [CFT.HomologicalAlgebra.homologyIsoSc'_inv_comp_homologyMap
        (tateComplexConnectData M).restrictionLEIso.hom (m + 1 + 1) (m + 1) (m + 1 - 1)
        (by simp) (by simp), ← Category.assoc,
    show (ShortComplex.homologyMapIso
            (HomologicalComplex.restriction.sc'Iso (tateComplex M)
              (ComplexShape.embeddingUpIntLE (-1)) (m + 1 + 1) (m + 1) (m + 1 - 1)
              (i' := -((↑(m + 1) : ℤ) + 1) - 1) (j' := -((↑(m + 1) : ℤ) + 1))
              (k' := -((↑(m + 1) : ℤ) + 1) + 1) _ _ _ _ _)).inv
          = ShortComplex.homologyMap
              (HomologicalComplex.restriction.sc'Iso (tateComplex M)
                (ComplexShape.embeddingUpIntLE (-1)) (m + 1 + 1) (m + 1) (m + 1 - 1)
                (i' := -((↑(m + 1) : ℤ) + 1) - 1) (j' := -((↑(m + 1) : ℤ) + 1))
                (k' := -((↑(m + 1) : ℤ) + 1) + 1) _ _ _ _ _).inv from rfl,
    ← ShortComplex.homologyMap_comp,
    show (HomologicalComplex.restriction.sc'Iso (tateComplex M)
            (ComplexShape.embeddingUpIntLE (-1)) (m + 1 + 1) (m + 1) (m + 1 - 1)
            (i' := -((↑(m + 1) : ℤ) + 1) - 1) (j' := -((↑(m + 1) : ℤ) + 1))
            (k' := -((↑(m + 1) : ℤ) + 1) + 1) _ _ _ _ _).inv
          ≫ (HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.down ℕ)
              (m + 1 + 1) (m + 1) (m + 1 - 1)).map
              (tateComplexConnectData M).restrictionLEIso.hom
        = 𝟙 _ from by
          ext <;>
            simp [HomologicalComplex.restriction.sc'Iso, HomologicalComplex.restrictionXIso,
              CochainComplex.ConnectData.restrictionLEIso, HomologicalComplex.restriction,
              HomologicalComplex.shortComplexFunctor'],
    ShortComplex.homologyMap_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
-- Declared seam (`upstream`; annotation key ending
-- `::tateNegIsoHomology_hom_eq_homologyIsoSc'_comp'`).  Same cross-boundary reindexing as
-- `correction_tail_eq`: with the flag off the closing `rw [Category.assoc]` fails to see
-- `(?f ≫ ?g) ≫ ?h` in a goal that displays exactly that shape, because the two `homologyIsoSc'`
-- endpoints are typed over `(tateComplex M).sc'` and `(inhomogeneousChains M).sc'`, equal only
-- after unfolding Mathlib's `restriction`/`sc'`. Again no CFT definition unfolds.
/-- **Bridge identity (step 1b), reconciled `.succ`-decomposed form.**

With `n = m + 1`, the `tateComplex M`-side `homologyIsoSc'` and the
`inhomogeneousChains M`-side `homologyIsoSc'` share a *definitionally equal*
middle `.sc'` short complex (Tate degree window `[-(m+3), -(m+2), -(m+1)]`
↔ homology window `[m+2, m+1, m]`), so `tateNegIsoHomology`'s `.hom` factors as
`tateComplex.homologyIsoSc'.hom ≫ inhomogeneousChains.homologyIsoSc'.inv`.
The reindexing correction factor of `tateNegIsoHomology_hom_eq_homologyIsoSc'_comp`
is absorbed here (`correction_tail_eq`) via naturality of `homologyIsoSc'`
(`homologyIsoSc'_inv_comp_homologyMap`) together with the cancellation of
`restriction.sc'Iso` against `restrictionLEIso` on the negative-degree window. -/
-- blueprint.tex profinite-cohom:homology (modified homology, `Ĥₙ ≅ Θ^{-n-1}`)
theorem tateNegIsoHomology_hom_eq_homologyIsoSc'_comp' (m : ℕ) :
    (CFT.ProfiniteCohomology.tateNegIsoHomology M (-((↑(m + 1) : ℤ) + 1)) (m + 1)
        (by push_cast; ring)).hom
      = ((tateComplex M).homologyIsoSc'
            (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
            (by rw [CochainComplex.prev]; push_cast; ring)
            (by rw [CochainComplex.next]; push_cast; ring)).hom
        ≫ ((groupHomology.inhomogeneousChains M).homologyIsoSc'
            (m + 2) (m + 1) m (ChainComplex.prev ℕ (m + 1))
              (ChainComplex.next_nat_succ m)).inv := by
  rw [tateNegIsoHomology_hom_eq_homologyIsoSc'_comp M (m + 1), correction_tail_eq M m,
    homologyIsoSc'_hom_congr (tateComplex M)
      (show (-((↑(m + 1) : ℤ) + 1)) - 1 = -((↑(m + 1) : ℤ) + 2) by ring)
      (show (-((↑(m + 1) : ℤ) + 1)) + 1 = -((↑m : ℤ) + 1) by push_cast; ring) _ _
      (by rw [CochainComplex.prev]; push_cast; ring)
      (by rw [CochainComplex.next]; push_cast; ring),
    Category.assoc]
  congr 1

end CFT.Duality
