/-
Copyright (c) 2024 ff-core. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateCupCochainDefs


/-!
# Underlying-cochain formula for the second-slot Hom-complex representative

This file supplies the explicit, glue-usable formula for the underlying morphism
`(homCochainComplex B).iCycles (N : ℤ) (tateCocycleClassHomCochainCycleGen B N y hy)`
of the general-degree second-slot representative
`groupCohomology.tateCocycleClassHomCochainCycleGen` (TateExplicit.lean).

The existing bridge `tateCohomologyIsoLinearYonedaHomology_hom_tateCocycleClassGen`
is only a `homologyπ`-level identity: it does not expose the underlying
`(X).X N ⟶ B` cochain that the cochain-level cup product
(`cochainCup`) consumes.  Here we compute that underlying morphism directly.

Main results (all sorry-free):

* `tateCocycleClassHomCochainCycleGen_iCycles`: the underlying morphism is
  `(Rep.diagonalHomEquiv k G N B).symm y`, i.e. the standard-resolution cochain
  representing the inhomogeneous cocycle `y`.
* `tateCocycleClassHomCochainCycleGen_iCycles_single`: its value on a
  permutation-basis single `MonoidAlgebra.single g 1` is `Psi B N y g`, the homogeneous
  cochain image of `y`.
* `tateCocycleClassHomCochainCycleGen_iCycles_termIso_single`: the same value
  read off through the term identification `termIso`, i.e. the exact
  permutation-basis form the δ-free `(3a)` cup-cochain glue consumes.

blueprint.tex `cup:tate` (first sentence) — second-slot cocycle-class chain
representative, underlying-cochain form.
-/

@[expose] public section

open CategoryTheory

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteTateCocycleICycles : Fintype G := Fintype.ofFinite G

open TateCohomology

set_option backward.isDefEq.respectTransparency false in
/-- **General-degree compatibility of `tateCyclesIsoPos` with the cycles
inclusions.**  Since the Tate complex agrees with the cochains complex in degrees
`≥ 0`, the inverse cycles iso composed with the Tate `iCycles n` is the cochains
`iCycles n`.  General-`n` analogue of
`TateCohomology.tateCyclesIsoPosOne_inv_iCycles`; kept private here to avoid
rebuilding the foundations layer, but a candidate for promotion into
`CFT/Foundations/Tate.lean` next to `tateCyclesIsoPos`. -/
private lemma tateCyclesIsoPos_inv_iCycles (A : Rep k G) (n : ℕ) :
    (TateCohomology.tateCyclesIsoPos A n).inv ≫ (tateComplex A).iCycles (n : ℤ)
      = (groupCohomology.inhomogeneousCochains A).iCycles n := by
  simp only [TateCohomology.tateCyclesIsoPos, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    HomologicalComplex.cyclesMapIso_inv,
    HomologicalComplex.restrictionCyclesIso_hom_iCycles]
  simp only [HomologicalComplex.cyclesMap_i_assoc]
  simp

/-- The nonnegative-degree comparison chain sends the inhomogeneous cochain `y`
(read as a degree-`N` cochain of the Tate complex) to the standard-resolution
cochain `(Rep.diagonalHomEquiv k G N B).symm y`.  This unfolds
`tateComplexIsoLinearYoneda_hom_f_ofNat` through the bar↔standard comparison
`Rep.barComplex.isoStandardComplex` (whose `N`th inverse component is
`(diagonalSuccIsoFree k G N).hom`) and matches it with the definition of
`Rep.diagonalHomEquiv`. -/
private lemma comparison_hom_f_ofNat_eq_diagonalHomEquiv_symm
    (B : Rep k G) (N : ℕ) (y : (Fin N → G) → B) :
    ((tateComplexIsoLinearYoneda B).hom.f (N : ℤ)).hom y
      = (Rep.diagonalHomEquiv k G N B).symm y := by
  rw [show ((tateComplexIsoLinearYoneda B).hom.f (N : ℤ))
        = (tateComplexIsoLinearYoneda B).hom.f (Int.ofNat N) from rfl,
    tateComplexIsoLinearYoneda_hom_f_ofNat, Rep.barComplex.isoStandardComplex]
  simp only [Rep.diagonalHomEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    CategoryTheory.Linear.homCongr_symm_apply, Iso.refl_inv, Category.comp_id]
  rfl

/-- **Underlying-cochain formula for the second-slot representative.**  The
underlying morphism `(X).X N ⟶ B` of the degree-`N` cycle
`tateCocycleClassHomCochainCycleGen B N y hy` (obtained via `iCycles`) is exactly
the standard-resolution cochain `(Rep.diagonalHomEquiv k G N B).symm y`
representing the inhomogeneous cocycle `y`.

Proof: `HomologicalComplex.cyclesMap_i` turns `iCycles ∘ cyclesMap` into
`(iCycles …) ≫ (tateComplexIsoLinearYoneda B).hom.f N`; the underlying chain of
`(tateCyclesIsoPos B N).inv (cocyclesMk y hy)` is the inhomogeneous cochain `y`
(`tateCyclesIsoPos_inv_iCycles` + `groupCohomology.iCocycles_mk`), which the
comparison chain sends to `(Rep.diagonalHomEquiv k G N B).symm y`
(`comparison_hom_f_ofNat_eq_diagonalHomEquiv_symm`). -/
-- blueprint.tex cup:tate (first sentence) — second-slot underlying cochain
theorem tateCocycleClassHomCochainCycleGen_iCycles (B : Rep k G) (N : ℕ) [NeZero N]
    (y : (Fin N → G) → B) (hy : inhomogeneousCochains.d B N y = 0) :
    ((homCochainComplex B).iCycles (N : ℤ)).hom (tateCocycleClassHomCochainCycleGen B N y hy)
      = (Rep.diagonalHomEquiv k G N B).symm y := by
  rw [← comparison_hom_f_ofNat_eq_diagonalHomEquiv_symm]
  rw [tateCocycleClassHomCochainCycleGen]
  have hcm := congr($(HomologicalComplex.cyclesMap_i (tateComplexIsoLinearYoneda B).hom (N : ℤ)).hom
    ((TateCohomology.tateCyclesIsoPos B N).inv.hom (groupCohomology.cocyclesMk y hy)))
  simp only [ModuleCat.comp_apply] at hcm
  rw [hcm]
  congr 1
  have hi := congr($(tateCyclesIsoPos_inv_iCycles B N).hom
    (groupCohomology.cocyclesMk y hy))
  simp only [ModuleCat.comp_apply] at hi
  rw [hi]
  exact groupCohomology.iCocycles_mk y hy

/-- **Value on permutation-basis singles.**  The underlying morphism of
`tateCocycleClassHomCochainCycleGen B N y hy`, evaluated on the permutation-basis
single `MonoidAlgebra.single g 1` (`g : Fin (N+1) → G`), is `Psi B N y g`, the
homogeneous cochain image of `y`.  Combines
`tateCocycleClassHomCochainCycleGen_iCycles` with the generator formula
`TateCohomology.diagonalHomEquiv_symm_apply` (which is `Psi` by definition). -/
-- blueprint.tex cup:tate (first sentence) — second-slot underlying cochain on generators
theorem tateCocycleClassHomCochainCycleGen_iCycles_single (B : Rep k G) (N : ℕ) [NeZero N]
    (y : (Fin N → G) → B) (hy : inhomogeneousCochains.d B N y = 0) (g : Fin (N + 1) → G) :
    (((homCochainComplex B).iCycles (N : ℤ)).hom
        (tateCocycleClassHomCochainCycleGen B N y hy)).hom (MonoidAlgebra.single g (1 : k))
      = Psi B N y g := by
  rw [show (((homCochainComplex B).iCycles (N : ℤ)).hom
        (tateCocycleClassHomCochainCycleGen B N y hy))
      = (Rep.diagonalHomEquiv k G N B).symm y from
        tateCocycleClassHomCochainCycleGen_iCycles B N y hy]
  change ((Rep.diagonalHomEquiv k G N B).symm y).hom (MonoidAlgebra.single g (1 : k)) = _
  rw [diagonalHomEquiv_symm_apply]
  rfl

section TermIso

variable [DecidableEq G]

/-- **Value on `termIso`-basis singles** (the exact permutation-basis form the
δ-free `(3a)` cup-cochain glue consumes).  Reading the basis single
`MonoidAlgebra.single g 1 : k[G^{N+1}]` back into `(X).X N` through the term
identification `termIso`, the underlying morphism of
`tateCocycleClassHomCochainCycleGen B N y hy` takes the value `Psi B N y g`. -/
-- blueprint.tex cup:tate (first sentence) — second-slot underlying cochain, termIso basis
theorem tateCocycleClassHomCochainCycleGen_iCycles_termIso_single (B : Rep k G) (N : ℕ) [NeZero N]
    (y : (Fin N → G) → B) (hy : inhomogeneousCochains.d B N y = 0) (g : Fin (N + 1) → G) :
    (((homCochainComplex B).iCycles (N : ℤ)).hom
        (tateCocycleClassHomCochainCycleGen B N y hy)).hom
        ((termIso k G (N : ℤ)).inv.hom (MonoidAlgebra.single g (1 : k)))
      = Psi B N y g := by
  rw [show (((homCochainComplex B).iCycles (N : ℤ)).hom
        (tateCocycleClassHomCochainCycleGen B N y hy))
      = (Rep.diagonalHomEquiv k G N B).symm y from
        tateCocycleClassHomCochainCycleGen_iCycles B N y hy]
  change ((Rep.diagonalHomEquiv k G N B).symm y).hom (MonoidAlgebra.single g (1 : k)) = _
  rw [diagonalHomEquiv_symm_apply]
  rfl

end TermIso

end groupCohomology
