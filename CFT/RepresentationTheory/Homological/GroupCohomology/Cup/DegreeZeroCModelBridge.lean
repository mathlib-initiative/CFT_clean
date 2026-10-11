/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.CochainDescent


/-!
# Degree-`0` `C`-model comparison bridge (piece (3b))

This file supplies the degree-`0` half of the model comparison feeding the
δ-free, crux-free discharge of `tateCup_explicit_pNeg_q0` (F1).  After
`groupCohomology.tateCup_homologyπ_tmul` rewrites the source Tate cup as
`(bridge C 0).inv (π_{Hom C}(0) z)` for a `Hom`-complex degree-`0` cycle `z`, we
must identify that with the F1 right-hand side, an ordinary-`H⁰` /
norm-quotient representative built from `groupCohomology.cocyclesMk (Phi C 0 w)`.

The single deliverable lemma
`tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_eq_tateH0ToTateZero` shows,
*at degree `0` only*, that the comparison bridge at `C` carries a `Hom`-complex
degree-`0` cycle `z` to the norm-quotient representative of the ordinary-`H⁰`
class of `Phi C 0 w`, whenever `z` and `Phi C 0 w` correspond under the degree-`0`
cochain dictionary — spelled here as
`iCycles 0 z = (Rep.diagonalHomEquiv 0 C).symm (Phi C 0 w)` (the underlying
degree-`0` morphism `X₀ ⟶ C`, read as an inhomogeneous `0`-cochain, is `Phi C 0 w`).

No crux tower, no `[w']=0`, no snake seam, no `δ_C` transport enters here — the
whole argument is the bookkeeping comparison of two degree-`0` homology models:
the `Hom`-complex homology `(homCochainComplex C).homology 0`, the invariants
model `Cᴳ`, and ordinary `H⁰(G, C)`, glued by
`tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero`
(`CochainDescent.lean`).

blueprint.tex `cup:tate` (Prop. 2.13)(ii) — degree-`0` comparison bridge.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteDegreeZeroCModelBridge : Fintype G := Fintype.ofFinite G

open TateCohomology

-- BUMP: A.1 — `X.X 0 ⟶ C` vs `Rep.diagonal k G (0+1) ⟶ C` seam in `diagonalHomEquiv_apply` motive
set_option backward.isDefEq.respectTransparency.types false in
/-- **Augmentation cochain of the invariant read off a degree-`0` cocycle.**
For an inhomogeneous `0`-cocycle `f : (Fin 0 → G) → C` (with
`inhomogeneousCochains.d C 0 f = 0`), the invariant it represents
under `groupCohomology.cocyclesIso₀` has augmentation cochain
`invariantCochainZero` equal to `(Rep.diagonalHomEquiv 0 C).symm f` — the
finite-free Hom adjunction transport of the degree-`0` cochain into a morphism
`X₀ ⟶ C`.  This is the degree-`0` cochain/norm-quotient dictionary isolated from
the proof of `iCycles_comp_tateComplexIsoLinearYoneda_hom_f_zero`. -/
-- blueprint.tex cup:tate (proof (ii)) — degree-0 cocycle ↦ augmentation cochain (dictionary)
lemma invariantCochainZero_cocyclesIso₀_cocyclesMk (C : Rep k G)
    (f : (Fin 0 → G) → C)
    (hf : inhomogeneousCochains.d C 0 f = 0) :
    invariantCochainZero C
        ((groupCohomology.cocyclesIso₀ C).hom.hom (groupCohomology.cocyclesMk f hf))
      = (Rep.diagonalHomEquiv k G 0 C).symm f := by
  set a : C.ρ.invariants :=
    (groupCohomology.cocyclesIso₀ C).hom.hom (groupCohomology.cocyclesMk f hf) with ha
  -- `cocyclesIso₀_hom_comp_f` reads off `a.1 = f default` (value at the augmentation).
  have hrel : (a : C) = f default := by
    have hcomp := groupCohomology.cocyclesIso₀_hom_comp_f C
    apply_fun (fun m => ModuleCat.Hom.hom m (groupCohomology.cocyclesMk f hf)) at hcomp
    simp only [ModuleCat.hom_comp, groupCohomology.shortComplexH0,
      groupCohomology.cochainsIso₀] at hcomp
    have hmk : (groupCohomology.iCocycles C 0).hom (groupCohomology.cocyclesMk f hf) = f :=
      groupCohomology.iCocycles_mk f hf
    rw [ha]
    calc (↑((groupCohomology.cocyclesIso₀ C).hom.hom (groupCohomology.cocyclesMk f hf)) : C)
        = (groupCohomology.iCocycles C 0).hom (groupCohomology.cocyclesMk f hf) default := hcomp
      _ = f default := by rw [hmk]
  -- Compare both `G`-maps via `diagonalHomEquiv` (injective), as in
  -- `iCycles_comp_tateComplexIsoLinearYoneda_hom_f_zero`.
  rw [invariantCochainZero_apply]
  apply (Rep.diagonalHomEquiv k G 0 C).injective
  rw [LinearEquiv.apply_symm_apply]
  funext y
  rw [TateCohomology.diagonalHomEquiv_apply]
  change (invariantTrivialHom C a).hom
      ((completeStandardResolution k G).augmentation.hom
        (MonoidAlgebra.single (Fin.partialProd y) (1 : k))) = f y
  rw [show (completeStandardResolution k G).augmentation.hom
        (MonoidAlgebra.single (Fin.partialProd y) (1 : k)) = (1 : k) from by
    change (Rep.standardComplex.ε k G).hom.toLinearMap
        (MonoidAlgebra.single (Fin.partialProd y) (1 : k)) = 1
    simp [Rep.standardComplex.ε, Finsupp.linearCombination_single]]
  rw [Subsingleton.elim y default, ← hrel]
  rw [invariantTrivialHom_hom_apply, one_smul]

/-- **Degree-`0` `C`-model bridge** (piece (3b) of the δ-free discharge of
`tateCup_explicit_pNeg_q0`, blueprint `cup:tate-explicit` Prop. 2.14, via the
degree-`0` comparison bridge `cup:tate` Prop. 2.13(ii)).

The comparison bridge at `C` in degree `0`,
`(tateCohomologyIsoLinearYonedaHomology C 0).inv`, carries the class of a
`Hom`-complex degree-`0` cycle `z` to the norm-quotient representative
`tateH0ToTateZero C` of the ordinary-`H⁰` class of `Phi C 0 w`, *whenever* `z`
and `Phi C 0 w` correspond under the degree-`0` cochain dictionary: the underlying
degree-`0` morphism `iCycles 0 z : X₀ ⟶ C`, read as an inhomogeneous `0`-cochain
via the finite-free Hom adjunction, equals `Phi C 0 w` (hypothesis `hcorr`).

This is a fixed model comparison at degree `0` — no crux tower, no `[w']=0`, no
snake seam, no `δ_C` transport.  The proof: apply the bridge on the tie map
(`tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero`), transport
`π ∘ cocyclesMk` through `π_comp_H0Iso_hom` to the invariant `a`, and observe both
sides are `homologyπ` of degree-`0` cycles with the *same* underlying cochain
(`invariantsToHomCochainCyclesH0_i` and the dictionary lemma
`invariantCochainZero_cocyclesIso₀_cocyclesMk`), whence equal because `iCycles` is
mono. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii) / cup:tate-explicit (Prop. 2.14) — deg-0 C-model bridge
-- Length (45 lines; port-cup-l09-1): necessary — it chains four independent identifications
-- (bridge on the tie map, `π_comp_H0Iso_hom`, the `iCycles` dictionary, mono-cancellation),
-- each already a named lemma; the proof is their glue.  No further general lemma to extract,
-- no construction to fix, not circular (the dictionary lemma above is proved independently).
theorem tateCohomologyIsoLinearYonedaHomology_inv_homologyπ_eq_tateH0ToTateZero
    (C : Rep k G) (z : (homCochainComplex C).cycles 0)
    (w : (Fin (0 + 1) → G) → C)
    (hcoc : inhomogeneousCochains.d C 0 (Phi C 0 w) = 0)
    (hcorr : (homCochainComplex C).iCycles 0 z
        = (Rep.diagonalHomEquiv k G 0 C).symm (Phi C 0 w)) :
    (tateCohomologyIsoLinearYonedaHomology C 0).inv.hom
        (((homCochainComplex C).homologyπ 0).hom z)
      = (TateCohomology.tateH0ToTateZero C).hom
          ((groupCohomology.π C 0).hom (groupCohomology.cocyclesMk (Phi C 0 w) hcoc)) := by
  classical
  set xc := groupCohomology.cocyclesMk (Phi C 0 w) hcoc with hxc
  set a : C.ρ.invariants := (groupCohomology.cocyclesIso₀ C).hom.hom xc with ha
  -- The tie-map/bridge intertwining identity, solved for `tateH0ToTateZero`.
  have hbr := tateH0ToTateZero_comp_tateCohomologyIsoLinearYonedaHomology_zero C
  have key : TateCohomology.tateH0ToTateZero C
      = (groupCohomology.H0Iso C).hom ≫ invariantsToHomCochainH0 C
          ≫ (tateCohomologyIsoLinearYonedaHomology C 0).inv := by
    rw [← Category.assoc, ← hbr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- `π ∘ cocyclesMk` maps, through `H0Iso`, to the invariant `a` (all in `.hom` form).
  have hpi : (groupCohomology.H0Iso C).hom.hom ((groupCohomology.π C 0).hom xc) = a := by
    have h := congrArg (fun m => ModuleCat.Hom.hom m xc)
      (groupCohomology.π_comp_H0Iso_hom C)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ha] using h
  -- Rewrite the RHS through `key`, split the composite, and read off `a`.
  rw [key]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hpi]
  -- Both sides are now `(bridge C 0).inv` of an element of homology.  Reduce to
  -- the homology-level equality.
  congr 1
  -- Goal: `homologyπ z = invariantsToHomCochainH0 C a`.
  -- `iCycles` of `invariantsToHomCochainCyclesH0 C a` is `invariantCochainZero C a`.
  have hRHS : (homCochainComplex C).iCycles 0 ((invariantsToHomCochainCyclesH0 C) a)
      = invariantCochainZero C a := by
    rw [← ModuleCat.comp_apply, invariantsToHomCochainCyclesH0_i]
    rfl
  -- `z` and `invariantsToHomCochainCyclesH0 C a` have the same underlying cochain, so are
  -- the same cycle (`iCycles` mono).
  have hzeq : (homCochainComplex C).iCycles 0 z
      = (homCochainComplex C).iCycles 0 ((invariantsToHomCochainCyclesH0 C) a) :=
    hcorr.trans
      (((invariantCochainZero_cocyclesIso₀_cocyclesMk C (Phi C 0 w) hcoc).symm).trans hRHS.symm)
  have hzc : z = (invariantsToHomCochainCyclesH0 C) a :=
    (ModuleCat.mono_iff_injective ((homCochainComplex C).iCycles 0)).1 inferInstance hzeq
  -- `invariantsToHomCochainH0` factors through `homologyπ` (element level).
  have hcyc : invariantsToHomCochainH0 C a
      = (homCochainComplex C).homologyπ 0 ((invariantsToHomCochainCyclesH0 C) a) := by
    have h := congrArg (fun m : (Rep.invariantsFunctor k G).obj C ⟶ _ => m a)
      (invariantsToHomCochainH0_eq_homologyπ C)
    simpa only [ModuleCat.comp_apply] using h
  calc (homCochainComplex C).homologyπ 0 z
      = (homCochainComplex C).homologyπ 0 ((invariantsToHomCochainCyclesH0 C) a) :=
        congrArg _ hzc
    _ = invariantsToHomCochainH0 C a := hcyc.symm

end groupCohomology
