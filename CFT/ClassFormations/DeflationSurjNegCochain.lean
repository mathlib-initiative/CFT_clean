/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.DeflationCupProjection
import CFT.ClassFormations.DeflationChainsTerm
import CFT.ClassFormations.RestrictedDeflationNeg

/-!
# The Tate degree `q ≤ -2` cochain form of the honest surjection deflation

This module realises the `q ≤ -2` (`q = Int.negSucc n`, `n ≥ 1`, homology degree
`n`) branch of the general `q ≤ 0` deflation cochain form
(`class-formations-…-4-3-2-1`), the deflation analogue of
`tateSurjInflation_tateCocycleClass_gen`.  It is the branch that literally
realises the plain-coefficient chains term `deflationChainsTerm`.

The plain-coefficient descent `deflation_tateNeg_desc_plain` pins the honest
degree-`(≤ -2)` deflation `CFT.ProfiniteCohomology.deflation A U (Int.negSucc n)`
on the concrete `Zⁱ/Bⁱ` homology models to the five-factor term-level lift
`deflationTermNegLift` (whose middle factor is `deflationChainsTerm A U n`),
factor-by-factor via the three plain induced-homology `mkQ` identities
`tateNegIsoHomology_hom_mkQ`, `deflationHomology_mkQ`, `tateNegIsoHomology_inv_mkQ`.
This is the arbitrary-`A U` version of `deflationTateNeg_desc`
(`DeflationLayerNegLift.lean`), which proves the same descent in the level-compact
layer tower.

The surjection deliverable `tateSurjDeflation_tateNegClass` then specialises
`A := Rep.res π Y`, `U := π.ker`, unfolds `tateSurjDeflation` into
`deflation (Rep.res π Y) π.ker (Int.negSucc n) ≫ (compatible-pair iso).inv`, and
keeps the compatible-pair `.inv` coefficient relabel to `Y` as the outer factor.

## Main statements

* `CFT.ClassFormations.deflationTermNegLift` — the five-factor term-level lift
  underlying the degree-`(≤ -2)` deflation on `tateComplex`.
* `CFT.ClassFormations.deflation_tateNeg_desc_plain` — plain-coefficient descent
  identity (arbitrary `A U`).
* `CFT.ClassFormations.tateSurjDeflation_tateNegClass` — the surjection `q ≤ -2`
  cochain form (the deliverable).
-/

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

/-- Module-local `Fintype` from `Finite` (replaces port-source's file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD rule 1). -/
private noncomputable local instance instFintypeOfFiniteDSNC (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

section Plain

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite U]

/-- **A chain map's degree-`n` component carries chains cocycles to chains
cocycles.**  Local re-derivation of the private helper `chainsMap_f_mem_ker_sc_g`
of `DeflationLayerNegLift.lean`: `(K.sc n).g = K.d n (c.next n)` and `φ` commutes
with the boundary, so `z ∈ ker (X.sc n).g` implies `φ.f n z ∈ ker (Y.sc n).g`. -/
private lemma chainsMap_f_mem_ker_sc_g'
    {X Y : HomologicalComplex (ModuleCat.{u} k) (ComplexShape.down ℕ)}
    (φ : X ⟶ Y) (n : ℕ) (z : X.X n)
    (hz : ((X.sc n).g).hom z = 0) :
    ((Y.sc n).g).hom ((φ.f n).hom z) = 0 := by
  have hzd : (X.d n ((ComplexShape.down ℕ).next n)).hom z = 0 := by
    have := hz; simp only [HomologicalComplex.shortComplexFunctor_obj_g] at this; exact this
  have hcomm := φ.comm n ((ComplexShape.down ℕ).next n)
  have h2 := congrArg (fun m : X.X n ⟶ Y.X ((ComplexShape.down ℕ).next n) => m.hom z) hcomm
  simp only [ModuleCat.comp_apply] at h2
  have hgoal : (Y.d n ((ComplexShape.down ℕ).next n)).hom ((φ.f n).hom z) = 0 := by
    rw [h2, hzd, map_zero]
  simp only [HomologicalComplex.shortComplexFunctor_obj_g]
  exact hgoal

/-- **The explicit degree-`Int.negSucc n` term-level lift of the plain-coefficient
deflation** (arbitrary `A U`): the five-factor `ModuleCat` composite of the
degree-matched term maps of the three homology factors of `deflationTateNeg`,
`restrictionXIso(A).inv ≫ tateNegTermHom A n ≫ deflationChainsTerm A U n
  ≫ tateNegTermInv (Rep.quotientToInvariants A U) n
  ≫ restrictionXIso(Rep.quotientToInvariants A U).hom`.
Arbitrary-`A U` analogue of `deflationTateNegLift` (`DeflationLayerNegLift.lean`),
which specialises the layer tower. -/
-- blueprint.tex profinite-cohom:deflation (clause (i), degrees i = -(n+1) ≤ -2)
noncomputable def deflationTermNegLift (n : ℕ) :
    (tateComplex A).X (Int.negSucc n) ⟶
      (tateComplex (Rep.quotientToInvariants A U)).X (Int.negSucc n) :=
  ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
        (i := n) (i' := Int.negSucc n)
        (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).inv
      ≫ tateNegTermHom A n
      ≫ deflationChainsTerm A U n
      ≫ tateNegTermInv (Rep.quotientToInvariants A U) n
      ≫ ((tateComplex (Rep.quotientToInvariants A U)).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1)) (i := n) (i' := Int.negSucc n)
          (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)).hom

-- A transparent wrapper (the five-factor composite of known term maps): tagged so consumers
-- read the composite at `.implicit` (PORT_STANDARD rule 3).
attribute [implicit_reducible] deflationTermNegLift

set_option backward.isDefEq.respectTransparency.types false in
/-- **Cocycle preservation of `deflationTermNegLift`**: the term-level lift carries
the Tate cocycles `ker ((tateComplex A).sc (Int.negSucc n)).g` into the target
Tate cocycles.  Each of the five factors is a cocycle-preserving map, threaded
factor by factor: `restrictionXIso.inv` then `tateNegTermHom` by
`tateNegTermHom_mem_ker`; the middle `deflationChainsTerm` by
`chainsMap_f_mem_ker_sc_g'` on `chainsMap (mk' U) (deflCoeff A U)`; `tateNegTermInv`
then `restrictionXIso.hom` by `tateNegTermInv_restrictionXIso_mem_cycles`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i), degrees i = -(n+1) ≤ -2)
lemma deflationTermNegLift_mem_cycles (n : ℕ) [NeZero n] :
    ∀ z ∈ LinearMap.ker ((tateComplex A).sc (Int.negSucc n)).g.hom,
      (deflationTermNegLift A U n).hom z ∈
        LinearMap.ker ((tateComplex (Rep.quotientToInvariants A U)).sc (Int.negSucc n)).g.hom := by
  intro z hz
  have h1 := tateNegTermHom_mem_ker A n ⟨z, hz⟩
  have h2 := chainsMap_f_mem_ker_sc_g'
    (groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U)) n
    _ (LinearMap.mem_ker.mp h1)
  have h3 := tateNegTermInv_restrictionXIso_mem_cycles (Rep.quotientToInvariants A U) n
    ⟨_, LinearMap.mem_ker.mpr h2⟩
  simpa only [deflationTermNegLift, deflationChainsTerm, ModuleCat.hom_comp,
    LinearMap.comp_apply] using h3

set_option backward.isDefEq.respectTransparency.types false in
/-- **Descent identity pinning the plain-coefficient degree-`(≤ -2)` deflation to
`deflationTermNegLift`** (arbitrary `A U`).  On the concrete `Zⁱ/Bⁱ` homology
models `((tateComplex ·).sc (Int.negSucc n)).moduleCatHomologyIso`, the honest
deflation `deflation A U (Int.negSucc n)` sends the class of a Tate cocycle `z` to
the class of its `deflationTermNegLift`-image.  Arbitrary-`A U` analogue of
`deflationTateNeg_desc` (`DeflationLayerNegLift.lean`): unfold `deflation` (via
`deflation_apply_neg` / `deflationTateNeg_eq`) into the three homology factors
`tateNegIsoHomology.hom ≫ deflationHomology ≫ tateNegIsoHomology.inv` and rewrite
factor-by-factor with `tateNegIsoHomology_hom_mkQ`, `deflationHomology_mkQ`,
`tateNegIsoHomology_inv_mkQ`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i), degrees i = -(n+1) ≤ -2)
lemma deflation_tateNeg_desc_plain (n : ℕ) [NeZero n]
    (hi : (Int.negSucc n : ℤ) ≤ 0)
    (z : ↥(LinearMap.ker ((tateComplex A).sc (Int.negSucc n)).g.hom)) :
    ((tateComplex (Rep.quotientToInvariants A U)).sc (Int.negSucc n)).moduleCatHomologyIso.hom.hom
        ((CFT.ProfiniteCohomology.deflation A U (Int.negSucc n) hi).hom
          (((tateComplex A).sc (Int.negSucc n)).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨(deflationTermNegLift A U n).hom z.val,
              deflationTermNegLift_mem_cycles A U n z.val z.property⟩ :
            ↥(LinearMap.ker
                ((tateComplex (Rep.quotientToInvariants A U)).sc (Int.negSucc n)).g.hom)) := by
  -- Length (~49 lines): necessary — one cocycle-membership step per factor of the five-factor
  -- deflation composite (`hz1`–`hz3`), each peeled through its homology iso. The `peel` helper is
  -- `Iso.eq_inv_apply`-shaped and local; the factor lemmas are already separate
  -- (`tateNegIsoHomology_hom_mkQ`, `deflationHomology_mkQ`, `tateNegIsoHomology_inv_mkQ`).
  -- Strategy direct, not circular.
  have hres : (ComplexShape.embeddingUpIntLE (-1)).f n = Int.negSucc n := by
    simp only [ComplexShape.embeddingUpIntLE_f]; omega
  -- peel helper: `e.hom x = y → x = e.inv y` for a `ModuleCat` iso.
  have peel : ∀ {W₁ W₂ : ModuleCat.{u} k} (e : W₁ ≅ W₂) (x : W₁) (y : W₂),
      e.hom.hom x = y → x = e.inv.hom y := by
    intro W₁ W₂ e x y hxy
    rw [← hxy, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  -- Unfold the deflation into the three homology factors.
  rw [CFT.ProfiniteCohomology.deflation_apply_neg A U (Int.negSucc n) hi n
      (Int.negSucc_eq n ▸ rfl),
    CFT.ProfiniteCohomology.deflationTateNeg_eq A U (Int.negSucc n) n
      (Int.negSucc_eq n ▸ rfl)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Factor 1+2 (`restrictionXIso.inv ≫ tateNegTermHom`): chains cocycle.
  have hz1 : (tateNegTermHom A n).hom
      (((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
          (i := n) (i' := Int.negSucc n) hres).inv.hom z.val)
      ∈ LinearMap.ker ((groupHomology.inhomogeneousChains A).sc n).g.hom :=
    tateNegTermHom_mem_ker A n z
  have h1 := peel _ _ _ (tateNegIsoHomology_hom_mkQ A n z hz1)
  set t1 : LinearMap.ker ((groupHomology.inhomogeneousChains A).sc n).g.hom :=
    ⟨_, hz1⟩ with ht1
  -- Factor 3 (`deflationChainsTerm`): chains cocycle (component of a chain map).
  have hz2 : (deflationChainsTerm A U n).hom t1.val
      ∈ LinearMap.ker
          ((groupHomology.inhomogeneousChains (Rep.quotientToInvariants A U)).sc n).g.hom := by
    exact chainsMap_f_mem_ker_sc_g'
      (groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U))
      n t1.val (LinearMap.mem_ker.mp t1.2)
  have h2 := peel _ _ _ (deflationHomology_mkQ A U n t1 hz2)
  set t2 : LinearMap.ker
      ((groupHomology.inhomogeneousChains (Rep.quotientToInvariants A U)).sc n).g.hom :=
    ⟨_, hz2⟩ with ht2
  -- Factor 4+5 (`tateNegTermInv ≫ restrictionXIso.hom`): Tate cocycle.
  have hz3 : ((tateComplex (Rep.quotientToInvariants A U)).restrictionXIso
          (ComplexShape.embeddingUpIntLE (-1))
          (i := n) (i' := Int.negSucc n) hres).hom.hom
        ((tateNegTermInv (Rep.quotientToInvariants A U) n).hom t2.val)
      ∈ LinearMap.ker ((tateComplex (Rep.quotientToInvariants A U)).sc (Int.negSucc n)).g.hom :=
    tateNegTermInv_restrictionXIso_mem_cycles (Rep.quotientToInvariants A U) n t2
  have h3 := peel _ _ _ (tateNegIsoHomology_inv_mkQ (Rep.quotientToInvariants A U) n t2 hz3)
  set t3 : LinearMap.ker ((tateComplex (Rep.quotientToInvariants A U)).sc (Int.negSucc n)).g.hom :=
    ⟨_, hz3⟩ with ht3
  rw [h1, h2, h3, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  -- Close by the underlying-vector equality: the five-factor composite is `t3.val`.
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [ht3]
  simp only [deflationTermNegLift, deflationChainsTerm, ModuleCat.hom_comp,
    LinearMap.comp_apply, ht2, ht1]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Class-level form of `deflation_tateNeg_desc_plain`.**  Cancelling the outer
`moduleCatHomologyIso.hom`, the honest degree-`(≤ -2)` deflation sends the class
of the Tate cocycle `z` to the class of its `deflationTermNegLift`-image, both in
the abstract homology model. -/
-- blueprint.tex profinite-cohom:deflation (clause (i), degrees i = -(n+1) ≤ -2)
lemma deflation_apply_negClass (n : ℕ) [NeZero n]
    (hi : (Int.negSucc n : ℤ) ≤ 0)
    (z : ↥(LinearMap.ker ((tateComplex A).sc (Int.negSucc n)).g.hom)) :
    (CFT.ProfiniteCohomology.deflation A U (Int.negSucc n) hi).hom
        (((tateComplex A).sc (Int.negSucc n)).moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk z))
      = ((tateComplex (Rep.quotientToInvariants A U)).sc
            (Int.negSucc n)).moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk
            (⟨(deflationTermNegLift A U n).hom z.val,
                deflationTermNegLift_mem_cycles A U n z.val z.property⟩ :
              ↥(LinearMap.ker
                  ((tateComplex (Rep.quotientToInvariants A U)).sc (Int.negSucc n)).g.hom))) := by
  have h := deflation_tateNeg_desc_plain A U n hi z
  have h' := congrArg
    (fun w => ((tateComplex (Rep.quotientToInvariants A U)).sc
      (Int.negSucc n)).moduleCatHomologyIso.inv.hom w) h
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] at h'
  exact h'

end Plain

section Surj

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

-- `port-source` pinned `attribute [local instance 100000] Rep.hV2 Submodule.module` here (the
-- `Rep.hV2` half is dead since `TechDebt.md` §C17); the port standard (rule 1) forbids
-- `attribute [local instance]`, so a named section-local instance carries the `Submodule.module`
-- datum (idiom of `CFT/ProfiniteCup/LayerEvalPairingBridge.lean`). Without it the
-- `Submodule.Quotient.mk z` of the statement below synthesizes `AddCommGroup.toIntModule` on the
-- `LinearMap.ker` carrier instead of `Submodule.module`.
section

private noncomputable local instance (priority := 100000) instSubmoduleModuleDSNC
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) :
    Module R p :=
  Submodule.module p

-- blueprint.tex eq:finrec-infl-cup — A-side quotient deflation, degrees q ≤ -2
set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **The Tate degree `q ≤ -2` cochain form of the honest surjection deflation**
(the deliverable, `class-formations-…-4-3-2-1-2`).  For `π : Γ' ↠ Γ` surjective,
`Y : Rep ℤ Γ`, and `n ≥ 1` (so `q = Int.negSucc n ≤ -2`, homology degree `n`), the
honest quotient deflation `tateSurjDeflation π hπ Y (Int.negSucc n)` sends the
class of a Tate cocycle `z` (at degree `Int.negSucc n` of `Rep.res π Y`) to the
compatible-pair `.inv` coefficient relabel (to `Y`) of the class of the
`deflationChainsTerm (Rep.res π Y) π.ker n`-image of the transported
representative (packaged inside `deflationTermNegLift`).

`tateSurjDeflation` is `deflation (Rep.res π Y) π.ker (Int.negSucc n)` followed by
`(tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) (resFixedTrivIso …)).inv`;
the deflation leg is rewritten by `deflation_apply_negClass` and the compatible-pair
`.inv` relabel to `Y` is kept as the outer factor.  This is the `q ≤ -2` deflation
analogue of `tateSurjInflation_tateCocycleClass_gen`. -/
theorem tateSurjDeflation_tateNegClass (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (Y : Rep ℤ Γ) (n : ℕ) [NeZero n] (hq : (Int.negSucc n : ℤ) ≤ 0)
    (z : ↥(LinearMap.ker ((tateComplex (Rep.res π Y)).sc (Int.negSucc n)).g.hom)) :
    (tateSurjDeflation π hπ Y (Int.negSucc n) hq).hom
        (((tateComplex (Rep.res π Y)).sc (Int.negSucc n)).moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk z))
      = (Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ)
            (resFixedTrivIso π (kerQuotEquiv π hπ)
              (fun x => by
                simp only [kerQuotEquiv, QuotientGroup.quotientKerEquivOfSurjective,
                  QuotientGroup.quotientKerEquivOfRightInverse, MulEquiv.coe_mk,
                  Equiv.coe_fn_mk, QuotientGroup.kerLift_mk]) Y)
            (Int.negSucc n)).inv.hom
          (((tateComplex (Rep.quotientToInvariants (Rep.res π Y) π.ker)).sc
              (Int.negSucc n)).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk
              (⟨(deflationTermNegLift (Rep.res π Y) π.ker n).hom z.val,
                  deflationTermNegLift_mem_cycles (Rep.res π Y) π.ker n z.val z.property⟩ :
                ↥(LinearMap.ker
                    ((tateComplex (Rep.quotientToInvariants (Rep.res π Y) π.ker)).sc
                      (Int.negSucc n)).g.hom)))) := by
  simp only [tateSurjDeflation, ModuleCat.comp_apply]
  rw [deflation_apply_negClass (Rep.res π Y) π.ker n hq z]

end

end Surj

end CFT.ClassFormations
