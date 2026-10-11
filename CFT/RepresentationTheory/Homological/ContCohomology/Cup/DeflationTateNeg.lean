/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationTateNegBridge


/-!
# Class-level deflation on `tateNegClass` in degrees `i ≤ -2`

Final assembly for `profinite-cup-1-1-1-4`, the strictly-negative-range
(`i ≤ -2`, `j = n + 1 ≥ 2`) analogue of the degree-`(-1)`
`deflationTateNegOne_tateNegOneClass`, faithful to
`profinite-cohom:deflation-chain` (blueprint.tex ~5786–5810).

For `A : Rep k G`, `U ⊴ G` finite, `n ≥ 1`, and a (non-equivariant)
`z : (negTerm k G (n+1)).V →ₗ[k] A.V` giving the norm representative
`x = homNorm (negTerm k G (n+1)) A z` with value function `x_z = xOfZ A n z`, the
degree-`Int.negSucc n` deflation `ContinuousCohomology.deflation A U` sends the
Tate class `groupCohomology.tateNegClass A n x_z hx_z` to
`groupCohomology.tateNegClass (Rep.quotientToInvariants A U) n x'_z hx'_z`, where `x'_z` is the
value function of the deflated cochain
`homNorm (negTerm k (G⧸U) (n+1)) (Rep.quotientToInvariants A U)
   ((normToInvariants A U).comp (z.comp (alphaNeg U (n+1)).hom.toLinearMap))`
(the class-level image of the chain-level identity
`ContinuousCohomology.deflHomDeg_homNorm`).

## Route

The assembly (this file) is mechanical:

* `deflation_apply_neg` rewrites `deflation A U (Int.negSucc n) _` as
  `deflationTateNeg A U (Int.negSucc n) n _`;
* the model bridge (`profinite-cup-1-1-1-4-1`) rewrites both the source and the
  target `tateNegClass` into the truncated-Hom `homNorm` presentation
  (`homNormTruncClass` for `n = m + 2 ≥ 2`, `homNormTruncClassOne` for `n = 1`);
* the genuine geometric content — that `deflationTateNeg` carries the truncated-Hom
  `homNorm` class of `z` to the one of the deflated cochain — is isolated in the two
  core transport lemmas `deflationTateNeg_homNormTruncClass` (`n ≥ 2`) and
  `deflationTateNeg_homNormTruncClassOne` (`n = 1`), whose proofs are deferred to
  proof children (`profinite-cup-1-1-1-4-2-1`, `profinite-cup-1-1-1-4-2-2`); they
  consume `deflCochain_homologyMap_eq_deflationTateNeg` and `deflHomDeg_homNorm`.
* the passage from the input cocycle hypothesis `hx_z` (on `xOfZ`) to the
  truncated-Hom cycle hypothesis `hz` used by the `n ≥ 2` bridge is the helper
  `isTruncHomCycle_of_cocycle` (`profinite-cup-1-1-1-4-2-3`).
-/

@[expose] public section

open CategoryTheory
open ContinuousCohomology groupCohomology TateCohomology

namespace ContinuousCohomology

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/Cup/TateExplicit.lean`).
noncomputable local instance instFintypeOfFiniteDTN (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)] [Finite U]
  [DecidableEq (G ⧸ U)]

/-- **From the complete-resolution cocycle condition to the truncated-Hom cycle
condition** (`profinite-cup-1-1-1-4-2`).  For `n = m + 2`, the value-function
cocycle hypothesis on `xOfZ A (m+2) z` is equivalent to the truncated-Hom cycle
condition `IsTruncHomCycle A m z` on `z` (this is the reverse direction of the
equivalence packaged one-way in `isCompleteResolutionCocycle_xOfZ`, via
`reduce_xOfZ` and the differential-compatibility square `truncHomTermIso_comm`).

Proved by running the `isCompleteResolutionCocycle_xOfZ` rewrite chain in reverse
and stripping the injective iso `truncHomTermLEquiv A m`. -/
-- blueprint.tex profinite-cohom:deflation-chain (cocycle ⇒ truncHom cycle)
theorem isTruncHomCycle_of_cocycle (m : ℕ) (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V)
    (hx : TateCohomology.IsCompleteResolutionCocycle A (m + 2) (xOfZ A (m + 2) z)) :
    IsTruncHomCycle A m z := by
  classical
  -- Run the `isCompleteResolutionCocycle_xOfZ` rewrite chain in reverse: from the
  -- cocycle hypothesis, `reduce_d_eq_zero_iff`/`reduce_xOfZ` and
  -- `truncHomTermIso_hom_apply`/`d_def` produce the vanishing of the inhomogeneous
  -- differential on the transported norm representative.
  have h := (TateCohomology.reduce_d_eq_zero_iff A (m + 2) (xOfZ A (m + 2) z)).mpr hx
  rw [show (ComplexShape.down ℕ).next (m + 2) = m + 1 from ChainComplex.next_nat_succ (m + 1),
    reduce_xOfZ, ← truncHomTermIso_hom_apply,
    groupHomology.inhomogeneousChains.d_def] at h
  -- The differential-compatibility square transports the differential through the iso.
  have hcomm := truncHomTermIso_comm A m
  have happ := congrArg
    (fun φ : truncHomTerm A (m + 1) ⟶ (groupHomology.inhomogeneousChains A).X (m + 1) =>
      φ.hom (homNorm (negTerm k G (m + 1 + 2)) A z)) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ] at h
  -- `h : (truncHomTermIso A m).hom (truncHomD A m (homNorm z)) = 0`; strip the
  -- injective iso to conclude the truncHom cycle condition.
  have key : truncHomTermLEquiv A m ((truncHomD A m).hom (homNorm (negTerm k G (m + 1 + 2)) A z))
      = 0 := by
    rw [← truncHomTermIso_hom_apply]; exact h
  exact (truncHomTermLEquiv A m).map_eq_zero_iff.mp key

/-- **Cycle identity from a chain identity**: for a chain map `φ` of complexes of modules, if
`φ` carries the underlying chain of the cycle `x` to that of `y`, then `cyclesMap φ` carries `x`
to `y` (`iCycles` is injective).  Shared by both transport lemmas below. -/
private lemma cyclesMap_hom_eq_of_iCycles {ι : Type*} {c : ComplexShape ι}
    {C D : HomologicalComplex (ModuleCat.{u} k) c} (φ : C ⟶ D) (i : ι) (x : C.cycles i)
    (y : D.cycles i) (h : (φ.f i).hom ((C.iCycles i).hom x) = (D.iCycles i).hom y) :
    (HomologicalComplex.cyclesMap φ i).hom x = y := by
  apply (ModuleCat.mono_iff_injective (D.iCycles i)).1 inferInstance
  rw [← h, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.cyclesMap_i,
    ModuleCat.hom_comp, LinearMap.comp_apply]

omit [DecidableEq G] [DecidablePred (· ∈ U)] [DecidableEq (G ⧸ U)] in
/-- **Index-cast naturality for `deflationTateNeg`** (`profinite-cup-1-1-1-4-2`).
For two propositionally-equal degree indices `i = j` both of the form `-(n+1)`, the
two `deflationTateNeg` maps agree up to the object `eqToHom` casts. -/
private lemma deflationTateNeg_eqToHom_naturality (i j : ℤ) (n : ℕ) [NeZero n]
    (hi : i = -(n + 1)) (hj : j = -(n + 1)) (hij : j = i) :
    eqToHom (show (_root_.tateCohomologyFunctor j).obj A
          = (_root_.tateCohomologyFunctor i).obj A from by rw [hij])
        ≫ deflationTateNeg A U i n hi
      = deflationTateNeg A U j n hj
        ≫ eqToHom (show (_root_.tateCohomologyFunctor j).obj (Rep.quotientToInvariants A U)
            = (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U) from by
              rw [hij]) := by
  subst hij
  simp

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
/-- **Transport of the `homNorm` class through `deflationTateNeg`, `n = m + 2 ≥ 2`**
(`profinite-cup-1-1-1-4-2`).  The degree-`Int.negSucc (m+2)` deflation sends the
truncated-Hom `homNorm` class `homNormTruncClass A m z hz` to the corresponding
class of the deflated cochain
`(normToInvariants A U).comp (z.comp (alphaNeg U (m+2+1)).hom.toLinearMap)`.

This is the geometric heart of the assembly: it consumes
`deflCochain_homologyMap_eq_deflationTateNeg` (the induced map of `deflCochain`
equals `deflationTateNeg`) and `deflHomDeg_homNorm` (the deflated cochain is
`N_{G/U}((α_{-j}^*, (N_U)_*) z)`).

Proved (`profinite-cup-1-1-1-4-2-1`). -/
-- blueprint.tex profinite-cohom:deflation-chain (deflationTateNeg on homNormTruncClass, n ≥ 2)
theorem deflationTateNeg_homNormTruncClass (m : ℕ)
    (z : (negTerm k G (m + 1 + 2)).V →ₗ[k] A.V) (hz : IsTruncHomCycle A m z)
    (hz' : IsTruncHomCycle (Rep.quotientToInvariants A U) m
      ((normToInvariants A U).comp (z.comp (alphaNeg U (m + 2 + 1)).hom.toLinearMap))) :
    (deflationTateNeg A U (Int.negSucc (m + 2)) (m + 2)
        (by rw [Int.negSucc_eq])).hom
        (homNormTruncClass A m z hz)
      = homNormTruncClass (Rep.quotientToInvariants A U) m
          ((normToInvariants A U).comp (z.comp (alphaNeg U (m + 2 + 1)).hom.toLinearMap)) hz' := by
  -- Long proof (≈60 lines), the three questions.  (1) Necessary?  Mostly: three genuinely
  -- distinct steps (cycle identity, the morphism-level square `Ω` reconciling the degree
  -- indices `-(m+3)` / `Int.negSucc (m+2)`, read-off on the class), each a few lines.
  -- (2) Extraction: done — the `iCycles`-injectivity cycle step shared with the `n = 1` lemma is
  -- `cyclesMap_hom_eq_of_iCycles`, the two degree casts share one `hi`.  No construction is wrong
  -- (`deflCochain`, `deflShifted` are tagged wrappers).  (3) Strategy: the blueprint's
  -- (`deflCochain_homologyMap_eq_deflationTateNeg` + `deflHomDeg_homNorm`); not circular.
  classical
  set z' := (normToInvariants A U).comp (z.comp (alphaNeg U (m + 2 + 1)).hom.toLinearMap)
    with hz'eq
  set cA := homNormCycle A m z hz with hcAeq
  set πA := (forget₂ (ModuleCat.{u} k) Ab).map ((truncHomComplex A).homologyπ (m + 1)) cA
    with hπAeq
  -- **Cycle identity**: `cyclesMap (deflCochain A U)` carries the norm-representative
  -- cycle of `z` to the one of the deflated cochain, via the chain identity
  -- `deflHomDeg_homNorm` and the fact that `deflCochain.f (m+1) = deflHomDeg A U (m+3)`.
  have hcyc : (HomologicalComplex.cyclesMap (deflCochain A U) (m + 1)).hom cA
      = homNormCycle (Rep.quotientToInvariants A U) m z' hz' := by
    refine cyclesMap_hom_eq_of_iCycles _ _ _ _ ?_
    rw [show (HomologicalComplex.iCycles (truncHomComplex A) (m + 1)).hom cA
          = homNorm (negTerm k G (m + 1 + 2)) A z from (truncHomComplex A).i_cyclesMk _ _ _ _,
      show (HomologicalComplex.iCycles (truncHomComplex (Rep.quotientToInvariants A U))
          (m + 1)).hom (homNormCycle (Rep.quotientToInvariants A U) m z' hz')
        = homNorm (negTerm k (G ⧸ U) (m + 1 + 2)) (Rep.quotientToInvariants A U) z' from
        (truncHomComplex (Rep.quotientToInvariants A U)).i_cyclesMk _ _ _ _]
    simp only [deflCochain, ModuleCat.hom_ofHom]
    exact deflHomDeg_homNorm A U (m + 1 + 2) z
  -- **KEY** (`deflCochain_homologyMap_eq_deflationTateNeg`): the map induced by
  -- `deflCochain` on homology, read through the homology–duality bridge, is
  -- `deflationTateNeg` in degree `-(m+3)`.
  have hkey := deflCochain_homologyMap_eq_deflationTateNeg A U m
  -- **Morphism-level identity `Ω`**: reconcile the degree index `-(m+3)` with
  -- `Int.negSucc (m+2)` (built into the `eqToHom` cast of `homNormTruncClass`) and
  -- cancel the `(truncHomHomologyIso A m).inv` inside `homNormTruncClass`.
  have hi : (Int.negSucc (m + 2) : ℤ) = -((m : ℤ) + 3) := by
    rw [Int.negSucc_eq]; push_cast; ring
  have castA : (_root_.tateCohomologyFunctor (-((m : ℤ) + 3))).obj A
      = (_root_.tateCohomologyFunctor (Int.negSucc (m + 2))).obj A := by rw [hi]
  have castFix :
    (_root_.tateCohomologyFunctor (-((m : ℤ) + 3))).obj (Rep.quotientToInvariants A U)
      = (_root_.tateCohomologyFunctor (Int.negSucc (m + 2))).obj
          (Rep.quotientToInvariants A U) := by rw [hi]
  have hΦ := deflationTateNeg_eqToHom_naturality A U (Int.negSucc (m + 2)) (-((m : ℤ) + 3))
    (m + 2) (by rw [Int.negSucc_eq]) (by push_cast; ring) hi.symm
  have hΩ : (truncHomHomologyIso A m).hom ≫ eqToHom castA
        ≫ deflationTateNeg A U (Int.negSucc (m + 2)) (m + 2) (by rw [Int.negSucc_eq])
      = HomologicalComplex.homologyMap (deflCochain A U) (m + 1)
        ≫ (truncHomHomologyIso (Rep.quotientToInvariants A U) m).hom ≫ eqToHom castFix := by
    rw [hΦ, ← hkey]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  -- Apply `Ω` to the homology class `πA` and read off both sides.
  have happΩ := congrArg (fun ψ : (truncHomComplex A).homology (m + 1)
      ⟶ (_root_.tateCohomologyFunctor (Int.negSucc (m + 2))).obj (Rep.quotientToInvariants A U) =>
        ψ.hom πA) hΩ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happΩ
  -- Inner identity: `homologyMap (deflCochain) πA` is the class of the deflated cycle.
  have hinner : (HomologicalComplex.homologyMap (deflCochain A U) (m + 1)).hom πA
      = (forget₂ (ModuleCat.{u} k) Ab).map
          ((truncHomComplex (Rep.quotientToInvariants A U)).homologyπ (m + 1))
          (homNormCycle (Rep.quotientToInvariants A U) m z' hz') := by
    rw [hπAeq]
    change (HomologicalComplex.homologyMap (deflCochain A U) (m + 1)).hom
        (((truncHomComplex A).homologyπ (m + 1)).hom cA) = _
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      HomologicalComplex.homologyπ_naturality, ModuleCat.hom_comp, LinearMap.comp_apply, hcyc]
    rfl
  -- Assemble.
  rw [homNormTruncClass, homNormTruncClass, ← hπAeq, happΩ, hinner]

/-- **Transport of the boundary `homNorm` class through `deflationTateNeg`,
`n = 1` (Tate `-2`)** (`profinite-cup-1-1-1-4-2`).  The degree-`Int.negSucc 1`
deflation sends the boundary truncated-Hom class `homNormTruncClassOne A z hx` to
the corresponding boundary class of the deflated cochain
`(normToInvariants A U).comp (z.comp (alphaNeg U (1+1)).hom.toLinearMap)`.

The boundary route is built directly on chains (`homNormTruncClassOne`), so this
is the chain-level analogue of `deflationTateNeg_homNormTruncClass`.

Proof deferred to `profinite-cup-1-1-1-4-2-2`. -/
-- blueprint.tex profinite-cohom:deflation-chain (deflationTateNeg on homNormTruncClassOne, n = 1)
theorem deflationTateNeg_homNormTruncClassOne
    (z : (negTerm k G 2).V →ₗ[k] A.V)
    (hx : TateCohomology.IsCompleteResolutionCocycle A 1 (xOfZ A 1 z))
    (hx' : TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) 1
      (xOfZ (Rep.quotientToInvariants A U) 1
        ((normToInvariants A U).comp (z.comp (alphaNeg U (1 + 1)).hom.toLinearMap)))) :
    (deflationTateNeg A U (Int.negSucc 1) 1
        (by rw [Int.negSucc_eq])).hom
        (homNormTruncClassOne A z hx)
      = homNormTruncClassOne (Rep.quotientToInvariants A U)
          ((normToInvariants A U).comp (z.comp (alphaNeg U (1 + 1)).hom.toLinearMap)) hx' := by
  -- Long proof (≈65 lines), the three questions.  (1) Necessary?  Yes: the `n = 1` boundary
  -- class is built on chains, not on the truncated Hom complex, so the chain identity (through
  -- `deflShifted_f_eq`), the cycle identity and the `H₁`/Tate plumbing must each be done by hand.
  -- (2) Extraction: the cycle step is the shared `cyclesMap_hom_eq_of_iCycles`; the rest is
  -- specific to the boundary presentation.  No construction is wrong.  (3) Strategy: the chain
  -- analogue of `deflationTateNeg_homNormTruncClass`; not circular.
  -- **Machine-checked reduction to the homology-level boundary core.**
  -- The Tate-cohomology plumbing `tateNegIsoHomology`/`tateCohomologyIsoGroupHomology`
  -- (both `= (TateCohomology.isoGroupHomology _ _ _).app _`) cancels formally on
  -- both sides, so the class-level statement collapses to the identity of the two
  -- boundary `H₁` classes under `deflationHomology A U 1`.
  have hcore :
      (deflationHomology A U 1).hom
          ((groupHomology.π A 1).hom (homNormOneCycle A z hx))
        = (groupHomology.π (Rep.quotientToInvariants A U) 1).hom
            (homNormOneCycle (Rep.quotientToInvariants A U)
              ((normToInvariants A U).comp
                (z.comp (alphaNeg U (1 + 1)).hom.toLinearMap)) hx') := by
    classical
    -- Abbreviation for the deflated linear map `z'`.
    set z' := (normToInvariants A U).comp (z.comp (alphaNeg U (1 + 1)).hom.toLinearMap)
      with hz'eq
    -- **Chain identity** (boundary analogue of `deflShifted_f_eq` in degree 0): the
    -- deflation chain map `chainsMap (mk' U) (deflCoeff A U)` in degree `1` carries the
    -- norm-representative chain of `z` to the one of `z'`.  It combines the
    -- degree-`0` conjugation identity `deflShifted_f_eq A U 0` (definitionally the
    -- conjugated `deflHomDeg A U 2`) with the load-bearing `deflHomDeg_homNorm`.
    have hchain : ((groupHomology.chainsMap (QuotientGroup.mk' U) (deflCoeff A U)).f 1).hom
          (truncHomTermLEquiv A 0 (homNorm (negTerm k G 2) A z))
        = truncHomTermLEquiv (Rep.quotientToInvariants A U) 0
            (homNorm (negTerm k (G ⧸ U) 2) (Rep.quotientToInvariants A U) z') := by
      rw [← deflShifted_f_eq A U 0]
      simp only [deflShifted, HomologicalComplex.comp_f, truncHomComplexIso_hom_f,
        truncHomComplexIso_inv_f, ModuleCat.hom_comp, LinearMap.comp_apply, deflCochain,
        ModuleCat.hom_ofHom]
      rw [← truncHomTermIso_hom_apply A 0, Iso.hom_inv_id_apply, deflHomDeg_homNorm A U 2 z,
        truncHomTermIso_hom_apply]
    -- **Cycle identity** via `iCycles` mono (`cyclesMap` carries the source boundary
    -- `1`-cycle to the target's), using `HomologicalComplex.cyclesMap_i`,
    -- `iCycles_homNormOneCycle`, and the chain identity `hchain`.
    have hcyc : (groupHomology.cyclesMap (QuotientGroup.mk' U) (deflCoeff A U) 1).hom
          (homNormOneCycle A z hx)
        = homNormOneCycle (Rep.quotientToInvariants A U) z' hx' := by
      refine cyclesMap_hom_eq_of_iCycles _ _ _ _ ?_
      rw [show (groupHomology.iCycles A 1).hom (homNormOneCycle A z hx)
            = truncHomTermLEquiv A 0 (homNorm (negTerm k G 2) A z) from
          iCycles_homNormOneCycle A z hx, hchain,
        iCycles_homNormOneCycle (Rep.quotientToInvariants A U) z' hx']
    -- **Assemble** via `deflationHomology_eq_map` and `π` naturality (`π_map`).
    rw [deflationHomology_eq_map A U 1]
    have happ2 := congrArg (fun ψ : groupHomology.cycles A 1
        ⟶ groupHomology (Rep.quotientToInvariants A U) 1 => ψ.hom (homNormOneCycle A z hx))
      (groupHomology.π_map (QuotientGroup.mk' U) (deflCoeff A U) 1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ2
    rw [happ2, hcyc]
  rw [homNormTruncClassOne, homNormTruncClassOne, deflationTateNeg_eq]
  -- Break the composite morphism application into its three factors.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- `tateNegIsoHomology A _ 1 _` and `tateCohomologyIsoGroupHomology A _ 1 _` are the
  -- same iso (proof-irrelevant `hmn`), so `.hom` cancels the `.inv` inside
  -- `homNormTruncClassOne A`, leaving the source boundary `H₁` class.
  rw [show (ContinuousCohomology.tateNegIsoHomology A (Int.negSucc 1) 1
            (by rw [Int.negSucc_eq])).hom.hom
            ((TateCohomology.tateCohomologyIsoGroupHomology A (Int.negSucc 1) 1
              (by rw [Int.negSucc_eq])).inv.hom
              ((groupHomology.π A 1).hom (homNormOneCycle A z hx)))
          = (groupHomology.π A 1).hom (homNormOneCycle A z hx) from
      (TateCohomology.tateCohomologyIsoGroupHomology A (Int.negSucc 1) 1
          (by rw [Int.negSucc_eq])).inv_hom_id_apply _]
  -- Apply the homology-level core, then repackage as the target boundary class.
  rw [hcore]
  rfl

/-- **Class-level deflation on `tateNegClass` in degrees `i ≤ -2`**
(`profinite-cohom:deflation-chain`, `i ≤ -2` analogue of
`deflationTateNegOne_tateNegOneClass`).

`deflation A U (Int.negSucc n)` sends `tateNegClass A n (xOfZ A n z) hx_z` to
`tateNegClass (Rep.quotientToInvariants A U) n (xOfZ (Rep.quotientToInvariants A U) n z') hx'_z`,
where the deflated cochain's linear map `z'` is
`(normToInvariants A U).comp (z.comp (alphaNeg U (n+1)).hom.toLinearMap)`, i.e. the
class-level image of the chain-level identity `deflHomDeg_homNorm`.

The proof case-splits on the degree boundary: `n = 1` (Tate `-2`) uses the
chain-level boundary bridge/transport, `n = m + 2 ≥ 2` uses the homology-level
truncated-Hom bridge/transport. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, deflation on tateNegClass)
theorem deflation_tateNegClass (n : ℕ) [NeZero n]
    (z : (negTerm k G (n + 1)).V →ₗ[k] A.V)
    (hx_z : TateCohomology.IsCompleteResolutionCocycle A n (xOfZ A n z))
    (hx'_z : TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) n
      (xOfZ (Rep.quotientToInvariants A U) n
        ((normToInvariants A U).comp (z.comp (alphaNeg U (n + 1)).hom.toLinearMap))))
    (hi : (Int.negSucc n : ℤ) ≤ 0) :
    (deflation A U (Int.negSucc n) hi).hom
        (groupCohomology.tateNegClass A n (xOfZ A n z) hx_z)
      = groupCohomology.tateNegClass (Rep.quotientToInvariants A U) n
          (xOfZ (Rep.quotientToInvariants A U) n
            ((normToInvariants A U).comp (z.comp (alphaNeg U (n + 1)).hom.toLinearMap)))
          hx'_z := by
  rw [deflation_apply_neg A U (Int.negSucc n) hi n (by rw [Int.negSucc_eq])]
  obtain rfl | ⟨m, rfl⟩ : n = 1 ∨ ∃ m, n = m + 2 := by
    rcases n with _ | _ | m
    · exact absurd rfl (NeZero.ne (0 : ℕ))
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · -- Boundary `n = 1` (Tate `-2`): chain-level bridge and transport.
    rw [tateNegClass_eq_homNormTruncClassOne A z hx_z,
      deflationTateNeg_homNormTruncClassOne A U z hx_z hx'_z,
      ← tateNegClass_eq_homNormTruncClassOne (Rep.quotientToInvariants A U)
        ((normToInvariants A U).comp (z.comp (alphaNeg U (1 + 1)).hom.toLinearMap)) hx'_z]
  · -- `n = m + 2 ≥ 2`: homology-level truncated-Hom bridge and transport.
    have hz : IsTruncHomCycle A m z := isTruncHomCycle_of_cocycle A m z hx_z
    have hz' : IsTruncHomCycle (Rep.quotientToInvariants A U) m
        ((normToInvariants A U).comp (z.comp (alphaNeg U (m + 2 + 1)).hom.toLinearMap)) :=
      isTruncHomCycle_of_cocycle (Rep.quotientToInvariants A U) m _ hx'_z
    rw [show hx_z = isCompleteResolutionCocycle_xOfZ A m z hz from Subsingleton.elim _ _,
      tateNegClass_eq_homNormTruncClass A m z hz,
      deflationTateNeg_homNormTruncClass A U m z hz hz',
      show hx'_z = isCompleteResolutionCocycle_xOfZ (Rep.quotientToInvariants A U) m _ hz' from
        Subsingleton.elim _ _,
      ← tateNegClass_eq_homNormTruncClass (Rep.quotientToInvariants A U) m
        ((normToInvariants A U).comp (z.comp (alphaNeg U (m + 2 + 1)).hom.toLinearMap)) hz']

end ContinuousCohomology
