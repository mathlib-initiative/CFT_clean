/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstances

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeamNorm

public import CFT.RepresentationTheory.Homological.TateCohomology.DiagonalHomEquivComp

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalBasis

public import CFT.RepresentationTheory.Homological.ContCohomology.NegativeStandardComplex

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDualityChainIso

public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Cup: Tate cohomology as the cohomology of `Hom_G(X_•, A)` (`cup:tate`)

This module provides the **comparison bridge** requested by the first sentence of
the blueprint proof of `\label{cup:tate}` ("tensoring the identifications
`Hom_G(X_•, A)`"): it identifies Mathlib's Tate cohomology `Ĥⁿ(G, A)`
(`tateCohomology`, the homology of `tateComplex A`) with the
cohomology of the cochain complex `Hom_G(X_•, A)`, where
`X_• = TateCohomology.completeStandardComplex k G` is the two-sided complete
standard resolution packaged as `TateCohomology.completeStandardResolution`.

The cochain complex `Hom_G(X_•, A)` is Mathlib's `ChainComplex.linearYonedaObj`:
in degree `i` it is the `k`-module of `G`-maps `X_i ⟶ A`, and its differential is
precomposition with `∂`.  Its homology in degree `n` is the object that the
diagonal-approximation cup product of `cup-12-1` acts on; exposing the named
isomorphism here lets that diagonal machinery act on Tate cohomology.

## Main declaration

* `groupCohomology.tateCohomologyIsoLinearYonedaHomology` — for finite `G`, `A : Rep k G`
  and `n : ℤ`, a canonical isomorphism
  `Ĥⁿ(G, A) ≅ Hⁿ(Hom_G(X_•, A))`.

## Implementation notes

The proof reuses the resolution-comparison machinery already present in
`TateCohomology` (`CompleteResolution.lift` / `liftHomotopy` and the derived
`CompleteResolution.homologyIsoOp`, plus the `CompleteResolution` instance
`completeStandardResolution`): Tate cohomology is resolution-independent, so any
two complete `k[G]`-resolutions give homology-isomorphic `Hom_G(-, A)` complexes.
It remains to identify `tateComplex A` with the `Hom_G(-, A)` complex of *some*
complete resolution; this identification and the transport are the substance of
the deferred proof task `cup-12-2-1-1`.
-/

@[expose] public section

open CategoryTheory

namespace groupCohomology

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied the enumeration of `G` with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/DiagonalDifferential.lean` does.
noncomputable local instance fintypeOfFiniteTateComp : Fintype G := Fintype.ofFinite G

-- BUMP (A.1): the component isos live on `↧(eval.obj (barComplex) ⟶ A)`, which is only
-- `default`-defeq to `(barComplex.linearYonedaObj k A).X i`; the differential-square proof
-- rewrites through that seam, so the Mathlib-sanctioned option is set for this definition.
set_option backward.isDefEq.respectTransparency false in
/-- **Bar → standard transport of the linear-Yoneda cochain complex.** Applying
the contravariant `Hom_{Rep}(-, A)` functor to Mathlib's bar↔standard resolution
comparison `Rep.barComplex.isoStandardComplex` gives an isomorphism of the
`Hom_G(-, A)` cochain complexes.  In degree `i` the component is precomposition
with `isoStandardComplex.inv` (i.e. `Linear.homCongr` along the resolution iso).
This is the reusable transport that lets Mathlib's `inhomogeneousCochainsIso`
(stated against the *bar* resolution) land on the *standard* resolution used by
the complete standard complex. -/
-- blueprint.tex cup:tate (first sentence) — positive-degree resolution transport
@[implicit_reducible]
noncomputable def linearYonedaBarStandardIso (A : Rep k G) :
    (Rep.barComplex k G).linearYonedaObj k A ≅
      (Rep.standardComplex k G).linearYonedaObj k A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (Linear.homCongr k
        ((HomologicalComplex.eval (Rep k G) (ComplexShape.down ℕ) i).mapIso
          (Rep.barComplex.isoStandardComplex k G)) (Iso.refl A)).toModuleIso)
    (by
      rintro i j (rfl : i + 1 = j)
      refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
      simp only [ChainComplex.linearYonedaObj_d, ModuleCat.hom_comp, LinearMap.comp_apply,
        LinearEquiv.toModuleIso_hom]
      erw [Linear.leftComp_apply, Linear.homCongr_apply, Linear.homCongr_apply,
        Linear.leftComp_apply]
      simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_inv, HomologicalComplex.eval_map]
      -- goal: `standard.d ≫ inv i ≫ f = inv (i+1) ≫ bar.d ≫ f`; this is the naturality
      -- of `isoStandardComplex.inv` (the differential compatibility square).
      exact ((Rep.barComplex.isoStandardComplex k G).inv.comm_assoc (i + 1) i f).symm)

/-- **Nonnegative-degree cochain identification.** The inhomogeneous cochain
complex `groupCohomology.inhomogeneousCochains A` is isomorphic to the
`Hom_G(-, A)` cochain complex of the *standard* resolution `Rep.standardComplex`.
Obtained from Mathlib's `inhomogeneousCochainsIso` (bar resolution) transported
along `linearYonedaBarStandardIso`. -/
-- blueprint.tex cup:tate (first sentence) — nonnegative half of the identification
@[implicit_reducible]
noncomputable def inhomogeneousCochainsStandardIso (A : Rep k G) :
    groupCohomology.inhomogeneousCochains A ≅
      (Rep.standardComplex k G).linearYonedaObj k A :=
  groupCohomology.inhomogeneousCochainsIso A ≪≫ linearYonedaBarStandardIso A

omit [Finite G] in
open CategoryTheory.Linear in
-- BUMP (A.1): unfolds `linearYonedaBarStandardIso` (see the option on that definition).
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`0` description of `inhomogeneousCochainsStandardIso`.** The
degree-`0` component of the isomorphism
`inhomogeneousCochainsStandardIso A` sends a degree-`0` inhomogeneous cochain
`f : (Fin 0 → G) → A` to the `G`-map `(Rep.standardComplex k G).X 0 ⟶ A`
given by `(Rep.diagonalHomEquiv k G 0 A).symm f`.

Both sides unfold to the composite
`(Rep.diagonalSuccIsoFree k G 0).hom ≫ (Rep.freeLiftLEquiv k G (Fin 0 → G) A).symm f`:
the LHS is `inhomogeneousCochainsIso.hom.f 0` (which is
`(freeLiftLEquiv …).symm`) postcomposed with `linearYonedaBarStandardIso.hom.f 0`
(precomposition with `isoStandardComplex.inv.f 0 = (diagonalSuccIsoFree k G 0).hom`),
and `diagonalHomEquiv = homCongr (diagonalSuccIsoFree) (refl) ≪≫ₗ freeLiftLEquiv`
unfolds its `.symm` to the same composite. -/
-- blueprint.tex cup:tate (first sentence) — degree-0 cochain identification
theorem inhomogeneousCochainsStandardIso_hom_f_zero (A : Rep k G)
    (f : (Fin 0 → G) → A) :
    ((inhomogeneousCochainsStandardIso A).hom.f 0).hom f
      = (Rep.diagonalHomEquiv k G 0 A).symm f := by
  simp only [inhomogeneousCochainsStandardIso, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  simp only [groupCohomology.inhomogeneousCochainsIso, linearYonedaBarStandardIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f]
  simp only [Iso.symm_hom, LinearEquiv.toModuleIso_inv]
  simp only [Rep.diagonalHomEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  rw [Linear.homCongr_symm_apply, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
  -- `erw` kept: plain `rw` cannot find `(homCongr _ _ _) _` — its carrier is
  -- `eval.obj barComplex ⟶ A`, only default-defeq to `(linearYonedaObj …).X 0` (upstream).
  erw [Linear.homCongr_apply]
  simp only [Iso.refl_hom, Iso.refl_inv, Category.comp_id, Functor.mapIso_inv,
    HomologicalComplex.eval_map]
  rw [Rep.barComplex.isoStandardComplex]
  simp only [HomologicalComplex.Hom.isoOfComponents_inv_f, Iso.symm_inv]
  congr 1

omit [Finite G] in
open CategoryTheory.Linear in
-- BUMP (A.1): unfolds `linearYonedaBarStandardIso` (see the option on that definition).
set_option backward.isDefEq.respectTransparency false in
/-- **General degree-`n` description of `inhomogeneousCochainsStandardIso`.** For
`f : (Fin n → G) → A`, the degree-`n` component of
`inhomogeneousCochainsStandardIso A` sends `f` to
`isoStandardComplex.inv.f n ≫ (freeLiftLEquiv …).symm f`: precomposition with the
bar↔standard resolution comparison of the bar-resolution lift of `f`.  This is the
composite `inhomogeneousCochainsIso.hom.f n` (which is `(freeLiftLEquiv …).symm`)
followed by `linearYonedaBarStandardIso.hom.f n` (`homCongr` with
`isoStandardComplex.inv.f n`, i.e. precomposition). -/
-- blueprint.tex cup:tate (first sentence) — degree-n cochain identification
theorem inhomogeneousCochainsStandardIso_hom_f (A : Rep k G) (n : ℕ)
    (f : (Fin n → G) → A) :
    ((inhomogeneousCochainsStandardIso A).hom.f n).hom f
      = (Rep.barComplex.isoStandardComplex k G).inv.f n ≫
          (Rep.freeLiftLEquiv k G (Fin n → G) A).symm f := by
  simp only [inhomogeneousCochainsStandardIso, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  simp only [groupCohomology.inhomogeneousCochainsIso, linearYonedaBarStandardIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f]
  simp only [Iso.symm_hom, LinearEquiv.toModuleIso_inv]
  rw [LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
  -- `erw` kept: plain `rw` cannot find `(homCongr _ _ _) _` — its carrier is
  -- `eval.obj barComplex ⟶ A`, only default-defeq to `(linearYonedaObj …).X n` (upstream).
  erw [Linear.homCongr_apply]
  simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_inv, HomologicalComplex.eval_map]
  rw [ModuleCat.hom_ofHom]
  rfl

-- Coefficient naturality of the free-module lift equivalence is provided by the
-- single-source-of-truth lemma `TateCohomology.freeLiftLEquiv_symm_naturality`
-- (CFT/Foundations/Shapiro.lean); it is reused directly at the `rw` site in
-- CochainDescent.lean rather than duplicated here.

/-- **Nonnegative-degree component iso for `tateComplexIsoLinearYoneda`.** For
`n : ℕ`, the degree-`n` term of the Tate cochain complex `tateComplex A` is the
inhomogeneous cochain module `Hom_G(k[G^{n+1}], A)`; it is `k`-linearly
isomorphic to the degree-`n` term of the `Hom_G(X_•, A)` complex of the complete
standard resolution.  Both are `Hom_G((Rep.standardComplex k G).X n, A)` by
`completeStandardComplex.X_ofNat` and Mathlib's `tateComplex` positive half
(`tateComplex.evalNonneg`).  This is the reusable nonnegative half consumed by
the assembly task `cup-12-2-1-1-1-4`. -/
-- blueprint.tex cup:tate (first sentence) — nonnegative-degree component iso
@[implicit_reducible]
noncomputable def tateComplexIsoLinearYoneda.componentPos (A : Rep k G) (n : ℕ) :
    (tateComplex A).X (n : ℤ) ≅
      ((TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A).X
        (n : ℤ) :=
  (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
    (inhomogeneousCochainsStandardIso A)

/-- **Differential compatibility of the nonnegative-degree component isos.** The
component isomorphisms `tateComplexIsoLinearYoneda.componentPos` commute with the
cochain differentials `d n (n+1)` on the Tate complex and on the `Hom_G(X_•, A)`
complex of the complete standard resolution, in every nonnegative degree `n`.
This is the naturality square that the assembly task `cup-12-2-1-1-1-4` feeds to
`HomologicalComplex.Hom.isoOfComponents`. -/
-- blueprint.tex cup:tate (first sentence) — nonnegative-degree differential square
theorem tateComplexIsoLinearYoneda.componentPos_comm (A : Rep k G) (n : ℕ) :
    (tateComplexIsoLinearYoneda.componentPos A n).hom ≫
        ((TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A).d
          (n : ℤ) ((n : ℤ) + 1)
      = (tateComplex A).d (n : ℤ) ((n : ℤ) + 1) ≫
          (tateComplexIsoLinearYoneda.componentPos A (n + 1)).hom := by
  have hcomm := (inhomogeneousCochainsStandardIso A).hom.comm n (n + 1)
  rw [ChainComplex.linearYonedaObj_d] at hcomm
  rw [tateComplex_d_ofNat, ChainComplex.linearYonedaObj_d]
  -- Both differentials are `Linear.leftComp` with the standard-resolution
  -- differential: on the LHS `completeStandardComplex.d (n+1) n = standardComplex.d`
  -- (`completeStandardComplex.d_ofNat`, definitionally); `componentPos` is
  -- `eval.mapIso` of `inhomogeneousCochainsStandardIso`, defeq to its `f n`.
  exact hcomm

open CategoryTheory.Linear in
/-- **Negative-degree dualisation `k`-equivalence (`cup:tate`).** For `A : Rep k G`,
`G` finite, the module of inhomogeneous chains `⊕_{Gⁿ} A = (Fin n → G) →₀ A` is
`k`-linearly isomorphic to `Hom_G(X_{-1-n}, A)`, where `X_{-1-n}` is the term
`(dualStandardComplex k G).X n` of the negative (dual) half of the complete
standard resolution.

The chain of identifications is: `(Fin n → G) →₀ A ≃ ((Fin n → G) → A)`
(`Finsupp.linearEquivFunOnFinite`, valid since `Fin n → G` is finite);
`((Fin n → G) → A) ≃ (k[Gⁿ⁺¹] ⟶ A)` (Mathlib `Rep.diagonalHomEquiv`, the
adjunction identifying `Hom_G` out of the diagonal permutation module with
functions `Gⁿ → A`); and `(k[Gⁿ⁺¹] ⟶ A) ≃ ((dualStandardComplex k G).X n ⟶ A)`
by precomposing with the self-duality `TateCohomology.dualStandardComplex_xIso`
(`X_{-1-n}^* ≅ k[Gⁿ⁺¹]`). -/
-- blueprint.tex cup:tate (negative half: dualised inhomogeneous chains)
@[implicit_reducible]
noncomputable def tateComplexIsoLinearYoneda.componentNegEquiv (A : Rep k G) (n : ℕ) :
    ((Fin n → G) →₀ A) ≃ₗ[k]
      ((TateCohomology.dualStandardComplex k G).X n ⟶ A) :=
  letI : DecidableEq G := Classical.decEq G
  Finsupp.linearEquivFunOnFinite k A (Fin n → G) ≪≫ₗ
    (Rep.diagonalHomEquiv k G n A).symm ≪≫ₗ
    (homCongr k (TateCohomology.dualStandardComplex_xIso k G n) (Iso.refl A)).symm

/-- **Strictly-negative-degree component isomorphism for `tateComplexIsoLinearYoneda`.**
In degree `Int.negSucc n` the Tate complex is the inhomogeneous chains
`(groupHomology.inhomogeneousChains A).X n` and the `Hom_G(X_•, A)` complex is
`Hom_G((dualStandardComplex k G).X n, A)`; this packages `componentNegEquiv` as
the corresponding `ModuleCat k` isomorphism. -/
-- blueprint.tex cup:tate (negative half: dualised inhomogeneous chains)
@[implicit_reducible]
noncomputable def tateComplexIsoLinearYoneda.componentNeg (A : Rep k G) (n : ℕ) :
    (tateComplex A).X (Int.negSucc n) ≅
      ((TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A).X
        (Int.negSucc n) :=
  (tateComplexIsoLinearYoneda.componentNegEquiv A n).toModuleIso

open scoped Classical in
/-- **Unfolding of `componentNegEquiv` as a composite.** For `c : (Fin m → G) →₀ A`,
`componentNegEquiv A m c` is `dualStandardComplex_xIso.hom` precomposed with
the `Rep.diagonalHomEquiv`-transpose of the associated function.  This exposes the
self-duality iso `dualStandardComplex_xIso` and reduces the transpose combinatorics
to the permutation module `Rep.ofMulAction k G (Fin m → G)`.  Follows from
`Linear.homCongr_symm_apply` (with `Iso.refl A`). -/
-- blueprint.tex cup:tate (negative half) — componentNegEquiv unfolded through the self-duality
lemma tateComplexIsoLinearYoneda.componentNegEquiv_eq (A : Rep k G) (m : ℕ)
    (c : (Fin m → G) →₀ A) :
    tateComplexIsoLinearYoneda.componentNegEquiv A m c
      = (TateCohomology.dualStandardComplex_xIso k G m).hom ≫
          (Rep.diagonalHomEquiv k G m A).symm
            (Finsupp.linearEquivFunOnFinite k A (Fin m → G) c) := by
  simp only [tateComplexIsoLinearYoneda.componentNegEquiv, LinearEquiv.trans_apply,
    Linear.homCongr_symm_apply, Iso.refl_inv, Category.comp_id]

open scoped Classical in
/-- **Common tail of the first-slot value bridges.**  If `v` is sent by the self-duality
`dualStandardComplex_xIso.hom` to the permutation-basis single `single u 1`, then
`componentNegEquiv A n (reduce A n x)` takes the value `ρ(u 0) (x (partialProd …))` on `v`.
Both `componentNegEquiv_reduce_termIso_inv_single` and `…_dsx_inv_single` are this lemma
applied to their own element-level cancellation `key` (extracted per PORT_STANDARD.md rule 7:
the two proofs shared this 15-line tail verbatim). -/
lemma tateComplexIsoLinearYoneda.componentNegEquiv_reduce_apply_of_xIso_hom
    (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) (u : Fin (n + 1) → G)
    (v : (TateCohomology.dualStandardComplex k G).X n)
    (hv : (TateCohomology.dualStandardComplex_xIso k G n).hom.hom v
      = MonoidAlgebra.single u 1) :
    (Rep.Hom.hom (tateComplexIsoLinearYoneda.componentNegEquiv A n
          (TateCohomology.reduce A n x))) v
      = A.ρ (u 0) ((x : (Fin (n + 1) → G) → A)
          (Fin.partialProd (fun i : Fin n => (u i.castSucc)⁻¹ * u i.succ))) := by
  classical
  rw [tateComplexIsoLinearYoneda.componentNegEquiv_eq, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, hv, TateCohomology.diagonalHomEquiv_symm_apply]
  -- Identify `linearEquivFunOnFinite (reduce A n x)` on the tuple with `x ∘ partialProd`.
  congr 1
  rw [Finsupp.linearEquivFunOnFinite_apply, TateCohomology.reduce_apply_single_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp

open scoped Classical in
/-- **First-slot negative-degree value bridge.**  The value of the negative-degree
dualisation map `componentNegEquiv A n (reduce A n x)` on a `termIso (Int.negSucc n)`
permutation-basis single `single u 1` is the `ρ`-twisted evaluation of the
equivariant value function `x` on the partial-product section of `u`.

This is the transparency-clean home-module bridge consumed by the negative-degree
cup residual contraction (`CFT/Cup/TateNegCupCochainICycles.lean`).  Proving it
*here* — next to `componentNegEquiv`, where `termIso (Int.negSucc n)` unfolds to
`eqToIso (X_negSucc) ≪≫ dualStandardComplex_xIso` naturally — sidesteps the
transparency blocker that arises when the `X.X (Int.negSucc n) ≡ (dualStandardComplex
k G).X n` defeq (`completeStandardComplex.X_negSucc`) must be abstracted by `rw`
in the downstream module.

Proof: unfold `componentNegEquiv` as the composite `dualStandardComplex_xIso.hom ≫
(diagonalHomEquiv n A).symm F` (`componentNegEquiv_eq`); cancel
`dualStandardComplex_xIso.hom` against `termIso.inv` (whose negative half is
`dualStandardComplex_xIso.inv ≫ eqToHom (X_negSucc).symm`) at the morphism level
(`hmor`/`hcomp`), transferred to the element level by a `congrArg` that is
well-typed and cheap; then read off `(diagonalHomEquiv n A).symm F` on the
generator via `diagonalHomEquiv_symm_apply` and identify
`F (reduce A n x) = x ∘ partialProd` via `reduce_apply_single_sum`. -/
-- blueprint.tex cup:tate (negative half) — value of `componentNegEquiv ∘ reduce` on a basis single
lemma tateComplexIsoLinearYoneda.componentNegEquiv_reduce_termIso_inv_single
    (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) (u : Fin (n + 1) → G) :
    (Rep.Hom.hom (tateComplexIsoLinearYoneda.componentNegEquiv A n
          (TateCohomology.reduce A n x)))
        ((Rep.Hom.hom (termIso k G (Int.negSucc n)).inv) (MonoidAlgebra.single u 1))
      = A.ρ (u 0) ((x : (Fin (n + 1) → G) → A)
          (Fin.partialProd (fun i : Fin n => (u i.castSucc)⁻¹ * u i.succ))) := by
  -- `dualStandardComplex_xIso.hom` cancels `termIso.inv` at the morphism level.
  have hmor : (termIso k G (Int.negSucc n)).inv ≫
        (TateCohomology.dualStandardComplex_xIso k G n).hom
      = 𝟙 (Rep.ofMulAction k G (Fin (n + 1) → G)) := by
    have ht : (termIso k G (Int.negSucc n)).inv
        = (TateCohomology.dualStandardComplex_xIso k G n).inv ≫
            eqToHom (TateCohomology.completeStandardComplex.X_negSucc k G n).symm := rfl
    rw [ht]
    simp
  -- Element-level cancellation: `dualStandardComplex_xIso.hom` undoes `termIso.inv`
  -- on the basis single.  Both sides live in `Rep.ofMulAction` so `simpa` may
  -- rewrite the composite `.hom` without ever abstracting the ill-typed
  -- `X.X (negSucc n) ≡ (dualStandardComplex).X n` juxtaposition.
  have key : (TateCohomology.dualStandardComplex_xIso k G n).hom.hom
        ((Rep.Hom.hom (termIso k G (Int.negSucc n)).inv) (MonoidAlgebra.single u 1))
      = MonoidAlgebra.single u 1 := by
    have h := congrArg (fun m => (Rep.Hom.hom m) (MonoidAlgebra.single u 1)) hmor
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
    exact h
  exact tateComplexIsoLinearYoneda.componentNegEquiv_reduce_apply_of_xIso_hom A n x u _ key

open scoped Classical in
/-- **Native first-slot value on the `dualStandardComplex_xIso` single.**  The
native-domain twin of `componentNegEquiv_reduce_termIso_inv_single`: the value of
`componentNegEquiv A n (reduce A n x)` on the *native* `dualStandardComplex_xIso`-basis
single is the `ρ`-twisted evaluation of `x` on the partial-product section of `u`.

Proved here in the home module — next to `componentNegEquiv`, where
`componentNegEquiv_eq` and the self-duality `inv_hom_id` unfold transparently —
rather than downstream, where relating the two basis-single spellings under the
opaque `componentNegEquiv` application whnf-diverges.  The proof mirrors
`componentNegEquiv_reduce_termIso_inv_single`, cancelling
`dualStandardComplex_xIso.hom` directly against its own `.inv` (`inv_hom_id`) with
no seam `eqToHom` in play. -/
-- blueprint.tex cup:tate (negative half) — native value of componentNegEquiv ∘ reduce on a single
lemma tateComplexIsoLinearYoneda.componentNegEquiv_reduce_dsx_inv_single
    (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) (u : Fin (n + 1) → G) :
    (Rep.Hom.hom (tateComplexIsoLinearYoneda.componentNegEquiv A n
          (TateCohomology.reduce A n x)))
        ((Rep.Hom.hom (TateCohomology.dualStandardComplex_xIso k G n).inv)
          (MonoidAlgebra.single u 1))
      = A.ρ (u 0) ((x : (Fin (n + 1) → G) → A)
          (Fin.partialProd (fun i : Fin n => (u i.castSucc)⁻¹ * u i.succ))) := by
  -- Element-level cancellation: `dualStandardComplex_xIso.hom` undoes its own `.inv`
  -- on the basis single, straight from `inv_hom_id`.
  have key : (TateCohomology.dualStandardComplex_xIso k G n).hom.hom
        ((Rep.Hom.hom (TateCohomology.dualStandardComplex_xIso k G n).inv)
          (MonoidAlgebra.single u 1))
      = MonoidAlgebra.single u 1 := by
    have h := congrArg (fun m => (Rep.Hom.hom m) (MonoidAlgebra.single u 1))
      (TateCohomology.dualStandardComplex_xIso k G n).inv_hom_id
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
    exact h
  exact tateComplexIsoLinearYoneda.componentNegEquiv_reduce_apply_of_xIso_hom A n x u _ key

omit [Finite G] in
/-- Underlying-map description of `MonoidalClosed.pre i` in `Rep k G`:
precomposition with `i`.  Local copy of the `private` lemma in
`CFT/Foundations/InvariantsIhom.lean` (proof route identical). -/
private theorem pre_app_hom_apply {N M : Rep k G} (i : N ⟶ M) (V : Rep k G)
    (φ : M.V →ₗ[k] V.V) :
    ((MonoidalClosed.pre i).app V).hom.toLinearMap φ = φ ∘ₗ i.hom.toLinearMap :=
  -- BUMP (A.1): the old `uncurry_injective`/`rw [uncurry_pre, uncurry_eq]` route no longer
  -- unifies through the `ihom` carrier; `(pre i).app V = ihomPrecomp i V` is definitional, so
  -- reuse the single-source-of-truth description.
  TateCohomology.pre_app_hom_apply' i φ

/-- Value of the dual-basis map `(MonoidAlgebra.basis S k).toDual` on a `single`: the pairing
of a vector `x` with the basis functional dual to `single v c` is `c * x.coeff v`. -/
-- BUMP (B.1): `Finsupp.basisSingleOne` on `S →₀ k` → `MonoidAlgebra.basis S k` on `k[S]`,
-- coefficient `x v` → `x.coeff v`.
private lemma toDual_single_apply {S : Type u} [DecidableEq S]
    (x : MonoidAlgebra k S) (v : S) (c : k) :
    (MonoidAlgebra.basis S k).toDual x (MonoidAlgebra.single v c) = c * x.coeff v := by
  have hv : (MonoidAlgebra.single v c : MonoidAlgebra k S)
      = c • (MonoidAlgebra.basis S k) v := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single', mul_one]
  rw [hv, map_smul, smul_eq_mul, Module.Basis.toDual_apply_left]
  rfl

open scoped Classical in
/-- **Transpose kernel (KEY LEMMA).** Transported through the self-duality
`dualStandardComplex_xIso`, the `k`-linear transpose differential
`(dualStandardComplex k G).d n (n+1)` of the standard-complex deletion faces is
the negative-degree insertion-summed differential `negDiff (n+1)` on the
permutation module `Rep.ofMulAction k G (Fin (n+1) → G)`.  This is the statement
that the transpose of the alternating deletion faces
`(g₀,…,gₙ₊₁) ↦ ∑ (-1)ⁱ (g₀,…,ĝᵢ,…,gₙ₊₁)` is insertion at each position, summed
over all of `G`, with signs — realised concretely via the dual-basis pairing of
`Rep.ofMulActionDualIso`. -/
-- blueprint.tex cup:tate (negative half: transpose ↔ inhomogeneous-chains differential)
lemma tateComplexIsoLinearYoneda.componentNegEquiv_transposeE (n : ℕ) :
    (TateCohomology.dualStandardComplex_xIso k G n).inv ≫
        (TateCohomology.dualStandardComplex k G).d n (n + 1) ≫
        (TateCohomology.dualStandardComplex_xIso k G (n + 1)).hom
      = ContinuousCohomology.negDiff (k := k) (G := G) (n + 1) := by
  -- BUMP (B.1): the old dual-basis pairing computation (`Finsupp.lhom_ext` twice,
  -- `Finsupp.basisSingleOne.toDual`) is replaced by the home-module coface formula
  -- `dualStandardComplex_xIso_conj_d`, which is exactly this identity on generators.
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext
    (MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_)
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  rw [TateCohomology.dualStandardComplex_xIso_conj_d,
    ContinuousCohomology.negDiff_hom_apply, ContinuousCohomology.negD_single]
  simp only [one_mul]

-- blueprint.tex cup:tate (negative half) — degree-0 base case of the transpose kernel
/-- **Degree-0 base case** of `componentNegEquiv_transposeComm`.  The truncated
Hom-complex `τ_{≤-2} Hom_G(X_•, A)` does not reach cohomological degree `-1`, so
this lowest-degree instance of the insertion↔inhomogeneous-chains transpose is
not covered by `ContinuousCohomology.truncHomTermIso_comm` and is proved
directly (`negD 1` inserts at the two positions `p = 0, 1`, matching the
first-face and single `Fin.contractNth` deletion terms of `d A 0`). -/
-- Long proof (≈88 tactic lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Yes: this is the degree-0 base case that the general transpose
--   machinery (`truncHomTermIso_comm`, degrees ≥ 1) does not cover, so it is a direct
--   computation: evaluate both sides on generators `single w 1` (8 lines), name the two insertion
--   positions `p = 0, 1` (`hval*`/`hfun*`, 16 lines), reduce by `k`-linearity to `c = single g a`
--   (8 lines), and select the unique surviving term of each `∑ τ ∈ G` (`S1`/`S2`, 24 lines).
-- * A general lemma to extract, or a construction to fix? The only repeated shape is `S1`/`S2`,
--   but they select through different translations (`x⁻¹ * w 0` vs `(w 0)⁻¹ * x`) under
--   different outer maps, so a common lemma would take as many lines to instantiate as it saves.
--   No construction is at fault: `negD`/`negDiff` are tagged transparent wrappers.
-- * Suboptimal or circular? No; nothing used here depends on the degree ≥ 1 kernel below.
lemma tateComplexIsoLinearYoneda.componentNegEquiv_transposeComm_zero (A : Rep k G)
    (c : (Fin 1 → G) →₀ A) :
    ContinuousCohomology.negDiff (k := k) (G := G) 1 ≫
        (Rep.diagonalHomEquiv k G 1 A).symm
          (Finsupp.linearEquivFunOnFinite k A (Fin 1 → G) c)
      = (Rep.diagonalHomEquiv k G 0 A).symm
          (Finsupp.linearEquivFunOnFinite k A (Fin 0 → G)
            (groupHomology.inhomogeneousChains.d A 0 c)) := by
  classical
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext ?_
  -- BUMP (B.1): `k[Fin 1 → G]` is a `MonoidAlgebra` structure; ext via `MonoidAlgebra.lhom_ext'`
  -- and generators `MonoidAlgebra.single`.
  refine MonoidAlgebra.lhom_ext' fun w => LinearMap.ext_ring ?_
  simp only [Rep.hom_comp, LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply]
  -- value of the negative-degree transpose morphism on a single generator
  have symm_single : ∀ (r : k) (x : Fin 2 → G),
      (Rep.Hom.hom ((Rep.diagonalHomEquiv k G 1 A).symm
          (Finsupp.linearEquivFunOnFinite k A (Fin 1 → G) c))) (MonoidAlgebra.single x r)
        = r • A.ρ (x 0) (c fun i => (x i.castSucc)⁻¹ * x i.succ) := by
    intro r x
    rw [show (MonoidAlgebra.single x r : MonoidAlgebra k (Fin 2 → G))
          = r • MonoidAlgebra.single x (1 : k) by
        rw [MonoidAlgebra.smul_single', mul_one], map_smul,
      ContinuousCohomology.diagonalHomEquiv_symm_apply,
      Finsupp.linearEquivFunOnFinite_apply]
  rw [ContinuousCohomology.negDiff_hom_apply, ContinuousCohomology.negD_single, map_sum]
  simp only [map_sum, symm_single]
  rw [ContinuousCohomology.diagonalHomEquiv_symm_apply, Finsupp.linearEquivFunOnFinite_apply]
  rw [Fin.sum_univ_two]
  -- the two insertion positions `p = 0` (`Fin.cons`, sign +1) and `p = 1` (`Fin.snoc`, sign -1)
  have hval0 : ∀ x : G, (Fin.insertNth 0 x w : Fin 2 → G) 0 = x := by
    intro x; rw [Fin.insertNth_zero']; simp
  have hfun0 : ∀ x : G,
      (fun i : Fin 1 => ((Fin.insertNth 0 x w : Fin 2 → G) i.castSucc)⁻¹
          * (Fin.insertNth 0 x w : Fin 2 → G) i.succ)
        = fun _ : Fin 1 => x⁻¹ * w 0 := by
    intro x; funext i; fin_cases i; rw [Fin.insertNth_zero']; simp
  have hval1 : ∀ x : G, (Fin.insertNth 1 x w : Fin 2 → G) 0 = w 0 := by
    intro x
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.insertNth_last']; simp
  have hfun1 : ∀ x : G,
      (fun i : Fin 1 => ((Fin.insertNth 1 x w : Fin 2 → G) i.castSucc)⁻¹
          * (Fin.insertNth 1 x w : Fin 2 → G) i.succ)
        = fun _ : Fin 1 => (w 0)⁻¹ * x := by
    intro x; funext i; fin_cases i
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.insertNth_last']; simp [Fin.snoc]
  simp only [hval0, hfun0, hval1, hfun1, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_mul, mul_one, one_smul, neg_one_smul]
  clear symm_single
  -- both sides are `k`-linear in `c`; reduce to `c = single g a`
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 h1 h2 =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, neg_add, Finset.sum_add_distrib] at *
    rw [← h1, ← h2]; abel
  | single g a =>
    rw [groupHomology.inhomogeneousChains.d_single]
    have hg0 : (fun _ : Fin 1 => (w 0 * (g 0)⁻¹)⁻¹ * w 0) = g := by
      funext i; obtain rfl : i = 0 := Subsingleton.elim i 0; group
    have hg1 : (fun _ : Fin 1 => (w 0)⁻¹ * (w 0 * g 0)) = g := by
      funext i; obtain rfl : i = 0 := Subsingleton.elim i 0; group
    -- the τ-sum at position `p = 0` selects `τ = w 0 * (g 0)⁻¹`
    have S1 : (∑ x : G, (A.ρ x) (Finsupp.single g a (fun _ : Fin 1 => x⁻¹ * w 0)))
        = A.ρ (w 0 * (g 0)⁻¹) a := by
      rw [Finset.sum_eq_single_of_mem (w 0 * (g 0)⁻¹) (Finset.mem_univ _)]
      · rw [hg0, Finsupp.single_eq_same]
      · intro x _ hx
        rw [Finsupp.single_eq_of_ne, map_zero]
        intro heq
        apply hx
        have h2 := congrFun heq.symm 0
        have : x = w 0 * (g 0)⁻¹ := by rw [h2]; group
        exact this
    -- the τ-sum at position `p = 1` selects `τ = w 0 * g 0`
    have S2 : (∑ x : G, (A.ρ (w 0)) (Finsupp.single g a (fun _ : Fin 1 => (w 0)⁻¹ * x)))
        = A.ρ (w 0) a := by
      rw [Finset.sum_eq_single_of_mem (w 0 * g 0) (Finset.mem_univ _)]
      · rw [hg1, Finsupp.single_eq_same]
      · intro x _ hx
        rw [Finsupp.single_eq_of_ne, map_zero]
        intro heq
        apply hx
        have h2 := congrFun heq.symm 0
        have : x = w 0 * g 0 := by rw [h2]; group
        exact this
    rw [Finset.sum_neg_distrib, S1, S2]
    -- evaluate the `d A 0 (single g a)` term at the empty tuple
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, eq_iff_true_of_subsingleton, ite_true]
    rw [map_add, map_mul]
    simp only [Module.End.mul_apply]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, map_neg]

/-- **Insertion ↔ inhomogeneous-chains differential kernel.** Precomposition with
the negative-degree insertion differential `negDiff (n+1)` corresponds, under the
`Rep.diagonalHomEquiv`-transpose, to the inhomogeneous-chains differential
`(inhomogeneousChains A).d (n+1) n` (first-face + `Fin.contractNth` deletions).
This is the transpose bookkeeping analogous to `truncHomTermIso_comm` /
`negD_partialProd_transpose` in
`CFT/ProfiniteCohomology/HomologyDualityChainIso.lean`, here in the
`Rep.diagonalHomEquiv` coordinates `(x i.castSucc)⁻¹ * x i.succ`. -/
-- blueprint.tex cup:tate (negative half: transpose ↔ inhomogeneous-chains differential)
lemma tateComplexIsoLinearYoneda.componentNegEquiv_transposeComm (A : Rep k G) (n : ℕ)
    (c : (Fin (n + 1) → G) →₀ A) :
    ContinuousCohomology.negDiff (k := k) (G := G) (n + 1) ≫
        (Rep.diagonalHomEquiv k G (n + 1) A).symm
          (Finsupp.linearEquivFunOnFinite k A (Fin (n + 1) → G) c)
      = (Rep.diagonalHomEquiv k G n A).symm
          (Finsupp.linearEquivFunOnFinite k A (Fin n → G)
            ((groupHomology.inhomogeneousChains A).d (n + 1) n c)) := by
  classical
  rw [groupHomology.inhomogeneousChains.d_def]
  rcases n with _ | m
  · -- Base case `n = 0`: handled by the direct computation lemma above.
    exact tateComplexIsoLinearYoneda.componentNegEquiv_transposeComm_zero A c
  · -- Inductive range `n = m + 1`: this is exactly the differential compatibility
    -- `truncHomTermIso_comm` of the (τ_{≤-2}) truncated Hom-complex, transported back
    -- through the degree-wise duality equivalence `truncHomTermLEquiv`.
    have h := congrArg
      (fun ψ : ContinuousCohomology.truncHomTerm A (m + 1) ⟶ _ =>
        (ModuleCat.Hom.hom ψ)
          ((ContinuousCohomology.truncHomTermLEquiv A (m + 1)).symm c))
      (ContinuousCohomology.truncHomTermIso_comm A m)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ContinuousCohomology.truncHomD_hom_apply] at h
    rw [ContinuousCohomology.truncHomTermIso_hom_apply,
      ContinuousCohomology.truncHomTermIso_hom_apply, LinearEquiv.apply_symm_apply] at h
    -- `h : (inhomogeneousChains.d A (m+1)) c
    --        = truncHomTermLEquiv A m (negDiff (m+2) ≫ (truncHomTermLEquiv A (m+1)).symm c)`
    have h' := congrArg (ContinuousCohomology.truncHomTermLEquiv A m).symm h
    rw [LinearEquiv.symm_apply_apply] at h'
    -- `h' : (truncHomTermLEquiv A m).symm ((d A (m+1)) c)
    --         = negDiff (m+2) ≫ (truncHomTermLEquiv A (m+1)).symm c`
    rw [show (Rep.diagonalHomEquiv k G (m + 1 + 1) A).symm
            (Finsupp.linearEquivFunOnFinite k A (Fin (m + 1 + 1) → G) c)
          = (ContinuousCohomology.truncHomTermLEquiv A (m + 1)).symm c from by
            simp only [ContinuousCohomology.truncHomTermLEquiv, LinearEquiv.trans_symm,
              LinearEquiv.symm_symm, LinearEquiv.trans_apply],
      show (Rep.diagonalHomEquiv k G (m + 1) A).symm
            (Finsupp.linearEquivFunOnFinite k A (Fin (m + 1) → G)
              (groupHomology.inhomogeneousChains.d A (m + 1) c))
          = (ContinuousCohomology.truncHomTermLEquiv A m).symm
              (groupHomology.inhomogeneousChains.d A (m + 1) c) from by
            simp only [ContinuousCohomology.truncHomTermLEquiv, LinearEquiv.trans_symm,
              LinearEquiv.symm_symm, LinearEquiv.trans_apply]]
    exact h'.symm

open scoped Classical in
lemma tateComplexIsoLinearYoneda.componentNegEquiv_d_comm (A : Rep k G) (n : ℕ)
    (c : (Fin (n + 1) → G) →₀ A) :
    (TateCohomology.dualStandardComplex k G).d n (n + 1) ≫
        (tateComplexIsoLinearYoneda.componentNegEquiv A (n + 1)) c
      = (tateComplexIsoLinearYoneda.componentNegEquiv A n)
          ((groupHomology.inhomogeneousChains A).d (n + 1) n c) := by
  -- `d ≫ xIso(n+1).hom = xIso(n).hom ≫ negDiff (n+1)` from the transpose kernel.
  have hd : (TateCohomology.dualStandardComplex k G).d n (n + 1) ≫
        (TateCohomology.dualStandardComplex_xIso k G (n + 1)).hom
      = (TateCohomology.dualStandardComplex_xIso k G n).hom ≫
          ContinuousCohomology.negDiff (k := k) (G := G) (n + 1) := by
    rw [← tateComplexIsoLinearYoneda.componentNegEquiv_transposeE (k := k) (G := G) n,
      ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [tateComplexIsoLinearYoneda.componentNegEquiv_eq,
    tateComplexIsoLinearYoneda.componentNegEquiv_eq, ← Category.assoc, hd, Category.assoc,
    tateComplexIsoLinearYoneda.componentNegEquiv_transposeComm]

/-- **Differential compatibility of the negative components.** The
strictly-negative-degree component isomorphisms `componentNeg` commute with the
differentials `d (negSucc (n+1)) (negSucc n)` on both complexes (the
inhomogeneous-chains differential on the Tate side, and precomposition with the
dual-resolution differential on the `Hom_G(X_•, A)` side).

The proof reduces the two `ModuleCat`-level differentials to their concrete
descriptions — `ChainComplex.linearYonedaObj_d` (precomposition with the dual
differential, via `completeStandardComplex.d_negSucc`) on the `Hom_G(X_•, A)`
side, and `tateComplex_d_neg` (the inhomogeneous-chains differential) on the Tate
side — and then applies the transpose core `componentNegEquiv_d_comm`. -/
-- blueprint.tex cup:tate (negative half: differential compatibility)
lemma tateComplexIsoLinearYoneda.componentNeg_d_comm (A : Rep k G) (n : ℕ) :
    (tateComplexIsoLinearYoneda.componentNeg A (n + 1)).hom ≫
        ((TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A).d
          (Int.negSucc (n + 1)) (Int.negSucc n) =
      (tateComplex A).d (Int.negSucc (n + 1)) (Int.negSucc n) ≫
        (tateComplexIsoLinearYoneda.componentNeg A n).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  have hd : (tateComplex A).d (Int.negSucc (n + 1)) (Int.negSucc n)
      = (groupHomology.inhomogeneousChains A).d (n + 1) n := tateComplex_d_neg A n
  simp only [tateComplexIsoLinearYoneda.componentNeg, LinearEquiv.toModuleIso_hom,
    ChainComplex.linearYonedaObj_d, hd]
  exact tateComplexIsoLinearYoneda.componentNegEquiv_d_comm A n c

/-- **Norm seam compatibility for `tateComplexIsoLinearYoneda`.** The seam of the
two complexes at the connecting degrees `-1 → 0` (up-shape `ComplexShape.up ℤ`).
On the Tate complex the differential `d (-1) 0` is the Tate norm `Rep.tateNorm`
(`tateComplex_d_neg_one`); on the `Hom_G(X_•, A)` complex the differential
`d (-1) 0` is precomposition with the resolution seam
`(completeStandardComplex k G).d 0 (-1) = completeSeam k G` (`= ε ≫ μ`,
`completeStandardComplex.d_zero_negOne_eq`), again the norm `N_G`.  This is the
seam square consumed by the assembly task `cup-12-2-1-1-1-4`. -/
-- blueprint.tex cup:tate (norm seam: `d (-1) 0` matches on both complexes)
-- Long proof (≈53 tactic lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Mostly: the square is `N_G` on both sides, but each side reaches it
--   through its own carrier — `(tateComplex A).X (-1)` (the evaluated Tate norm `htn`, 8 lines)
--   and `(standardComplex k G).X 0` (ext on generators, then reindex `g ↦ g * c 0`, 25 lines).
-- * A general lemma to extract, or a construction to fix? The seam-side input is already the
--   extracted `completeSeam_comp_dualXIso_eq_norm`; the remaining `change`s are forced by Mathlib's
--   `tateComplex`/`linearYonedaObj` carriers (upstream, not ours — seamcheck residual has no
--   `CFT.*` definition after tagging `completeStandardComplexConnectData`).
-- * Suboptimal or circular? No: the degree-0 value lemmas it uses are proved independently above.
theorem tateComplexIsoLinearYoneda.comm_seam (A : Rep k G) :
    (tateComplexIsoLinearYoneda.componentNeg A 0).hom ≫
        ((TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A).d
          (-1) 0
      = (tateComplex A).d (-1) 0 ≫ (tateComplexIsoLinearYoneda.componentPos A 0).hom := by
  rw [tateComplex_d_neg_one, ChainComplex.linearYonedaObj_d]
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  dsimp only [TateCohomology.completeStandardResolution, tateComplexIsoLinearYoneda.componentNeg,
    tateComplexIsoLinearYoneda.componentPos]
  simp only [TateCohomology.completeStandardComplex.d_zero_negOne,
    LinearEquiv.toModuleIso_hom, Functor.mapIso_hom, HomologicalComplex.eval_map]
  change TateCohomology.completeSeam k G ≫ tateComplexIsoLinearYoneda.componentNegEquiv A 0 f
      = (inhomogeneousCochainsStandardIso A).hom.f 0 (A.tateNorm.hom f)
  classical
  -- View `f` as the inhomogeneous chain `(Fin 0 → G) →₀ A`.
  set f' : (Fin 0 → G) →₀ A := f with hf'
  -- Value of the Tate norm at degree 0: the constant function `_ ↦ N_G (f default)`.
  have htn : (ModuleCat.Hom.hom A.tateNorm) f
      = fun _ : Fin 0 → G => Representation.norm A.ρ (f' default) := by
    rw [Rep.tateNorm_eq]
    funext y
    -- BUMP (A.1): `Finsupp.lsum_apply`/`sum_fintype` no longer match through the
    -- `(tateComplex A).X (-1)` carrier; state the evaluated form on `f'` (definitional).
    change (Finsupp.lsum k fun _ : Fin 0 → G => LinearMap.pi fun _ : Fin 0 → G => A.ρ.norm) f' y
      = A.ρ.norm (f' default)
    rw [Finsupp.lsum_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [Fintype.sum_unique, LinearMap.pi_apply]
  rw [htn, inhomogeneousCochainsStandardIso_hom_f_zero,
    tateComplexIsoLinearYoneda.componentNegEquiv_eq, ← Category.assoc,
    TateCohomology.completeSeam_comp_dualXIso_eq_norm]
  -- Both sides are Rep-homs `standardComplex.X 0 ⟶ A`; compare on the generators
  -- `single c 1` of `X₀ = k[G¹]`.
  -- BUMP (A.1/B.1): the old route through `(diagonalHomEquiv 0 A).injective` and
  -- `rw [diagonalHomEquiv_apply]` cannot abstract the `(standardComplex k G).X 0` vs
  -- `Rep.diagonal k G (0 + 1)` seam any more; use the `MonoidAlgebra.lhom_ext'` ext chain
  -- on `X₀` instead (the pattern of `completeSeam_comp_dualXIso_eq_norm`).
  set F : (Fin 0 → G) → A := Finsupp.linearEquivFunOnFinite k A (Fin 0 → G) f' with hF
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (MonoidAlgebra.lhom_ext' fun (c : Fin 1 → G) => LinearMap.ext_ring ?_))
  change ((Rep.diagonalHomEquiv k G 0 A).symm F).hom
      ((Rep.ofMulAction k G (Fin 1 → G)).norm.asHom.hom (MonoidAlgebra.single c (1 : k)))
    = ((Rep.diagonalHomEquiv k G 0 A).symm
        (fun _ : Fin 0 → G => A.ρ.norm (f' default))).hom (MonoidAlgebra.single c (1 : k))
  rw [Rep.norm_apply,
    show Representation.norm (Rep.ofMulAction k G (Fin 1 → G)).ρ
          (MonoidAlgebra.single c (1 : k))
        = ∑ g : G, MonoidAlgebra.single (g • c) (1 : k) from by
      rw [Representation.norm, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun g _ => Representation.ofMulAction_single g c 1]
  rw [map_sum]
  -- Evaluate `symm F` on each `single (g • c) 1` via `diagonalHomEquiv_symm_apply`.
  rw [Finset.sum_congr rfl fun g _ => TateCohomology.diagonalHomEquiv_symm_apply 0 F (g • c),
    TateCohomology.diagonalHomEquiv_symm_apply 0 _ c, Representation.self_norm_apply]
  simp only [hF, Finsupp.linearEquivFunOnFinite_apply, Pi.smul_apply, smul_eq_mul,
    Subsingleton.elim (_ : Fin 0 → G) default]
  -- Reindex `g ↦ g * c 0` to identify the sum with the norm `N_G`.
  rw [Representation.norm, LinearMap.sum_apply]
  exact Fintype.sum_bijective (· * c 0) (Group.mulRight_bijective _) _ _ (fun g => rfl)

/-- **Complex-level identification (`cup:tate`, first sentence).** Mathlib's Tate
cochain complex `tateComplex A` is isomorphic, as a cochain complex, to the
`Hom_G(-, A)` complex `Hom_G(X_•, A)` of the complete standard resolution
`X_• = TateCohomology.completeStandardComplex k G`.

In nonnegative degree `i` both sides are the inhomogeneous cochains
`Hom_G(k[G^{i+1}], A)`; in negative degree they are the (dualised) inhomogeneous
chains; the seam at degree `0 → -1` is the Tate norm `N_G` on both sides.  This is
the substance of the comparison bridge and is discharged by the dedicated proof
task `cup-12-2-1-1-1`. -/
-- blueprint.tex cup:tate (first sentence: "the identifications `Hom_G(X_•, A)`")
noncomputable def tateComplexIsoLinearYoneda (A : Rep k G) :
    tateComplex A ≅ (TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => match i with
      | Int.ofNat n => tateComplexIsoLinearYoneda.componentPos A n
      | Int.negSucc n => tateComplexIsoLinearYoneda.componentNeg A n)
    (by
      rintro i j (rfl : i + 1 = j)
      match i with
      | Int.ofNat n =>
          exact tateComplexIsoLinearYoneda.componentPos_comm A n
      | Int.negSucc 0 =>
          exact tateComplexIsoLinearYoneda.comm_seam A
      | Int.negSucc (n + 1) =>
          exact tateComplexIsoLinearYoneda.componentNeg_d_comm A n)

/-- **Nonnegative-degree action of `tateComplexIsoLinearYoneda`.** In degree
`Int.ofNat n` the comparison isomorphism is the degree-`n` component of
`inhomogeneousCochainsStandardIso`, so it acts on `f : (Fin n → G) → A` by
`isoStandardComplex.inv.f n ≫ (freeLiftLEquiv …).symm f`.  Phrased on the
`tateComplexIsoLinearYoneda`-typed component so it rewrites directly in
degreewise `Int.ofNat` naturality goals. -/
-- blueprint.tex cup:tate (first sentence) — nonnegative-degree action
theorem tateComplexIsoLinearYoneda_hom_f_ofNat (A : Rep k G) (n : ℕ)
    (f : (Fin n → G) → A) :
    ((tateComplexIsoLinearYoneda A).hom.f (Int.ofNat n)).hom f
      = (Rep.barComplex.isoStandardComplex k G).inv.f n ≫
          (Rep.freeLiftLEquiv k G (Fin n → G) A).symm f :=
  inhomogeneousCochainsStandardIso_hom_f A n f

/-- **Strictly-negative-degree component of `tateComplexIsoLinearYoneda`.** In degree
`Int.negSucc n` the comparison isomorphism is `componentNeg A n`.  The rewriting handle
for degreewise `Int.negSucc` goals, so that consumers need not unfold the
`isoOfComponents`/`match` construction. -/
-- blueprint.tex cup:tate (first sentence) — strictly-negative-degree component
theorem tateComplexIsoLinearYoneda_hom_f_negSucc (A : Rep k G) (n : ℕ) :
    (tateComplexIsoLinearYoneda A).hom.f (Int.negSucc n)
      = (tateComplexIsoLinearYoneda.componentNeg A n).hom :=
  rfl

/-- **Degree-`0` action of `tateComplexIsoLinearYoneda`.** In degree `0` the comparison
isomorphism acts on a `0`-cochain `f : (Fin 0 → G) → A` as `(diagonalHomEquiv 0 A).symm f`
(the degree-`0` component of `inhomogeneousCochainsStandardIso`).  The degree-`0` sibling of
`tateComplexIsoLinearYoneda_hom_f_ofNat`, spelled at the literal `0 : ℤ` that degree-`0`
consumers produce, so they need not unfold `tateComplexIsoLinearYoneda`. -/
-- blueprint.tex cup:tate (first sentence) — degree-0 action
theorem tateComplexIsoLinearYoneda_hom_f_zero (A : Rep k G) (f : (Fin 0 → G) → A) :
    ((tateComplexIsoLinearYoneda A).hom.f 0).hom f
      = (Rep.diagonalHomEquiv k G 0 A).symm f :=
  inhomogeneousCochainsStandardIso_hom_f_zero A f

/-- **Comparison bridge (`cup:tate`, first sentence).** For a finite group `G`,
Tate cohomology `Ĥⁿ(G, A)` is canonically isomorphic to the `n`-th cohomology of
the cochain complex `Hom_G(X_•, A)` obtained by applying the contravariant
`Hom_G(-, A)` functor to the complete standard resolution
`X_• = TateCohomology.completeStandardComplex k G`.

The right-hand side is Mathlib's `ChainComplex.linearYonedaObj`, whose degree-`i`
term is the `k`-module `X_i ⟶ A` of `G`-maps.  This is the reusable bridge that
lets the diagonal approximation of `cup-12-1` act on Tate cohomology. -/
-- blueprint.tex cup:tate (first sentence: "the identifications `Hom_G(X_•, A)`")
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, an iso
-- composite `eqToIso ≪≫ homologyFunctor.mapIso` of known isomorphisms.
@[implicit_reducible]
noncomputable def tateCohomologyIsoLinearYonedaHomology (A : Rep k G) (n : ℤ) :
    tateCohomology A n ≅
      ((TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A).homology n :=
  eqToIso (TateCohomology.tateCohomology_def A n) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).mapIso
      (tateComplexIsoLinearYoneda A)

/-! ### Comparison-bridge / cocycle-representative compatibility (deliverable 3 of
`cup-14-1-1-1`)

These lemmas describe how `tateCohomologyIsoLinearYonedaHomology A n` acts on
homology classes given by explicit cocycle representatives, so that `cup-14-1-1`
can pass freely between `tateCohomology A n` classes and
`homCochainComplex A` (= the `Hom_G(X_•, A)` complex) homology classes.  Since
the bridge is `eqToIso (tateCohomology_def …) ≪≫ homologyFunctor.mapIso
(tateComplexIsoLinearYoneda A)`, its action on classes is governed by
`HomologicalComplex.homologyMap` of the cochain comparison and the naturality of
`homologyπ`. -/

/-- **`.hom` of the comparison bridge as a `homologyMap`.** The forward map of
`tateCohomologyIsoLinearYonedaHomology A n` is precisely `homologyMap` of the
chain-level cochain comparison `tateComplexIsoLinearYoneda A`, precomposed with
the (definitional) identification `tateCohomology_def`. -/
-- blueprint.tex cup:tate (first sentence) — bridge `.hom` as `homologyMap`
theorem tateCohomologyIsoLinearYonedaHomology_hom (A : Rep k G) (n : ℤ) :
    (tateCohomologyIsoLinearYonedaHomology A n).hom =
      eqToHom (TateCohomology.tateCohomology_def A n) ≫
        HomologicalComplex.homologyMap (tateComplexIsoLinearYoneda A).hom n :=
  -- BUMP (A.1): `simp` no longer closes the `≪≫`/`mapIso` unfolding across the
  -- `homologyFunctor.obj` seam; the equation is definitional.
  rfl

/-- **`.inv` of the comparison bridge as a `homologyMap`.** The inverse map of
`tateCohomologyIsoLinearYonedaHomology A n` is `homologyMap` of the inverse
cochain comparison `(tateComplexIsoLinearYoneda A).inv`, postcomposed with the
inverse identification `tateCohomology_def`. -/
-- blueprint.tex cup:tate (first sentence) — bridge `.inv` as `homologyMap`
theorem tateCohomologyIsoLinearYonedaHomology_inv (A : Rep k G) (n : ℤ) :
    (tateCohomologyIsoLinearYonedaHomology A n).inv =
      HomologicalComplex.homologyMap (tateComplexIsoLinearYoneda A).inv n ≫
        eqToHom (TateCohomology.tateCohomology_def A n).symm :=
  rfl

/-- **Cocycle-representative transport, forward direction.** A cycle `z` of the
Tate complex `tateComplex A`, viewed (via `tateCohomology_def`) as a class in
`tateCohomology A n`, is sent by the comparison bridge `.hom` to
the class in `homCochainComplex A` of the transported cycle
`cyclesMap (tateComplexIsoLinearYoneda A).hom n z`.  Concretely, `⟦z⟧` in Tate
cohomology corresponds to `⟦(tateComplexIsoLinearYoneda A).hom z⟧` in
`Hⁿ(Hom_G(X_•, A))`.  This is `homologyπ` naturality for the cochain comparison. -/
-- blueprint.tex cup:tate (first sentence) — forward transport of a cocycle class
theorem homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom (A : Rep k G) (n : ℤ) :
    (tateComplex A).homologyπ n ≫
        eqToHom (TateCohomology.tateCohomology_def A n).symm ≫
          (tateCohomologyIsoLinearYonedaHomology A n).hom =
      HomologicalComplex.cyclesMap (tateComplexIsoLinearYoneda A).hom n ≫
        ((TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A).homologyπ
          n := by
  rw [tateCohomologyIsoLinearYonedaHomology_hom]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact HomologicalComplex.homologyπ_naturality (tateComplexIsoLinearYoneda A).hom n

/-- **Cocycle-representative transport, inverse direction.** A cycle `w` of the
`Hom_G(X_•, A)` complex `homCochainComplex A`, whose class lives in
`Hⁿ(Hom_G(X_•, A))`, is sent by the comparison bridge `.inv` to the Tate class
(via `tateCohomology_def`) of the transported cycle
`cyclesMap (tateComplexIsoLinearYoneda A).inv n w`.  This is `homologyπ`
naturality for the inverse cochain comparison. -/
-- blueprint.tex cup:tate (first sentence) — inverse transport of a cocycle class
theorem homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_inv (A : Rep k G) (n : ℤ) :
    ((TateCohomology.completeStandardResolution k G).complex.linearYonedaObj k A).homologyπ n ≫
        (tateCohomologyIsoLinearYonedaHomology A n).inv =
      HomologicalComplex.cyclesMap (tateComplexIsoLinearYoneda A).inv n ≫
        (tateComplex A).homologyπ n ≫
          eqToHom (TateCohomology.tateCohomology_def A n).symm := by
  rw [tateCohomologyIsoLinearYonedaHomology_inv,
    HomologicalComplex.homologyπ_naturality_assoc (tateComplexIsoLinearYoneda A).inv n]

end groupCohomology
