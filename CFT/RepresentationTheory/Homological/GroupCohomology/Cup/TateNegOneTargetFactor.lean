/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateNegTwoChainRepr

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalBasis

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel


/-!
# Target-column `componentNeg` value of the `(-2,1)` cup corner at degree `-1`

blueprint.tex `cup:tate-explicit` (Prop. 2.14, corner `(-2,1)`, target factor).

This helper is the degree-`(-1)` (`q = 0`) analogue of the first-slot value lemma
`groupCohomology.iCycles_tateNegTwoHomCycle_hom_mixedNegIso_inv_single` (block (A)).  It
evaluates the negative-degree comparison component `componentNeg C 0` — the
transpose `diagonalHomEquiv`-morphism `X_{-1} ⟶ C` — on the degree-`(-1)`
underlying chain of the target Tate cycle, namely `(chainsIso₀ C).inv E`
(`= single default E` in `C[G^0]`), read off on the complete-resolution basis
generator `(mixedDomainIso k G 1).inv (single (fun _ => 1) 1)`.  The value is `E`.

## Main result

* `groupCohomology.componentNegEquiv_zero_chainsIso₀_inv_gen` — for `C : Rep k G`, `E : C`,
  `(componentNegEquiv C 0 ((chainsIso₀ C).inv E)).hom
      ((mixedDomainIso k G 1).inv (single (fun _ => 1) 1)) = E`.

This is consumed by `iCycles_tateNegOneHomCycle_hom_gen` in
`CFT/Cup/TateExplicit.lean` (Step D), which pushes `iCycles (-1)` through the
comparison `cyclesMap` (`HomologicalComplex.cyclesMap_i`) and identifies the source
cycle's `iCycles` with `(chainsIso₀ C).inv E` via the `-1` seam data of
`tateNegOneTateCycle` (`cyclesIsoSc'_inv_iCycles`, `moduleCatCyclesIso`).

Route mirrors block (A): unfold `componentNegEquiv` as
`dualStandardComplex_xIso.hom ≫ (diagonalHomEquiv 0 C).symm F`
(`componentNegEquiv_eq`); the `dualStandardComplex_xIso`/`mixedDomainIso` bridge is
the identity on singles at degree `0`; then `diagonalHomEquiv_symm_apply` at the
length-`1` tuple `fun _ => 1` and `chainsIso₀` (`uniqueLinearEquiv`) at degree `0`
read off `E` (`C.ρ 1 = id`).  Snake-free.
-/

@[expose] public section

open CategoryTheory

namespace groupCohomology

universe u

-- Route P (p15-finite-refactor-2): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteTateNegOneTargetFactor : Fintype G := Fintype.ofFinite G

/-- The degree-`(-1)` domain term iso `mixedDomainIso k G 1` and the self-duality
`dualStandardComplex_xIso k G 0` agree on the `X_{-1}` basis single: both underlying
functionals are `(MonoidAlgebra.basis _ k).toDual (single σ 1)`, the term isos differing only by
the `rfl`-`eqToHom` bridges `X_negSucc` (`completeStandardComplex.X (-1) =
dualStandardComplex.X 0`) and `termEntries_neg`.  The defeq is genuine but heavy
(it forces `whnf` through the self-duality `Rep.ofMulActionDualIso`), so it is
isolated here. -/
private lemma mixedDomainIso_inv_single_eq_dual (σ : Fin 1 → G) :
    (mixedDomainIso k G 1).inv.hom (MonoidAlgebra.single σ (1 : k))
      = (TateCohomology.dualStandardComplex_xIso k G 0).inv.hom (MonoidAlgebra.single σ (1 : k)) :=
  rfl

/-- Transport helper: cancel `dualStandardComplex_xIso.hom ∘ dualStandardComplex_xIso.inv`
inside the argument of a transpose morphism `F` at degree `0`.  Stated with `F`'s domain
written as `Rep.diagonal k G (0 + 1)` (definitionally `Rep.ofMulAction k G (Fin 1 → G)`,
the transpose morphism's domain and the `dualStandardComplex_xIso` codomain) so that the
`diagonal`/`ofMulAction` abbrev reconciliation is on a variable, not the heavy self-duality
term. -/
private lemma diagonal_transport_glue0 {C : Rep k G}
    (F : Rep.diagonal k G (0 + 1) ⟶ C) (σ : Fin 1 → G) (c : C)
    (hround : (TateCohomology.dualStandardComplex_xIso k G 0).hom.hom
        ((TateCohomology.dualStandardComplex_xIso k G 0).inv.hom (MonoidAlgebra.single σ (1 : k)))
      = MonoidAlgebra.single σ (1 : k))
    (hval : F.hom (MonoidAlgebra.single σ (1 : k)) = c) :
    F.hom ((TateCohomology.dualStandardComplex_xIso k G 0).hom.hom
        ((TateCohomology.dualStandardComplex_xIso k G 0).inv.hom (MonoidAlgebra.single σ (1 : k))))
      = c := by
  rw [hround]; exact hval

section
attribute [local irreducible] TateCohomology.dualStandardComplex_xIso

-- The `dualStandardComplex_xIso` self-duality bridge (`Rep.ofMulActionDualIso`) is heavy to
-- elaborate through; it is kept `local irreducible` and the transpose-morphism domain
-- reconciliation (`diagonal`/`ofMulAction`) is done on a variable via `diagonal_transport_glue0`.
-- The transport API (`tasks/sources/TRANSPORT-API.md`) covers only `tateCohomology` degree
-- casts, not this bridge, hence the bounded local override.
/-- **Target-column `componentNeg` value on the `X_{-1}` basis generator.**

The negative-degree comparison component `componentNeg C 0` (the transpose
`diagonalHomEquiv`-morphism `X_{-1} ⟶ C`), applied to the degree-`(-1)` underlying
chain `(chainsIso₀ C).inv E = single default E` of the target Tate cycle, sends the
complete-resolution basis generator `(mixedDomainIso k G 1).inv (single (fun _ => 1) 1)`
to `E`.

blueprint.tex `cup:tate-explicit` (Prop. 2.14, corner `(-2,1)`, target factor). -/
theorem componentNegEquiv_zero_chainsIso₀_inv_gen (C : Rep k G) (E : C) :
    (tateComplexIsoLinearYoneda.componentNegEquiv C 0
          ((groupHomology.chainsIso₀ C).inv.hom E)).hom
        ((mixedDomainIso k G 1).inv.hom
          (MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k)))
      = E := by
  classical
  rw [tateComplexIsoLinearYoneda.componentNegEquiv_eq]
  -- Value of the transpose morphism on the clean basis single `single (fun _ => 1) 1`.
  have hval : (((Rep.diagonalHomEquiv k G 0 C).symm
        (Finsupp.linearEquivFunOnFinite k C (Fin 0 → G)
          ((groupHomology.chainsIso₀ C).inv.hom E))).hom)
      (MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k)) = E := by
    rw [TateCohomology.diagonalHomEquiv_symm_apply, Finsupp.linearEquivFunOnFinite_apply]
    -- value = `C.ρ ((fun _ => 1) 0) ((chainsIso₀ C).inv E) g` with `g : Fin 0 → G`.
    simp only [map_one, one_apply_eq_self]
    -- `((chainsIso₀ C).inv E) g = single default E g = E` (`Fin 0 → G` is a subsingleton).
    simp only [groupHomology.chainsIso₀, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
      LinearEquiv.coe_toLinearMap, Finsupp.uniqueLinearEquiv_symm_apply_apply]
  -- Cancel the self-duality round-trip on the argument at the morphism level.
  rw [mixedDomainIso_inv_single_eq_dual, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  have hroundtrip : (TateCohomology.dualStandardComplex_xIso k G 0).hom.hom
        ((TateCohomology.dualStandardComplex_xIso k G 0).inv.hom
          (MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k)))
      = MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k) := by
    rw [TateCohomology.dualStandardComplex_xIso_hom_hom_apply,
      TateCohomology.dualStandardComplex_xIso_inv_hom_apply,
      show (MonoidAlgebra.basis (Fin (0 + 1) → G) k).toDual
            (MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k))
          = (MonoidAlgebra.basis (Fin (0 + 1) → G) k).toDualEquiv
            (MonoidAlgebra.single (fun _ : Fin 1 => (1 : G)) (1 : k)) from rfl]
    rw [LinearEquiv.symm_apply_apply]
  convert diagonal_transport_glue0 _ _ _ hroundtrip hval using 6

end

end groupCohomology
