/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNCarrierHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit


/-!
# BRIDGE-1: the Ĥ⁻¹ representative identity for the UN carrier

This module identifies the two presentations of the degree-`(-1)` Tate group
`(tateCohomologyFunctor (-1)).obj (unLayerRep A U)` on a norm-kernel
representative `t : unLayerRep A U`:

* the **concrete** model `unLayerQuot A U (-1) = Z⁻¹/B⁻¹`
  (`ShortComplex.moduleCatHomologyIso (unLayerSc A U (-1))`, packaged as the
  `AddEquiv` `unLayerHomologyEquiv A U (-1)`); and
* the **abstract** model `groupCohomology.tateNegOneClass`
  (`TateCohomology.tateCohomologyNegOneIso`, blueprint `foundations:tate-def`).

The single deliverable `unLayerHomologyEquiv_symm_tateNegOneClass` shows that the
concrete `Z⁻¹/B⁻¹` class of the negative-degree Tate cycle of `t`
(`groupCohomology.tateNegOneTateCycle`, whose homology class is `tateNegOneClass` by
`groupCohomology.homologyπ_tateNegOneTateCycle`), read back through
`unLayerHomologyEquiv A U (-1)`, coincides with `tateNegOneClass (unLayerRep A U) t ht`.
This lets the δ-value assembly move `t` between the concrete and abstract Ĥ⁻¹
presentations.

Faithful to blueprint `cf:tate-les-lc-surj` (~7404–7470, the Ĥ⁻¹ end of the
UN-column Tate LES) and `cup:tate-explicit` (Prop. 2.14, `p = -1` branch).
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (A : Rep k G) (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)]

/-- **The concrete `Z⁻¹` cocycle representative of a norm-kernel `t : unLayerRep A U`.**
The degree-`(-1)` Tate cycle `groupCohomology.tateNegOneTateCycle` of `t` (built from the
chain-level representative `chainsIso₀.inv t`), pushed into the concrete cocycles
`Z⁻¹ = ker (unLayerSc A U (-1)).g` via `ShortComplex.moduleCatCyclesIso`.  Its
class in `unLayerQuot A U (-1) = Z⁻¹/B⁻¹` is the concrete presentation of the
abstract `tateNegOneClass (unLayerRep A U) t`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1 branch): Z⁻¹ cocycle of `t`
-- Transparent wrapper (one application of `moduleCatCyclesIso.hom`): `implicit_reducible`
-- (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def unLayerNegOneCocycle (t : unLayerRep A U)
    (ht : (TateCohomology.normCoinvariantsToInvariants (unLayerRep A U)).hom
            (((Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unLayerRep A U)).hom t) = 0) :
    LinearMap.ker (unLayerSc A U (-1)).g.hom :=
  (unLayerSc A U (-1)).moduleCatCyclesIso.hom.hom
    (groupCohomology.tateNegOneTateCycle (unLayerRep A U) t ht)

-- Declared upstream seam (annotation in `dashboard/annotations.json`): without the flag
-- `rw [AddEquiv.symm_apply_eq]` / `rw [π_moduleCatCyclesIso_hom_apply]` do not unify across the
-- `unLayerQuot ≡ ker ⧸ range` and `(tateComplex …).cycles (-1) ≡ (unLayerSc A U (-1)).cycles`
-- identifications (BUMP.md A.1, translation 5); both sides unfold only Mathlib definitions
-- (`HomologicalComplex.cycles`, `ShortComplex.moduleCatCyclesIso`, `moduleCatHomologyIso`).
set_option backward.isDefEq.respectTransparency.types false in
/-- **BRIDGE-1 (Ĥ⁻¹ representative identity).**  On a norm-kernel element
`t : unLayerRep A U`, the concrete `Z⁻¹/B⁻¹` class of the negOne cocycle of `t`
(`unLayerNegOneCocycle`), transported back through the concrete-to-abstract
`AddEquiv` `unLayerHomologyEquiv A U (-1)`, equals the abstract Ĥ⁻¹ class
`groupCohomology.tateNegOneClass (unLayerRep A U) t ht`.

Proof: the two Ĥ⁻¹ presentations both descend the *same* Tate cycle
`groupCohomology.tateNegOneTateCycle`.  Apply `unLayerHomologyEquiv` forward
(`AddEquiv.symm_apply_eq`); it is definitionally
`ShortComplex.moduleCatHomologyIso (unLayerSc A U (-1)) |>.hom`.  Rewrite
`tateNegOneClass` as the homology projection of the Tate cycle
(`groupCohomology.homologyπ_tateNegOneTateCycle`, noting
`(tateComplex _).homologyπ (-1)` is definitionally `(unLayerSc A U (-1)).homologyπ`),
then use the module-homology/π compatibility
`ShortComplex.π_moduleCatCyclesIso_hom_apply`, which sends the homology projection
of the cycle to the `Submodule.Quotient.mk` of its concrete cocycle image — i.e.
exactly `unLayerNegOneCocycle`. -/
-- blueprint.tex cf:tate-les-lc-surj (Ĥ⁻¹ end); cup:tate-explicit (Prop. 2.14, p = -1)
theorem unLayerHomologyEquiv_symm_tateNegOneClass (t : unLayerRep A U)
    (ht : (TateCohomology.normCoinvariantsToInvariants (unLayerRep A U)).hom
            (((Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unLayerRep A U)).hom t) = 0) :
    (unLayerHomologyEquiv A U (-1)).symm
        (Submodule.Quotient.mk (unLayerNegOneCocycle A U t ht))
      = groupCohomology.tateNegOneClass (unLayerRep A U) t ht := by
  rw [AddEquiv.symm_apply_eq]
  -- `unLayerHomologyEquiv A U (-1)` is definitionally `moduleCatHomologyIso.hom.hom`.
  change Submodule.Quotient.mk (unLayerNegOneCocycle A U t ht)
      = (unLayerSc A U (-1)).moduleCatHomologyIso.hom.hom
          (groupCohomology.tateNegOneClass (unLayerRep A U) t ht)
  -- The abstract class is the homology projection of the Tate cycle.
  rw [← groupCohomology.homologyπ_tateNegOneTateCycle (unLayerRep A U) t ht]
  -- `(tateComplex _).homologyπ (-1)` is definitionally `(unLayerSc A U (-1)).homologyπ`.
  change Submodule.Quotient.mk (unLayerNegOneCocycle A U t ht)
      = (unLayerSc A U (-1)).moduleCatHomologyIso.hom.hom
          ((unLayerSc A U (-1)).homologyπ.hom
            (groupCohomology.tateNegOneTateCycle (unLayerRep A U) t ht))
  rw [ShortComplex.π_moduleCatCyclesIso_hom_apply]
  rfl

end ClassFieldTheory
