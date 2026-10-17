/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CorestrictionShapiroCochain

public import CFT.RepresentationTheory.Homological.TateCohomology.CorestrictionTransfer


/-!
# Foundations: the strict identity Shapiro-trace = transfer-norm (H2core)

This module proves the strict (degreewise pointwise, **no** chain-homotopy)
identity that identifies the Route-A Shapiro-trace cochain map with the Route-B
transfer-norm cochain map (transported across `inhomogeneousCochainsIso`):

    coindResShapiroCochain A H
      = corHomNormComplex A H (corRep H) (corRep_spec H)
        ≫ (groupCohomology.inhomogeneousCochainsIso A).inv

Both sides are morphisms of cochain complexes
`R.complex.linearYonedaObj k (res A) ⟶ inhomogeneousCochains A`, where
`R := (resFunctor H.subtype).mapProjectiveResolution (barResolution k G)` and
`R.complex` is defeq to `(res barComplex k G)`, the domain of `corHomNormComplex`.

The proof is entirely pointwise: on the LHS the delivered value is
`coindResShapiroCochain_apply` (`CorestrictionShapiroCochain.lean`), the
right-coset transfer sum
`Σ_q A.ρ (corRep H q)⁻¹ (f (single σ (MonoidAlgebra.single (corRep H q) 1)))`; on the RHS the
composite unfolds via `corHomNorm`/`corHomNormLin_apply` and the bar-generator
evaluation of `inhomogeneousCochainsIso A .inv` (which reads a Hom-cochain at
`single σ (MonoidAlgebra.single 1 1)`), and the left-regular action
`(barComplex).ρ (corRep H q) (single σ (MonoidAlgebra.single 1 1)) = single σ (MonoidAlgebra.single
(corRep H q) 1)`
makes the two coset sums coincide term-by-term.

Blueprint: `foundations:tate-cor-res` (Prop. 1.20) / `foundations:cor`.
-/

@[expose] public section

open CategoryTheory Finsupp groupCohomology Rep Representation

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
-- strict Shapiro-trace = transfer-norm identity
/-- **H2core: the strict cochain identity.**  The Route-A Shapiro-inverse-then-trace
cochain map `coindResShapiroCochain` equals the Route-B transfer norm
`corHomNormComplex` (with the canonical coset section `corRep`) transported across
`inhomogeneousCochainsIso A`.  This is a *strict*, degreewise pointwise equality of
chain maps — no chain-homotopy is involved.  Both sides are compared pointwise: the
LHS uses `coindResShapiroCochain_apply` (the right-coset transfer sum) and the RHS
unfolds through `corHomNorm`/`corHomNormLin_apply` and the bar-generator evaluation
of `inhomogeneousCochainsIso A .inv`, reconciled by the left-regular action of the
bar representation. -/
theorem coindResShapiroCochain_eq_corHomNormComplex (A : Rep k G) (H : Subgroup G)
    [Finite G] [Finite (G ⧸ H)] :
    coindResShapiroCochain A H
      = corHomNormComplex A H (corRep H) (corRep_spec H)
        ≫ (groupCohomology.inhomogeneousCochainsIso A).inv := by
  apply HomologicalComplex.hom_ext
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  refine funext (fun σ => ?_)
  -- LHS: delivered right-coset transfer value.
  rw [coindResShapiroCochain_apply]
  -- RHS: the whole composite `corHomNormComplex ≫ inhomogeneousCochainsIso.inv`
  -- evaluated at `f` and `σ` reduces definitionally to `corHomNormLin` read at the
  -- bar generator `single σ (MonoidAlgebra.single 1 1)` (`corHomNorm_hom_apply` and the
  -- bar-generator evaluation of `inhomogeneousCochainsIso.inv` are both `rfl`).
  change _ = corHomNormLin A H (corRep H) ((barComplex k G).X n) f
          (Finsupp.single σ (MonoidAlgebra.single (1 : G) (1 : k)))
  rw [corHomNormLin_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  rw [Representation.free_single_single, mul_one]

end TateCohomology
