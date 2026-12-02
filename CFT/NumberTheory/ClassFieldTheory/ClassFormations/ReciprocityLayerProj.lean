/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuotNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerData


/-!
# `cf:rec` (i): layer restriction of the degree-`0` projection `C^G ↠ Θ⁰(G,C)`

Task `class-formations-10-1-1` (first of the three blueprint restriction squares
of `class-formations-10-1`).  The degree-`0` reciprocity projection

```
  proj : C^G →+ Θ⁰(G,C),   proj = (tateProfiniteZeroInvLimIso C).inv ∘ tateZeroDiagLinear C
```

is the diagonal `C^G → varprojlim_U (C^G / N_{G/U}C^U)` read through the
inverse-limit presentation of `Θ⁰(G,C) = tateProfinite C 0`.  This module proves
its **`U`-coordinate is the finite-layer `H⁰`-projection**

```
  C^G ↠ (C^U)^{G/U} / N_{G/U}C^U = Ĥ⁰(G/U, C^U)
```

read on the blueprint domain via the domain identification `fixedInvariantsEquiv`
(the linear part of `cohH0FixedIsoInvariants`, `C^G ≅ (C^U)^{G/U}`) followed by the
canonical finite Tate surjection `tateZeroπ (Rep.quotientToInvariants C U)`
(`profinite-cohom:deflation` (ii)).

## Route

Projecting `proj x` to the layer `U` via `tateProfiniteπ` and reading through the
per-layer identification `profiniteLayerTateZeroIso` (`tateProfiniteπ_invLimIso_inv`)
returns the constant diagonal class `[x] ∈ C^G / N_{G/U}C^U = layerTateZero C U`.
The per-layer iso `profiniteLayerTateZeroIso = tateCohomologyZeroIso (C^U) ≪≫
layerTateZeroQuotEquiv` factors the quotient-transport `layerTateZeroQuotEquiv`
(built from `invariantsOfInvariantsEquiv`), so `(profiniteLayerTateZeroIso).inv [x]`
is exactly `tateZeroπ (C^U)` applied to the layer preimage of `x`, which — since
`invariantsOfInvariantsEquiv` and `fixedInvariantsEquiv` are both the
underlying-vector inclusion `(C^U)^{G/U} ↪ C^G` — is
`(fixedInvariantsEquiv C U).symm x`.

-- blueprint.tex cf:rec (i) (degree-`0` projection `C^G ↠ Θ⁰(G,C)`, layer restriction)
-- blueprint.tex prop:profinite-cup-deflation-cup (deflation compatibility across layers)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Layer restriction of the degree-`0` projection `C^G ↠ Θ⁰(G,C)`** (`cf:rec`
(i), the first restriction square of `class-formations-10-1`).  The `U`-coordinate
of the projection `proj x = (tateProfiniteZeroInvLimIso C).inv (tateZeroDiagLinear C x)`
(read off via `tateProfiniteπ C 0 U`, landing in the finite Tate group
`Ĥ⁰(G/U, C^U) = (tateCohomologyFunctor 0).obj (Rep.quotientToInvariants C U)`) is the
finite-layer `H⁰`-projection: the canonical surjection `tateZeroπ (Rep.quotientToInvariants C U)`
applied to the layer preimage `(fixedInvariantsEquiv C U).symm x` of `x` under the domain
identification `(C^U)^{G/U} = C^G`. -/
-- blueprint.tex cf:rec (i) / prop:profinite-cup-deflation-cup (layer H⁰-projection)
theorem tateProfiniteπ_proj_eq_tateZeroπ (C : Rep k G) (U : OpenNormalSubgroup G)
    (x : invariants C.ρ) :
    (tateProfiniteπ C 0 (le_refl (0 : ℤ)) U).hom
        ((tateProfiniteZeroInvLimIso C).inv.hom (tateZeroDiagLinear C x))
      = (tateZeroπ (Rep.quotientToInvariants C (U : Subgroup G))).hom
          ((fixedInvariantsEquiv C (U : Subgroup G)).symm x) := by
  -- The diagonal family of `x` is the constant class `[x] ∈ layerTateZero C U`.
  rw [tateProfiniteπ_invLimIso_inv C U (tateZeroDiagLinear C x), tateZeroLimitSubEval_apply,
    tateZeroDiagLinear_val_apply]
  -- Factor both sides through `(tateCohomologyZeroIso (C^U)).inv` and compare the
  -- representatives of the class in `(C^U)^{G/U} / N_{G/U}C^U`.
  rw [profiniteLayerTateZeroIso, Iso.trans_inv, tateZeroπ]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_inv,
    ModuleCat.hom_ofHom, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  -- `(layerTateZeroQuotEquiv C U).symm [x] = [(fixedInvariantsEquiv C U).symm x]`.
  have hkey : (layerTateZeroQuotEquiv C U).symm (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk ((fixedInvariantsEquiv C (U : Subgroup G)).symm x) := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    rw [layerTateZeroQuotEquiv_mk]
    refine congrArg Submodule.Quotient.mk ?_
    apply Subtype.ext
    rw [invariantsOfInvariantsEquiv_apply_coe, fixedInvariantsEquiv_symm_apply_coe_coe]
  rw [Submodule.mkQ_apply, ← hkey]
  rfl

end ClassFieldTheory
