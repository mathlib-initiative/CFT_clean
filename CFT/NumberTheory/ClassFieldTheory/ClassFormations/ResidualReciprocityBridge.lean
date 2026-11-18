/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Collapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualClassModule

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIsoReciprocity


/-!
# `f2` residual reciprocity bridge: `reciprocityIso` over `Q = (G/U)/N` = over `G/U`

This module supplies the **codomain-side bridge** for STEP B factor `f2`
(`class-formations-10-1-2-2-3-2`): it carries the finite reciprocity isomorphism
from the residual quotient `Q = (G/U) ⧸ N` down to `Γ = G ⧸ U`, where
`N = (U : Subgroup G).map (mk' U) = ⊥` and
`e_N = cofinalResidualQuotientEquiv U : Q ≃* Γ` (`class-formations-10-1-2-2-3-1`).

On the residual side sits the finite reciprocity iso for the residual class module
`(C^U)^N` over `Q`; on the layer side, the reciprocity iso for the layer class
module `C^U` over `Γ`.  We identify them via the generic finite reciprocity
group-iso naturality square `reciprocityIso_naturality_groupIso`
(`class-formations-9-1-4-2-5`, `CFT/FiniteReciprocity/NaturalityGroupIsoReciprocity.lean`),
specialised at:

* the group iso `e_N = cofinalResidualQuotientEquiv U`;
* the D-side layer collapse `φ = cofinalResidualLayerCollapseIso C U`
  (`(C^U)^N ≅ Rep.res e_N (Rep.quotientToInvariants C U)`);
* the canonical cocycle transport `cofinalResidualCocycleLayer_eq_transport`
  (`cofinalResidualCocycleLayer fm U = mapCocycles₂ e_N φ.inv (fundamentalCocycleLayer fm U)`,
  proof `rfl`), so the generic square's cocycle hypothesis `c₁ = mapCocycles₂ e φ.inv c₂`
  is discharged definitionally.

The codomain relabel is the abelianization functoriality `abMapModule e_N`
(`Additive (Group.Abelianization Q) ≅ Additive (Group.Abelianization Γ)`) and the domain
relabel is the norm-quotient transport `cokernelNormTransport e_N φ`.

blueprint.tex: `def:finrec-rec`, `eq:finrec-infl-gamma` (reciprocity residual
bridge, `N = U/U = ⊥`).
-/

@[expose] public section

open CategoryTheory Rep groupCohomology
open TateCohomology (IsClassModule IsFundamentalClass tateClassOfCocycle)
open ClassFieldTheory

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {C : Rep ℤ G}

omit [TotallyDisconnectedSpace G] in
/-- **Residual reciprocity bridge (`eq:finrec-infl-gamma` at `N = U/U = ⊥`).**
The finite reciprocity isomorphism `reciprocityIso` for the residual class module
`(C^U)^N` over `Q = (G/U) ⧸ N` is identified, across the residual group iso
`e_N = cofinalResidualQuotientEquiv U : Q ≃* Γ`, with the reciprocity iso for the
layer class module `C^U` over `Γ = G ⧸ U`:

  `(reciprocityIso ((C^U)^N) (cofinalResidualCocycleLayer fm U) …).hom
      ≫ abMapModule e_N
    = cokernelNormTransport e_N (cofinalResidualLayerCollapseIso C U)
      ≫ (reciprocityIso (C^U) (fundamentalCocycleLayer fm U) …).hom.`

The codomain end carries the abelianization functoriality `abMapModule e_N`
(`Additive (Group.Abelianization Q) ≅ Additive (Group.Abelianization Γ)`) and the domain end
the norm-quotient transport `cokernelNormTransport e_N (cofinalResidualLayerCollapseIso C U)`.

This is a direct specialisation of the generic finite reciprocity group-iso
naturality square `reciprocityIso_naturality_groupIso`
(`class-formations-9-1-4-2-5`) at `e = e_N`, `φ = cofinalResidualLayerCollapseIso C U`,
`c₂ = fundamentalCocycleLayer fm U`; the generic cocycle hypothesis
`c₁ = mapCocycles₂ e_N φ.inv c₂` is discharged definitionally by
`cofinalResidualCocycleLayer_eq_transport`. -/
-- blueprint.tex def:finrec-rec, eq:finrec-infl-gamma (reciprocity residual bridge, N = U/U = ⊥)
theorem cofinalResidualReciprocityBridge (fm : FormationModule C)
    (U : OpenNormalSubgroup G)
    [DecidableEq (G ⧸ (U : Subgroup G))]
    [DecidableEq ((G ⧸ (U : Subgroup G)) ⧸
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))] :
    (reciprocityIso
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))
          (cofinalResidualCocycleLayer fm U)
          (isClassModule_fixedRep _ (Rep.quotientToInvariants C (U : Subgroup G))
            (fixedRep_isClassModule fm U.toOpenSubgroup))
          (cofinalResidualCocycleLayer_isFundamental fm U)).hom
        ≫ abMapModule (cofinalResidualQuotientEquiv U)
      = cokernelNormTransport (cofinalResidualQuotientEquiv U)
            (cofinalResidualLayerCollapseIso C U)
          ≫ (reciprocityIso (Rep.quotientToInvariants C (U : Subgroup G))
              (fundamentalCocycleLayer fm U.toOpenSubgroup)
              (fixedRep_isClassModule fm U.toOpenSubgroup)
              (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup)).hom := by
  generalize cofinalResidualCocycleLayer_isFundamental fm U = hγ
  generalize hc : cofinalResidualCocycleLayer fm U = c at hγ ⊢
  rw [cofinalResidualCocycleLayer_eq_transport] at hc
  subst hc
  exact reciprocityIso_naturality_groupIso
    (cofinalResidualQuotientEquiv U)
    (cofinalResidualLayerCollapseIso C U)
    (fundamentalCocycleLayer fm U.toOpenSubgroup)
    (fixedRep_isClassModule fm U.toOpenSubgroup)
    (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup)
    (isClassModule_fixedRep _ (Rep.quotientToInvariants C (U : Subgroup G))
      (fixedRep_isClassModule fm U.toOpenSubgroup)) _

end ClassFieldTheory
