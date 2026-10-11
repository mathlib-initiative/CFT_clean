/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualNTReconSpec

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualClassModule

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityInflGamma

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonpos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvMap


/-!
# Residual class-module / fundamental-class inputs at `q̄` for the residual clause

Task `class-formations-8-…-3-3-3-3-2` (reusable helper prerequisite for the residual
final assembly `…-3-3-3-3`).

Applying `nakayamaTatePontryaginEquiv_inflation_naturality`
(`FiniteNakayamaTatePontryaginNat.lean`) at `π = q̄ = homReducedQuot U K U K …`
requires — besides the landed `hgamma` (`residualInflationHgamma`) and surjectivity —
the two class-input hypotheses on the base
`Cres_U = Rep.quotientToInvariants (Rep.quotientToInvariants C U) N_U`
restricted along `q̄`:

* `hC' : IsClassModule (Rep.res q̄ Cres_U)`, and
* `hγ' : IsFundamentalClass (Rep.res q̄ Cres_U) (tateClassOfCocycle (Rep.res q̄ Cres_U) c')`,

where the transported cocycle is
`c' = classIsoCocycle (residualCoeffReconIsoC C U K hUK hfixU).symm
        (cofinalResidualCocycleLayer fm K)`.

Plus the transport-inverse identity `classIsoCocycle (recon …) c' = c_K` making the
class-module transport `nakayamaTatePontryaginEquiv_classModuleIso_transport` produce
the `K`-native cocycle `c_K = cofinalResidualCocycleLayer fm K`.

## Route

The `Q_K`-native residual class module
`Cres_K = Rep.quotientToInvariants (Rep.quotientToInvariants C K) N_K` is a
class module (`isClassModule_fixedRep` on top of `fixedRep_isClassModule fm K`) with
fundamental class `tateClassOfCocycle Cres_K c_K` (`cofinalResidualCocycleLayer_isFundamental`).
The vector-identity iso `(residualCoeffReconIsoC C U K hUK hfixU) : Rep.res q̄ Cres_U ≅ Cres_K`
transports both back:

* (a) `IsClassModule` transports along `.symm` over the identity group iso via
  `isClassModule_of_mulEquiv (MulEquiv.refl _)`;
* (b) the compatible-pair Tate iso `(tateCohomologyFunctor 2).mapIso (recon).symm`
  carries the `Q_K`-native fundamental class to the transported one
  (`classIsoCocycle_hcompat`), and an `AddEquiv` sends a generator (`zmultiples = ⊤`)
  to a generator;
* (c) `classIsoCocycle φ (classIsoCocycle φ.symm c_K) = c_K` by `classIsoCocycle`
  functoriality (`classIsoCocycle_comp` / `classIsoCocycle_refl`, `Iso.symm_self_id`).

blueprint.tex: `tn:nakayama-tate` (Hom form), `cf:inv-map` (ii), `foundations:inf-res`
(Prop. 1.29).
-/

@[expose] public section

open CategoryTheory Rep groupCohomology
open TateCohomology TateCohomology ClassFieldTheory
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-4): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `attribute [local instance] Fintype.ofFinite` (rule 1). -/
noncomputable local instance instFintypeOfFiniteResidualResClassInputs
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **Composition of `classIsoCocycle` transports.**  Transporting a `2`-cocycle
along `ψ : C₁ ≅ C₂` and then `φ : C₂ ≅ C₃` is transport along `ψ ≪≫ φ`.  Immediate
from `mapCocycles₂` functoriality (`cyclesMap'_comp` / `mapShortComplexH2_id_comp`). -/
-- blueprint.tex tn:splitting-module — functoriality of the cocycle relabel
theorem classIsoCocycle_comp {Γ : Type} [Group Γ] {C₁ C₂ C₃ : Rep ℤ Γ}
    (ψ : C₁ ≅ C₂) (φ : C₂ ≅ C₃) (c : cocycles₂ C₁) :
    classIsoCocycle φ (classIsoCocycle ψ c) = classIsoCocycle (ψ ≪≫ φ) c := by
  have hcat :
      groupCohomology.mapCocycles₂ (MonoidHom.id Γ) ψ.hom
          ≫ groupCohomology.mapCocycles₂ (MonoidHom.id Γ) φ.hom
        = groupCohomology.mapCocycles₂ (MonoidHom.id Γ) (ψ ≪≫ φ).hom :=
    (ShortComplex.cyclesMap'_comp
      (groupCohomology.mapShortComplexH2 (MonoidHom.id Γ) ψ.hom)
      (groupCohomology.mapShortComplexH2 (MonoidHom.id Γ) φ.hom) _ _ _).symm
  have happ := congrArg (fun m => m.hom c) hcat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  exact happ

/-- **`classIsoCocycle` at the identity iso is the identity.** -/
-- blueprint.tex tn:splitting-module — identity of the cocycle relabel
theorem classIsoCocycle_refl {Γ : Type} [Group Γ] {C : Rep ℤ Γ} (c : cocycles₂ C) :
    classIsoCocycle (Iso.refl C) c = c := by
  have hid : groupCohomology.mapCocycles₂ (MonoidHom.id Γ) (𝟙 C) = 𝟙 _ :=
    ShortComplex.cyclesMap'_id _
  change (groupCohomology.mapCocycles₂ (MonoidHom.id Γ) (Iso.refl C).hom).hom c = c
  rw [Iso.refl_hom, hid, ModuleCat.id_apply]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **(a) The restricted residual base is a class module.**  For `K ≤ U` (both
`OpenNormalSubgroup`s) with `C` fixed by `U`, the residual base class module
`Cres_U = Rep.quotientToInvariants (Rep.quotientToInvariants C U) N_U` restricted along the
reduced surjection
`q̄ = homReducedQuot U K U K` is a class module for `Q_K = (G/K)/N_K`.

Route: the `Q_K`-native residual class module
`Cres_K = Rep.quotientToInvariants (Rep.quotientToInvariants C K) N_K`
is a class module (`isClassModule_fixedRep` on `fixedRep_isClassModule fm K`), and the
vector-identity iso `(residualCoeffReconIsoC …).symm : Cres_K ≅ Rep.res q̄ Cres_U`
transports it back over the identity group iso `MulEquiv.refl Q_K` via
`isClassModule_of_mulEquiv`. -/
-- blueprint.tex tn:nakayama-tate (Hom form) / cf:inv-map(ii) — hC' at q̄
theorem residualResClassModule
    (C : Rep ℤ G) (fm : FormationModule C)
    (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    (hfixU : IsFixedBy C (U : Subgroup G))
    [Finite (G ⧸ (K : Subgroup G))]
    [Finite ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))] :
    IsClassModule
      (Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
          (reciprocity_le_toSubgroup K U hKU))
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) := by
  classical
  have hD_K : IsClassModule
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (K : Subgroup G))
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G)))) :=
    isClassModule_fixedRep _ (Rep.quotientToInvariants C (K : Subgroup G))
      (fixedRep_isClassModule fm K.toOpenSubgroup)
  exact isClassModule_of_mulEquiv (MulEquiv.refl _)
    (residualCoeffReconIsoC C U K (reciprocity_le_toSubgroup K U hKU) hfixU).symm hD_K

omit [TotallyDisconnectedSpace G] in
/-- **(b) The transported residual class is fundamental.**  The Tate class of the
transported cocycle `c' = classIsoCocycle (recon).symm c_K` is a fundamental class of
`Rep.res q̄ Cres_U`.

Route: `classIsoCocycle_hcompat` says the compatible-pair Tate iso
`(tateCohomologyFunctor 2).map (recon).symm.hom` carries the `Q_K`-native fundamental
class `tateClassOfCocycle Cres_K c_K` (fundamental by
`cofinalResidualCocycleLayer_isFundamental`) to `tateClassOfCocycle (Rep.res q̄ Cres_U) c'`.
An `AddEquiv` sends the generator (`zmultiples = ⊤`) to a generator via
`AddMonoidHom.map_zmultiples` and `AddSubgroup.map_top_of_surjective`. -/
-- blueprint.tex tn:nakayama-tate (Hom form) / cf:inv-map(ii) — hγ' at q̄
theorem residualResFundamentalClass
    (C : Rep ℤ G) (fm : FormationModule C)
    (U K : OpenNormalSubgroup G) (hKU : K ⟶ U)
    (hfixU : IsFixedBy C (U : Subgroup G)) :
    IsFundamentalClass
      (Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
          (reciprocity_le_toSubgroup K U hKU))
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
          ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))
      (tateClassOfCocycle
        (Rep.res (homReducedQuot U K U K (reciprocity_le_toSubgroup K U hKU)
            (reciprocity_le_toSubgroup K U hKU))
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))
        (classIsoCocycle
          (residualCoeffReconIsoC C U K (reciprocity_le_toSubgroup K U hKU) hfixU).symm
          (cofinalResidualCocycleLayer fm K))) := by
  classical
  set φ := (residualCoeffReconIsoC C U K (reciprocity_le_toSubgroup K U hKU) hfixU).symm with hφ
  -- The degree-2 compatible Tate iso carries `tateClass Cres_K c_K` to `tateClass (res q̄) c'`.
  have hc := classIsoCocycle_hcompat φ (cofinalResidualCocycleLayer fm K)
  -- `tateClass Cres_K c_K` generates `Ĥ²(Q_K, Cres_K)`.
  have hgen : AddSubgroup.zmultiples
      (tateClassOfCocycle _ (cofinalResidualCocycleLayer fm K)) = ⊤ := by
    have h := cofinalResidualCocycleLayer_isFundamental fm K
    rw [IsFundamentalClass] at h
    exact h
  -- The degree-2 iso underlying `(tateCohomologyFunctor 2).map φ.hom`, as an `AddEquiv`.
  let ea := ((tateCohomologyFunctor (R := ℤ) 2).mapIso φ).toLinearEquiv.toAddEquiv
  have hsurj : Function.Surjective ⇑ea.toAddMonoidHom := ea.surjective
  -- Assemble: unfold `IsFundamentalClass`, rewrite the transported class by `hc`,
  -- then push `zmultiples` through the `AddEquiv`.
  rw [IsFundamentalClass, ← hc,
    show ((tateCohomologyFunctor (R := ℤ) 2).map φ.hom).hom
          (tateClassOfCocycle _ (cofinalResidualCocycleLayer fm K))
        = ea.toAddMonoidHom (tateClassOfCocycle _ (cofinalResidualCocycleLayer fm K)) from rfl,
    ← AddMonoidHom.map_zmultiples, hgen, AddSubgroup.map_top_of_surjective ea.toAddMonoidHom hsurj]

end ClassFieldTheory
