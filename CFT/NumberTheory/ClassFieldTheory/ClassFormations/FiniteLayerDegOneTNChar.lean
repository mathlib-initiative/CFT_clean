/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryagin

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaMap


/-!
# Finite-layer degree-1 Tate–Nakayama in `CharacterModule` form

This module packages the finite Tate–Nakayama isomorphism `tn:nakayama-tate` at a
trivial-action finite layer `G ⧸ U₀`, degree `i = 1`, in the algebraic
`CharacterModule` (Pontryagin) dual form
`Ĥ¹(G/U₀, Hom(A^{U₀},C^{U₀})) ≅ (Ĥ¹(G/U₀, A^{U₀}))ᵛ`.

The content is the general-`i`, general-`A` analogue of
`ClassFieldTheory.tnZeroDual` (`thm:finrec-nakayama-map`, degree-`0`,
`A = ℤ`): for a *finite* group `H`, a class module `C` with fundamental class
`γ = [c]`, and a f.g. `ℤ`-free module `A`, the Tate–Nakayama adjoint
`nakayamaAdjoint C A i` is an isomorphism (`tn_nakayama_tate`), its internal-hom
codomain `(ihom Ĥ²⁻ⁱ(A)).obj Ĥ²(C)` is identified with `CharacterModule Ĥ²⁻ⁱ(A)`
by combining

* the whole-group invariant map `invTop C c hC hγ : Ĥ²(H,C) ≃+ ZMod (#H)`
  (`tn:cup-delta-gamma`(b)), the `#H`-torsion identification
  `ZMod (#H) ≃+ (ℚ/ℤ)[#H]` (`zmodQZTorsionEquiv`), and
* the fact that `Ĥ²⁻ⁱ(H,A)` is `#H`-torsion (`foundations:annihilation`,
  `card_smul_tateCohomology`), so every `ℤ`-linear map `Ĥ²⁻ⁱ(A) → ℚ/ℤ` lands in
  the `#H`-torsion subgroup `(ℚ/ℤ)[#H]` (`torsionArrowEquiv`), and
  `ℤ`-linear maps into `ℚ/ℤ` are exactly characters (`qArrowCharEquiv`).

The construction itself is `ClassFieldTheory.nakayamaTateDualIso`
(`CFT/ClassFormations/FiniteNakayamaTatePontryagin.lean`, which does not need
`[Module.Finite ℤ A]`); this module only restates it under the `A`-f.g. hypotheses and
specializes it to the finite layer.

## Deliverables

* `ClassFieldTheory.tnDualCharacterModuleIso` — for a finite group `H`, the
  `ModuleCat ℤ` iso `Ĥⁱ(H, Hom(A,C)) ≅ CharacterModule (Ĥ²⁻ⁱ(H, A))`.
* `ClassFieldTheory.tnDualCharacterModuleAddEquiv` — its bare `AddEquiv` form.
* `ClassFieldTheory.finiteLayerDegOneTNCharacterModule` — the layer
  specialization at `H = G ⧸ U₀`, `i = 1`, `A = A^{U₀}`, `C = C^{U₀}`:
  `Ĥ¹(G/U₀, Hom(A^{U₀},C^{U₀})) ≃+ CharacterModule (Ĥ¹(G/U₀, A^{U₀}))`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  TateCohomology TateCohomology groupCohomology

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]` (`tateCohomology`): `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids. A
-- named `local instance` is `instanceReducible`, so the statements stay defeq-interchangeable
-- with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteFiniteLayerDegOneTNChar
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section FiniteGroup

variable {H : Type} [Group H] [Finite H] [DecidableEq H]

/-- **Finite Tate–Nakayama duality in `CharacterModule` form**
(`tn:nakayama-tate`, dual form).  For a finite group `H`, a class module
`C : Rep ℤ H` with a chosen fundamental class `γ = [c] ∈ Ĥ²(H,C)`, and a f.g.
`ℤ`-free `H`-module `A`, the degree-`i` Tate–Nakayama isomorphism
`Ĥⁱ(H, Hom(A,C)) ≅ (Ĥ²⁻ⁱ(H, A))ᵛ`, where `(-)ᵛ = CharacterModule`.

This is the general-`i`, general-`A` analogue of
`ClassFieldTheory.tnZeroDual` (`i = 0`, `A = ℤ`); it is
`nakayamaTateDualIso` (which does not need `[Module.Finite ℤ A]`). -/
-- blueprint.tex tn:nakayama-tate (dual form); cf. ClassFieldTheory.tnZeroDual
noncomputable def tnDualCharacterModuleIso
    (C : Rep ℤ H) (c : cocycles₂ C) (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (A : Rep ℤ H) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj C) i ≅
      ModuleCat.of ℤ (CharacterModule (tateCohomology A (2 - i))) :=
  nakayamaTateDualIso C c hC hγ A i

/-- **Finite Tate–Nakayama duality in `CharacterModule` form, as an `AddEquiv`**
(`tn:nakayama-tate`, dual form).  The bare additive isomorphism underlying
`tnDualCharacterModuleIso`; the `.toLinearEquiv.toAddEquiv` bundling avoids the
`CharacterModule` `Module ℤ` diamond. -/
-- blueprint.tex tn:nakayama-tate (dual form)
noncomputable def tnDualCharacterModuleAddEquiv
    (C : Rep ℤ H) (c : cocycles₂ C) (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (A : Rep ℤ H) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj C) i ≃+
      CharacterModule (tateCohomology A (2 - i)) :=
  (tnDualCharacterModuleIso C c hC hγ A i).toLinearEquiv.toAddEquiv

end FiniteGroup

/-! ## The finite-layer specialization at `i = 1` -/

section Layer

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Finite-layer degree-1 Tate–Nakayama in `CharacterModule` form**
(`cf:nakayama-tate-profinite`, `i = 1` regime; `tn:nakayama-tate` at `G ⧸ U₀`).

For an open normal `U₀` of the profinite group `G` acting trivially on the f.g.
`ℤ`-free discrete `G`-module `A` (so `A^{U₀} = A` and `A^{U₀}` is f.g. `ℤ`-free),
with `C` a formation module, the finite Tate–Nakayama isomorphism at the finite
quotient `G ⧸ U₀`, degree `i = 1` (so `2 - i = 1`):
`Ĥ¹(G/U₀, Hom(A^{U₀}, C^{U₀})) ≃+ (Ĥ¹(G/U₀, A^{U₀}))ᵛ`,
i.e. `tateCohomology (Hom(A₀,C₀)) 1 ≃+ CharacterModule (Ĥ¹(A₀))`
with `A₀ = Rep.quotientToInvariants A U₀`, `C₀ = Rep.quotientToInvariants C U₀`.

The class-module / fundamental-class inputs for `G ⧸ U₀` are
`FormationModule.isClassModule_fixed` and `fundamentalCocycleLayer_isFundamental`
(via the chosen representing cocycle `fundamentalCocycleLayer`); the f.g. `ℤ`-free
inputs for `A^{U₀}` are the same as in `finite_homFixedLayer`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1); tn:nakayama-tate (dual form)
noncomputable def finiteLayerDegOneTNCharacterModule
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    {C : Rep ℤ G} (fm : FormationModule C)
    (U₀ : OpenNormalSubgroup G)
    [Finite (G ⧸ (U₀ : Subgroup G))] [DecidableEq (G ⧸ (U₀ : Subgroup G))] :
    tateCohomology
        ((Rep.ihom (Rep.quotientToInvariants A (U₀ : Subgroup G))).obj
          (Rep.quotientToInvariants C (U₀ : Subgroup G))) 1 ≃+
      CharacterModule (tateCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) := by
  classical
  have : (U₀ : Subgroup G).Normal := U₀.isNormal'
  -- `A^{U₀}` is f.g. `ℤ`-free (`finite_quotientToInvariants`, `free_quotientToInvariants`).
  have := finite_quotientToInvariants A (U₀ : Subgroup G)
  have := free_quotientToInvariants A (U₀ : Subgroup G)
  -- Class-module / fundamental-class inputs for `G/U₀`.
  have hC : IsClassModule (Rep.quotientToInvariants C (U₀ : Subgroup G)) :=
    fm.isClassModule_fixed U₀.toOpenSubgroup
  have hγ := fundamentalCocycleLayer_isFundamental fm U₀.toOpenSubgroup
  -- The general finite-group `CharacterModule`-form iso at `H = G/U₀`, `i = 1`;
  -- `2 - 1 = 1` identifies the A-side degree, absorbed by the terminal cast.
  have h21 : (2 : ℤ) - 1 = 1 := by norm_num
  exact h21 ▸ tnDualCharacterModuleAddEquiv (Rep.quotientToInvariants C (U₀ : Subgroup G))
    (fundamentalCocycleLayer fm U₀.toOpenSubgroup) hC hγ
    (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1

omit [TotallyDisconnectedSpace G] in
/-- **Value API of `finiteLayerDegOneTNCharacterModule`.**  It is the `i = 1` instance of
the general finite-group `nakayamaTateDualIso` at `G ⧸ U₀` (the `2 - 1 = 1` cast of the
definition is definitional).  Consumers rewrite with this lemma instead of unfolding the
definition (`dashboard/definitions/ClassFieldTheory.finiteLayerDegOneTNCharacterModule.json`).
The f.g. `ℤ`-free instances on `A^{U₀}` are taken as arguments (they are propositions, so any
proof the caller has matches the ones the definition builds). -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1); tn:nakayama-tate (dual form)
theorem finiteLayerDegOneTNCharacterModule_apply
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    {C : Rep ℤ G} (fm : FormationModule C)
    (U₀ : OpenNormalSubgroup G)
    [Finite (G ⧸ (U₀ : Subgroup G))] [DecidableEq (G ⧸ (U₀ : Subgroup G))]
    [Module.Finite ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G))]
    [Module.Free ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G))]
    (z : ↥(tateCohomology
        ((Rep.ihom (Rep.quotientToInvariants A (U₀ : Subgroup G))).obj
          (Rep.quotientToInvariants C (U₀ : Subgroup G))) 1))
    (y : ↥(tateCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)) :
    finiteLayerDegOneTNCharacterModule A fm U₀ z y
      = (nakayamaTateDualIso (Rep.quotientToInvariants C (U₀ : Subgroup G))
            (fundamentalCocycleLayer fm U₀.toOpenSubgroup)
            (fm.isClassModule_fixed U₀.toOpenSubgroup)
            (fundamentalCocycleLayer_isFundamental fm U₀.toOpenSubgroup)
            (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).toLinearEquiv.toAddEquiv z y :=
  rfl

end Layer

end ClassFieldTheory
