/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaMap

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerPontryaginDual


/-!
# Finite-group Nakayama–Tate duality in Pontryagin-dual form

For a **finite** group `Γ`, a class module `C'` with fundamental cocycle `c`
(`hC : IsClassModule C'`, `hγ : IsFundamentalClass C' (tateClassOfCocycle C' c)`),
a `ℤ`-free finitely generated `Γ`-module `A'`, and any `i : ℤ`, this file packages
the Tate–Nakayama duality into **Pontryagin-dual form**:
```
Multiplicative Ĥⁱ(Γ, Hom(A',C')) ≃* PontryaginDual (Multiplicative Ĥ²⁻ⁱ(Γ, A')).
```

## Route

* `TateCohomology.tn_nakayama_tate C' c hC hγ A' i` gives
  `IsIso (nakayamaAdjoint C' A' i)`, the `ModuleCat ℤ` iso
  `Ĥⁱ(Γ, Hom(A',C')) ≅ (ihom Ĥ²⁻ⁱ(Γ,A')).obj Ĥ²(Γ,C')`.
* The class-formation invariant map (`ClassFieldTheory.invTop`, blueprint
  `tn:cup-delta-gamma`) plus the `#Γ`-torsion identification
  `ZMod (#Γ) ≅ (1/#Γ)ℤ/ℤ ⊆ ℚ/ℤ` (`ClassFieldTheory.zmodQZTorsionEquiv`) and the
  torsion/`ℚ/ℤ` arrow bookkeeping (`torsionArrowEquiv`, `qArrowCharacterModuleEquiv`) turn the
  internal-hom `Ĥ²⁻ⁱ(Γ,A') →ₗ[ℤ] Ĥ²(Γ,C')` into `CharacterModule Ĥ²⁻ⁱ(Γ,A')`.
  This is `nakayamaTateDualIso` — the exact general-`i`, general-`A` analogue of
  `ClassFieldTheory.tnZeroDual` (which is the `i = 0`, `A = ℤ` special case).
* `ContinuousCohomology.characterModulePontryaginDualEquiv` transports the finite
  `CharacterModule` dual into the topological Pontryagin dual, giving
  `nakayamaTatePontryaginEquiv`.

Both `[Module.Free ℤ A']` and `[Module.Finite ℤ A']` are carried exactly; no new
axioms are introduced.  This is reusable at the cofinal trivial-action layers
(`Γ = G/U`, `A' = A^U = A`) and, at `Γ = G/W`, as the base of the general-`U`
relative extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TateCohomology groupCohomology
open TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]` (`tateCohomology`): `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids. A
-- named `local instance` is `instanceReducible`, so the statements stay defeq-interchangeable
-- with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteFiniteNakayamaTatePontryagin
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
variable (C' : Rep ℤ Γ) (c : cocycles₂ C')

/-- Discrete topology on a Tate cohomology group (a finite abelian group), so the
topological Pontryagin dual `PontryaginDual (Multiplicative ↥(Ĥⁿ(Γ,A)))` is
well-typed.  Mirrors `instTopFiniteLayerGen` for the ordinary-cohomology layers. -/
instance instTopTateCohomology (A : Rep ℤ Γ) (n : ℤ) :
    TopologicalSpace ↥(tateCohomology A n) := ⊥

instance instDiscreteTateCohomology (A : Rep ℤ Γ) (n : ℤ) :
    DiscreteTopology ↥(tateCohomology A n) := ⟨rfl⟩

/-- **Object-level Nakayama–Tate duality in `CharacterModule` form** (general `i`,
general `ℤ`-free `A`).  The `ModuleCat ℤ` isomorphism
`Ĥⁱ(Γ, Hom(A',C')) ≅ CharacterModule Ĥ²⁻ⁱ(Γ, A')`, obtained from the
Tate–Nakayama adjoint isomorphism `nakayamaAdjoint` (`tn:nakayama-tate`) by
identifying the codomain `Ĥ²(Γ,C')` with the `#Γ`-torsion `(1/#Γ)ℤ/ℤ ⊆ ℚ/ℤ` via
the invariant map, then reading the internal-hom `Ĥ²⁻ⁱ(Γ,A') →ₗ Ĥ²(Γ,C')` as a
`ℚ/ℤ`-valued character.  This is the general-`i`, general-`A` analogue of
`ClassFieldTheory.tnZeroDual` (the `i = 0`, `A = ℤ` special case). -/
-- blueprint.tex tn:nakayama-tate (dual form) + tn:cup-delta-gamma (inv)
noncomputable def nakayamaTateDualIso
    (hC : IsClassModule C')
    (hγ : IsFundamentalClass C' (tateClassOfCocycle C' c))
    (A' : Rep ℤ Γ) [Module.Free ℤ A'] (i : ℤ) :
    tateCohomology ((Rep.ihom A').obj C') i ≅
      ModuleCat.of ℤ (CharacterModule (tateCohomology A' (2 - i))) := by
  classical
  -- `A'` is `ℤ`-free, so the Tate–Nakayama adjoint is an iso (`tn_nakayama_tate`).
  haveI := tn_nakayama_tate C' c hC hγ A' i
  -- Every element of `Ĥ²⁻ⁱ(Γ,A')` is `#Γ`-torsion (`foundations:annihilation`).
  have hX : ∀ x : (tateCohomology A' (2 - i) : Type),
      (Nat.card Γ : ℤ) • x = 0 := by
    intro x
    rw [Nat.card_eq_fintype_card, natCast_zsmul]
    exact card_smul_tateCohomology A' (2 - i) x
  -- Invariant map + torsion identification give `Ĥ²(Γ,C') ≅ (ℚ/ℤ)[#Γ]`.
  let e0 :
      (tateCohomology C' 2 : Type) ≃+
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card Γ : ℤ)) :=
    (invTop C' c hC hγ).trans (zmodQZTorsionEquiv (G := Γ))
  -- Promote to a `ℤ`-linear equivalence (ℤ-scalars are unique on both sides).
  let ea :
      tateCohomology C' 2 ≃ₗ[ℤ]
        (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (Nat.card Γ : ℤ)) :=
    e0.toLinearEquiv (fun r x => by
      simpa only [Int.cast_id] using map_intCast_smul e0 ℤ ℤ r x)
  -- The codomain identification lives on the nice torsion target `T = (ℚ/ℤ)[#Γ]`:
  --   `(Ĥ²⁻ⁱ(Γ,A') ⟶ T) ≃ₗ (Ĥ²⁻ⁱ(Γ,A') →ₗ T) ≃ₗ (Ĥ²⁻ⁱ(Γ,A') →ₗ ℚ/ℤ) ≃ₗ CharacterModule …`.
  let codEquiv :
      ((ihom (tateCohomology A' (2 - i))).obj
          (ModuleCat.of ℤ (Submodule.torsionBy ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
            (Nat.card Γ : ℤ))) : Type)
        ≃ₗ[ℤ] CharacterModule (tateCohomology A' (2 - i)) :=
    ModuleCat.homLinearEquiv.trans
      ((torsionArrowEquiv (tateCohomology A' (2 - i) : Type) hX).trans
        (qArrowCharacterModuleEquiv (tateCohomology A' (2 - i) : Type)))
  -- Assemble: adjoint iso, reindex `i + (2-i) = 2`, post-compose `ihom.mapIso ea`
  -- (kept in `ModuleCat`), then the codomain identification.
  refine asIso (nakayamaAdjoint C' A' i) ≪≫ eqToIso ?_ ≪≫
    (ihom (tateCohomology A' (2 - i))).mapIso ea.toModuleIso ≪≫
    codEquiv.toModuleIso
  · congr 1
    congr 1
    · norm_num

/-- **Finite-group Nakayama–Tate duality in Pontryagin-dual form.**  For a finite
group `Γ`, class module `C'` with fundamental cocycle `c`, a `ℤ`-free finitely
generated `Γ`-module `A'`, and any `i : ℤ`, the Tate–Nakayama duality is a group
isomorphism
`Multiplicative Ĥⁱ(Γ, Hom(A',C')) ≃* PontryaginDual (Multiplicative Ĥ²⁻ⁱ(Γ, A'))`.
Obtained from the `CharacterModule`-form iso `nakayamaTateDualIso` and the
finite-level reconciliation `characterModulePontryaginDualEquiv`. -/
-- blueprint.tex tn:nakayama-tate (Pontryagin-dual form)
noncomputable def nakayamaTatePontryaginEquiv
    (hC : IsClassModule C')
    (hγ : IsFundamentalClass C' (tateClassOfCocycle C' c))
    (A' : Rep ℤ Γ) [Module.Free ℤ A'] [Module.Finite ℤ A'] (i : ℤ) :
    Multiplicative ↥(tateCohomology ((Rep.ihom A').obj C') i)
      ≃* PontryaginDual (Multiplicative ↥(tateCohomology A' (2 - i))) := by
  classical
  -- Both sides are finite (`tn_nakayama_tate_finite`); give the A-side the discrete
  -- topology so `characterModulePontryaginDualEquiv` applies.
  haveI : Finite ↥(tateCohomology A' (2 - i)) :=
    (tn_nakayama_tate_finite C' c hC hγ A' i).2
  -- The `CharacterModule`-form iso, as an additive equivalence.
  let D := nakayamaTateDualIso C' c hC hγ A' i
  exact (AddEquiv.toMultiplicative D.toLinearEquiv.toAddEquiv).trans
    (characterModulePontryaginDualEquiv ↥(tateCohomology A' (2 - i)))

/-- **Unfolding lemma for `nakayamaTatePontryaginEquiv`** (the API consumers use instead of
unfolding it): the Pontryagin character of `z`, evaluated at `y`, is the `qCircleHom`-image of
the `CharacterModule`-form character `nakayamaTateDualIso … z` evaluated at `y`. -/
theorem nakayamaTatePontryaginEquiv_apply_eq_qCircleHom
    (hC : IsClassModule C')
    (hγ : IsFundamentalClass C' (tateClassOfCocycle C' c))
    (A' : Rep ℤ Γ) [Module.Free ℤ A'] [Module.Finite ℤ A'] (i : ℤ)
    (z : Multiplicative ↥(tateCohomology ((Rep.ihom A').obj C') i))
    (y : Multiplicative ↥(tateCohomology A' (2 - i))) :
    nakayamaTatePontryaginEquiv C' c hC hγ A' i z y
      = qCircleHom (Multiplicative.ofAdd
          (((nakayamaTateDualIso C' c hC hγ A' i).toLinearEquiv.toAddEquiv z.toAdd :
              ↥(tateCohomology A' (2 - i)) →+ AddCircle (1 : ℚ)) y.toAdd)) :=
  rfl

/-- **Unfolding lemma for `nakayamaTatePontryaginEquiv`, `CharacterModule` form**: the
Pontryagin character of `z` is `characterModulePontryaginDualEquiv` of the
`CharacterModule`-form character `nakayamaTateDualIso … z` (any `Finite` witness on the
A-side Tate group: it is a `Prop`). -/
theorem nakayamaTatePontryaginEquiv_apply_eq_characterModule
    (hC : IsClassModule C')
    (hγ : IsFundamentalClass C' (tateClassOfCocycle C' c))
    (A' : Rep ℤ Γ) [Module.Free ℤ A'] [Module.Finite ℤ A'] (i : ℤ)
    [Finite ↥(tateCohomology A' (2 - i))]
    (z : Multiplicative ↥(tateCohomology ((Rep.ihom A').obj C') i)) :
    nakayamaTatePontryaginEquiv C' c hC hγ A' i z
      = characterModulePontryaginDualEquiv ↥(tateCohomology A' (2 - i))
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C' c hC hγ A' i).toLinearEquiv.toAddEquiv z.toAdd)) :=
  rfl

/-- **Finite-group heart of `cf:rec` at `i = 0`, `A = ℤ`** (STEP B core,
`class-formations-10-1-2-2`).  The general-`i`, general-`A` Nakayama–Tate
`CharacterModule`-form iso `nakayamaTateDualIso` specialises, at `i = 0` and
`A' = Zrep = ℤ` (trivial action), to the finite reciprocity machinery's
`ClassFieldTheory.tnZeroDual` — the degree-`0`, `A = ℤ` Tate–Nakayama adjoint that
`rho`/`rhoNormQuot`/`rec` (`def:finrec-rec`) are built from.  This identity is
**definitional** (both isos are assembled from the same `nakayamaAdjoint C' Zrep 0`,
the same invariant-map/torsion identification `invTop › zmodQZTorsionEquiv`, and the
same `CharacterModule` codomain bookkeeping).

It is the reusable bridge from the profinite-assembly finite Nakayama–Tate iso
(`nakayamaTatePontryaginEquiv`, consumed by `cofinalHomSideNonposLayerPontryaginEquiv`)
to the finite reciprocity homomorphism `rec` (`def:finrec-rec`), and is the genuine
`def:finrec-rec` degree-0 content underlying STEP B (`class-formations-10-1-2-2`). -/
-- blueprint.tex tn:nakayama-tate / def:finrec-rec (i=0, A=ℤ: nakayamaTateDualIso = tnZeroDual)
theorem nakayamaTateDualIso_zrep_zero_eq_tnZeroDual
    (hC : IsClassModule C') (hγ : IsFundamentalClass C' (tateClassOfCocycle C' c)) :
    nakayamaTateDualIso C' c hC hγ (Zrep (G := Γ)) 0 = tnZeroDual C' c hC hγ :=
  rfl

end ClassFieldTheory
