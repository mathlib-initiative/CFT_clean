/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualNTRecon

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.SplittingModuleGroupIso

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Inflation


/-!
# Transported-cocycle specialisation of the class-module transport-naturality (`-3-3-1-1`)

Deliverable (B) of the positive-degree residual reconciliation infrastructure
(`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-3-1-1`).

**Reuse before redefine.**  The *general* class-module transport-naturality of the
finite-group Nakayama–Tate Pontryagin duality iso already lives on `main`, in
`ClassFieldTheory.NakayamaTateNonposResidualNTRecon` (landed by the `i ≤ 0`
residual-recon sibling `-3-2-1`).  That version,
`ClassFieldTheory.nakayamaTatePontryaginEquiv_classModuleIso_naturality`, takes an
**arbitrary** transported cocycle `c₂` on `C₂` together with the compatibility
hypothesis

  `hcompat : ((tateCohomologyFunctor 2).map φ.hom).hom (tateClassOfCocycle C₁ c₁)
              = tateClassOfCocycle C₂ c₂`

(the induced degree-`2` map carries the fundamental class of `c₁` to that of `c₂`),
and is strictly more general than the transported-cocycle form this task originally
wanted.  We therefore **consume** it rather than re-declaring it.

This module supplies only the *thin specialisation* the positive-residual assembly
(`-3-3-3`) actually chains: fix `c₂ := classIsoCocycle φ c₁` to be the **transport**
of `c₁` along `φ` (so the fundamental classes correspond by construction, avoiding the
`Classical.choose` unit ambiguity described in the `-3-3-1` route-finding note), and
apply the general lemma.

## Main results

* `ClassFieldTheory.classIsoCocycle` — the `2`-cocycle on `C₂` obtained by
  transporting `c₁` along `φ`, `(mapCocycles₂ id φ.hom) c₁` (the same-group
  specialisation of `TateCohomology.splittingCocycleRelabel`).
* `ClassFieldTheory.classIsoCocycle_hcompat` — the fundamental-class transport
  compatibility for `c₂ = classIsoCocycle φ c₁`: the naturality of
  `tateClassOfCocycle` in the coefficient module under `φ`.  This is the auxiliary
  fundamental-class-data transport the task calls for; it is a *distinct* obligation
  from the cup/`invTop` content deferred inside the general lemma, and is isolated
  here as `sorry -- proof: <this-id>`.
* `ClassFieldTheory.nakayamaTatePontryaginEquiv_classModuleIso_transport` — the
  transported-cocycle specialisation of the general
  `nakayamaTatePontryaginEquiv_classModuleIso_naturality`, obtained by feeding
  `classIsoCocycle_hcompat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology Rep
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-3): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteCLReconSpec (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]

/-- **Transport of a `2`-cocycle along a class-module `Rep`-iso `φ : C₁ ≅ C₂`.**
The induced `2`-cocycle on `C₂`, `c₂ = (mapCocycles₂ id φ.hom) c₁`, obtained by
pushing `c₁` forward through the coefficient iso `φ` (functoriality of `cocycles₂`
in the coefficient module, at the identity group homomorphism).  This is the
same-group specialisation of `TateCohomology.splittingCocycleRelabel`
(`Rep.res (MonoidHom.id Γ) C₁` is defeq to `C₁`). -/
-- blueprint.tex tn:splitting-module (relabel of the representing cocycle, φ : C₁ ≅ C₂)
noncomputable abbrev classIsoCocycle {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂)
    (c₁ : cocycles₂ C₁) : cocycles₂ C₂ :=
  (groupCohomology.mapCocycles₂ (MonoidHom.id Γ) φ.hom).hom c₁

omit [DecidableEq Γ] in
/-- **Fundamental-class transport compatibility for the transported cocycle**
`c₂ = classIsoCocycle φ c₁`.  This is the naturality of `tateClassOfCocycle` in the
coefficient module under the `Rep`-iso `φ : C₁ ≅ C₂`: the induced degree-`2` map
`(tateCohomologyFunctor 2).map φ.hom` sends the fundamental class of `c₁` to the
fundamental class of its transport `classIsoCocycle φ c₁`.  It is exactly the
`hcompat` hypothesis of the general
`nakayamaTatePontryaginEquiv_classModuleIso_naturality`, discharged by construction
for the transported cocycle.

Route (recon, deferred to this task): `tateClassOfCocycle C c` is
`(tateCohomologyIsoGroupCohomology C 2).inv (H2π C c)`, so this is the naturality of
`tateCohomologyIsoGroupCohomology` in the coefficient module composed with the
naturality of `H2π`/`mapCocycles₂` under `φ.hom` at the identity group homomorphism.
This is a *distinct*, smaller obligation from the cup/`invTop` content deferred inside
`nakayamaTateDualIso_classModuleIso_zmodQZ_content`. -/
-- blueprint.tex tn:splitting-module + tn:nakayama-tate — fundamental-class transport under φ
theorem classIsoCocycle_hcompat {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂) (c₁ : cocycles₂ C₁) :
    ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ.hom).hom (tateClassOfCocycle C₁ c₁)
      = tateClassOfCocycle C₂ (classIsoCocycle φ c₁) := by
  -- Naturality of the Tate↔group comparison `Ĥ² ≅ H²` in the coefficient module
  -- (`ClassFieldTheory.tateIso_hom_naturality`), converted from the `.hom`
  -- (comparison) form to the `.inv` form used by `tateClassOfCocycle`.
  have hnat := ClassFieldTheory.tateIso_hom_naturality (G' := Γ) φ.hom
  have key : (TateCohomology.tateCohomologyIsoGroupCohomology C₁ 2).inv ≫
        (tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ.hom
      = groupCohomology.map (MonoidHom.id Γ) φ.hom 2 ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology C₂ 2).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hnat
  -- Apply the composition equation to the class `[c₁] = H2π C₁ c₁`.
  have happ := congrArg (fun m => m.hom ((groupCohomology.H2π C₁).hom c₁)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- Both sides are `tateClassOfCocycle`; the RHS uses `H2π ∘ map = mapCocycles₂ ∘ H2π`.
  rw [tateClassOfCocycle, tateClassOfCocycle, classIsoCocycle,
    ← groupCohomology.H2π_comp_map_apply]
  exact happ

omit [DecidableEq Γ] in
/-- **`.symm`-oriented fundamental-class transport compatibility.**  For a class-module
`Rep`-iso `φ : C₁ ≅ C₂` and a cocycle `c₂` on `C₂`, the transported cocycle
`classIsoCocycle φ.symm c₂` (living on `C₁`) has its fundamental class carried onto
`c₂`'s by the *forward* degree-`2` map `(tateCohomologyFunctor 2).map φ.hom`.  This is
`classIsoCocycle_hcompat φ.symm c₂` post-composed with the cancellation
`φ.symm.hom ≫ φ.hom = 𝟙`; it supplies the `hcompat` hypothesis of the class-module
transport naturality when the Hom-side cocycle is `classIsoCocycle φ.symm c₂`.  Kept
generic (and elaborated once here) so its consumer instantiates it by application
rather than re-elaborating the giant `tateClassOfCocycle` type inline. -/
-- blueprint.tex tn:splitting-module + tn:nakayama-tate — fundamental-class transport, `.symm` form
theorem classIsoCocycle_hcompat_symm {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂) (c₂ : cocycles₂ C₂) :
    ((tateCohomologyFunctor (R := ℤ) (G := Γ) 2).map φ.hom).hom
        (tateClassOfCocycle C₁ (classIsoCocycle φ.symm c₂))
      = tateClassOfCocycle C₂ c₂ := by
  rw [← classIsoCocycle_hcompat φ.symm c₂, ← ModuleCat.comp_apply, ← Functor.map_comp,
    Iso.symm_hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id, ModuleCat.id_apply]

/-- **Transported-cocycle specialisation of the class-module transport-naturality of
`nakayamaTatePontryaginEquiv`** (deliverable (B) of `-3-3-1`, transported-cocycle
form).  Specialises the general
`ClassFieldTheory.nakayamaTatePontryaginEquiv_classModuleIso_naturality` to the
**transported** cocycle `c₂ = classIsoCocycle φ c₁`, supplying the `hcompat`
hypothesis via `classIsoCocycle_hcompat`.  Because `c₂` is the transport of `c₁` (not
an independently chosen fundamental cocycle), the two fundamental classes correspond
and the unit ambiguity of the `-3-3-1` route-finding note does not arise.

This is the exact form the positive residual assembly `-3-3-3` chains, where the
Hom-side cocycle lives on `Rep.res q̄ (fixedRep D N_U)` and is reconciled with the
`Q_K`-native residual layer by the (C) coefficient iso. -/
-- blueprint.tex tn:nakayama-tate (Pontryagin-dual form) — class-module transport, cocycle transport
theorem nakayamaTatePontryaginEquiv_classModuleIso_transport
    {C₁ C₂ : Rep ℤ Γ} (φ : C₁ ≅ C₂) (c₁ : cocycles₂ C₁)
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ (classIsoCocycle φ c₁)))
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ)
    (x : Multiplicative ↥(tateCohomology ((Rep.ihom A).obj C₁) i)) :
    nakayamaTatePontryaginEquiv C₂ (classIsoCocycle φ c₁) hC₂ hγ₂ A i
        (Multiplicative.ofAdd
          ((classModuleTateHomMap φ A i).hom (Multiplicative.toAdd x)))
      = nakayamaTatePontryaginEquiv C₁ c₁ hC₁ hγ₁ A i x :=
  nakayamaTatePontryaginEquiv_classModuleIso_naturality φ c₁ (classIsoCocycle φ c₁)
    hC₁ hγ₁ hC₂ hγ₂ (classIsoCocycle_hcompat φ c₁) A i x

end ClassFieldTheory
