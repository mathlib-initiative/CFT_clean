/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Generic additive filtered-colimit descent (ModuleCat → AddCommGroup)

Single-variable additive analogue of
`CFT/ProfiniteCohomology/BilinearColimitDescent.lean`.  Given a filtered
`ModuleCat k`-valued system `F : J ⥤ ModuleCat k` with colimit witness
`hF : IsColimit cF`, and a **cocone-compatible family of additive maps**
`φ U : F.obj U →+ T` into an *arbitrary* `AddCommGroup` target `T : Type*`
(not necessarily a `ModuleCat`), we descend `φ` to an `AddMonoidHom` on the
colimit apex's carrier type `cF.pt →+ T`.

Descending into an arbitrary `AddCommGroup` in `Type 0` this way avoids the
universe wall of a category-level `IsColimit.desc`, which would require the
target to be an object of `ModuleCat.{v}`.

The construction goes through Mathlib's abstract concrete-filtered-colimit API
(`CategoryTheory.Limits.Concrete.isColimit_exists_rep`,
`Concrete.isColimit_exists_of_rep_eq`), enabled by
`ModuleCat.forget_preservesFilteredColimits`.

## Main definitions

* `ContinuousCohomology.AdditiveColimitDescent.addDesc` — the descent
  `cF.pt →+ T`.

## Main statements

* `AdditiveColimitDescent.addDesc_ι` — the factorisation compatibility with the
  cocone legs.
* `AdditiveColimitDescent.addDesc_injective` — injectivity from per-leg
  injectivity.
* `AdditiveColimitDescent.addDesc_range` — the range as the supremum of leg
  ranges.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology.AdditiveColimitDescent

universe v

variable {k : Type v} [CommRing k]
variable {J : Type v} [Category.{v} J] [IsFiltered J]
variable {F : J ⥤ ModuleCat.{v} k}
variable {cF : Cocone F} (hF : IsColimit cF)
variable {T : Type*} [AddCommGroup T]
variable (φ : (U : J) → (F.obj U →+ T))
variable (hφ : ∀ {U V : J} (f : U ⟶ V) (x : F.obj U), φ V (F.map f x) = φ U x)

omit [IsFiltered J] in
private theorem leg_map {G : J ⥤ ModuleCat.{v} k} (c : Cocone G) {i j : J}
    (f : i ⟶ j) (x : G.obj i) : c.ι.app j (G.map f x) = c.ι.app i x := by
  have e := ConcreteCategory.congr_hom (c.w f) x
  rwa [ModuleCat.comp_apply] at e

include hF hφ in
/-- **Well-definedness core.**  Two representatives of the *same* colimit element,
taken at possibly different indices `k₁, k₂`, produce the same descent value.  We
refine `k₁, k₂` to a common index using `Concrete.isColimit_exists_of_rep_eq` and
conclude by cocone compatibility `hφ`. -/
theorem common_indep {k₁ k₂ : J} (u₁ : F.obj k₁) (u₂ : F.obj k₂)
    (h : cF.ι.app k₁ u₁ = cF.ι.app k₂ u₂) : φ k₁ u₁ = φ k₂ u₂ := by
  obtain ⟨w, a, b, hab⟩ := Concrete.isColimit_exists_of_rep_eq F hF u₁ u₂ h
  have L : φ w (F.map a u₁) = φ k₁ u₁ := hφ a u₁
  have R : φ w (F.map b u₂) = φ k₂ u₂ := hφ b u₂
  rw [← L, ← R, hab]

include hF in
/-- Every colimit element has a representative at some index. -/
theorem exists_rep (x : cF.pt) : ∃ (i : J) (u : F.obj i), cF.ι.app i u = x :=
  Concrete.isColimit_exists_rep F hF x

include hF in
/-- Two colimit elements represented at a **common** index. -/
theorem exists_common_rep₂ (x₁ x₂ : cF.pt) :
    ∃ (p : J) (u₁ u₂ : F.obj p), cF.ι.app p u₁ = x₁ ∧ cF.ι.app p u₂ = x₂ := by
  obtain ⟨i, u₁, hu₁⟩ := Concrete.isColimit_exists_rep F hF x₁
  obtain ⟨j, u₂, hu₂⟩ := Concrete.isColimit_exists_rep F hF x₂
  refine ⟨IsFiltered.max i j, F.map (IsFiltered.leftToMax i j) u₁,
      F.map (IsFiltered.rightToMax i j) u₂, ?_, ?_⟩
  · rw [← hu₁]; exact leg_map _ _ _
  · rw [← hu₂]; exact leg_map _ _ _

include hF in
/-- The descent value on a colimit element: choose a representative and apply `φ`
there.  Well-defined by `common_indep`. -/
noncomputable def addDescFun (x : cF.pt) : T :=
  φ (exists_rep hF x).choose (exists_rep hF x).choose_spec.choose

include hF hφ in
/-- The defining property of `addDescFun`: the value computed from **any**
representative. -/
theorem addDescFun_eq {x : cF.pt} {i : J} (u : F.obj i) (hu : cF.ι.app i u = x) :
    addDescFun hF φ x = φ i u := by
  have E := exists_rep hF x
  exact common_indep hF φ hφ _ u (E.choose_spec.choose_spec.trans hu.symm)

include hF hφ in
/-- **The generic additive filtered-colimit descent.**  From the colimit witness
`hF` and the cocone-compatible family `φ`, the induced `AddMonoidHom` on the
colimit apex's carrier type, valued in the arbitrary `AddCommGroup` `T`. -/
noncomputable def addDesc : cF.pt →+ T :=
  AddMonoidHom.mk' (addDescFun hF φ) (fun x₁ x₂ => by
    obtain ⟨p, u₁, u₂, h₁, h₂⟩ := exists_common_rep₂ hF x₁ x₂
    have hsum : cF.ι.app p (u₁ + u₂) = x₁ + x₂ := by
      rw [← h₁, ← h₂]; exact map_add _ _ _
    rw [addDescFun_eq hF φ hφ u₁ h₁, addDescFun_eq hF φ hφ u₂ h₂,
      addDescFun_eq hF φ hφ (u₁ + u₂) hsum, map_add])

include hF hφ in
/-- **Factorisation compatibility.**  The descent, precomposed with the cocone
legs `cF.ι.app U`, agrees with `φ U`. -/
theorem addDesc_ι (U : J) (a : F.obj U) : addDesc hF φ hφ (cF.ι.app U a) = φ U a := by
  rw [addDesc, AddMonoidHom.mk'_apply]
  exact addDescFun_eq hF φ hφ a rfl

include hF hφ in
/-- **Injectivity.**  If every leg `φ U` is injective, so is the descent. -/
theorem addDesc_injective (hinj : ∀ U, Function.Injective (φ U)) :
    Function.Injective (addDesc hF φ hφ) := by
  intro x y hxy
  obtain ⟨p, u, w, hu, hw⟩ := exists_common_rep₂ hF x y
  rw [← hu, ← hw, addDesc_ι hF φ hφ, addDesc_ι hF φ hφ] at hxy
  rw [← hu, ← hw, hinj p hxy]

include hF hφ in
/-- **Range.**  The range of the descent is the supremum of the leg ranges. -/
theorem addDesc_range :
    AddMonoidHom.range (addDesc hF φ hφ) = ⨆ U : J, AddMonoidHom.range (φ U) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, u, hu⟩ := exists_rep hF x
    rw [← hu, addDesc_ι hF φ hφ]
    exact le_iSup (fun U => AddMonoidHom.range (φ U)) i ⟨u, rfl⟩
  · refine iSup_le fun U => ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨cF.ι.app U a, addDesc_ι hF φ hφ U a⟩

end ContinuousCohomology.AdditiveColimitDescent
