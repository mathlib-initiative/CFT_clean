/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Generic bilinear filtered-colimit descent (ModuleCat level)

Reusable infrastructure for clause (d) of the blueprint proposition
`blueprint.tex \label{profinite-cohom:functor-limit}`: the cohomology-level
analogue of the module-level `tCoconeBilin`/`tCoconeDesc` construction in
`CFT/ProfiniteCohomology/CupColimit.lean`, but stated **abstractly** over an
arbitrary filtered index category `J`.  Unlike the module case (where every
vector is fixed by some open `U`, giving the concrete `exists_common` step),
cohomology-class colimit apexes have no concrete "representative" description,
so the descent must go through Mathlib's abstract concrete-filtered-colimit API
(`CategoryTheory.Limits.Concrete.isColimit_exists_rep`,
`Concrete.isColimit_exists_of_rep_eq`) enabled by
`ModuleCat.forget_preservesFilteredColimits`.

## Main definitions

* `ContinuousCohomology.BilinearColimitDescent.bilinDesc` — given colimit
  witnesses `hF : IsColimit cF`, `hF' : IsColimit cF'` for two filtered
  `ModuleCat k`-valued systems `F, F'` and a **diagonal-natural bilinear family**
  `μ U : F.obj U →ₗ[k] F'.obj U →ₗ[k] H.obj U`, the induced bilinear map on the
  colimit apexes `cF.pt →ₗ[k] cF'.pt →ₗ[k] cH.pt`.

## Main statements

* `BilinearColimitDescent.bilinDesc_ι` — the factorisation compatibility: the
  induced bilinear map, precomposed with the cocone legs `cF.ι.app U`,
  `cF'.ι.app U`, agrees with `cH.ι.app U ∘ μ U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology.BilinearColimitDescent

universe v w

variable {k : Type v} [CommRing k]
variable {J : Type v} [Category.{v} J] [IsFiltered J]
variable {F F' H : J ⥤ ModuleCat.{v} k}
variable {cF : Cocone F} {cF' : Cocone F'} {cH : Cocone H}
variable (hF : IsColimit cF) (hF' : IsColimit cF')
variable (μ : (U : J) → (F.obj U →ₗ[k] F'.obj U →ₗ[k] H.obj U))
variable (hμ : ∀ {U V : J} (f : U ⟶ V) (x : F.obj U) (y : F'.obj U),
    μ V (F.map f x) (F'.map f y) = H.map f (μ U x y))

omit [IsFiltered J] in
private theorem leg_map {G : J ⥤ ModuleCat.{v} k} (c : Cocone G) {i j : J}
    (f : i ⟶ j) (x : G.obj i) : c.ι.app j (G.map f x) = c.ι.app i x := by
  have e := ConcreteCategory.congr_hom (c.w f) x
  rwa [ModuleCat.comp_apply] at e

omit [IsFiltered J] in
include hμ in
/-- **Refinement invariance.** Applying the layer bilinear family `μ` at a
refined index `V` (to the images of `x, y` under `F.map f`, `F'.map f`) and then
mapping into the colimit apex `cH.pt` agrees with applying `μ` already at `U` and
then mapping in.  This is the sole consequence of diagonal naturality (`hμ`)
plus the cocone identity `cH.w`. -/
theorem ι_μ_map {U V : J} (f : U ⟶ V) (x : F.obj U) (y : F'.obj U) :
    cH.ι.app V (μ V (F.map f x) (F'.map f y)) = cH.ι.app U (μ U x y) := by
  rw [hμ f x y]
  exact leg_map cH f (μ U x y)

include hF hF' hμ in
/-- **Well-definedness core.** Two representatives of a pair of colimit
elements, taken at possibly different indices `k₁, k₂`, produce the same descent
value.  We refine `k₁, k₂` to a common index using the filtered-colimit
"agree after refining" criterion (`Concrete.isColimit_exists_of_rep_eq`) for both
factor systems, merge the two refinements with `IsFiltered.bowtie`, and conclude
by `ι_μ_map`. -/
theorem common_indep {k₁ k₂ : J}
    (u₁ : F.obj k₁) (u₁' : F'.obj k₁) (u₂ : F.obj k₂) (u₂' : F'.obj k₂)
    (h : cF.ι.app k₁ u₁ = cF.ι.app k₂ u₂)
    (h' : cF'.ι.app k₁ u₁' = cF'.ι.app k₂ u₂') :
    cH.ι.app k₁ (μ k₁ u₁ u₁') = cH.ι.app k₂ (μ k₂ u₂ u₂') := by
  obtain ⟨w₁, a, b, hab⟩ := Concrete.isColimit_exists_of_rep_eq F hF u₁ u₂ h
  obtain ⟨w₂, c, d, hcd⟩ := Concrete.isColimit_exists_of_rep_eq F' hF' u₁' u₂' h'
  obtain ⟨s, α, β, hα, hβ⟩ := IsFiltered.bowtie a c b d
  -- The diagonal maps `φ = a ≫ α : k₁ ⟶ s` and `ψ = b ≫ α : k₂ ⟶ s`.
  have e1 : F.map (a ≫ α) u₁ = F.map (b ≫ α) u₂ := by
    rw [F.map_comp, F.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, hab]
  have e2 : F'.map (a ≫ α) u₁' = F'.map (b ≫ α) u₂' := by
    rw [hα, hβ, F'.map_comp, F'.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, hcd]
  have L := ι_μ_map (cH := cH) μ hμ (a ≫ α) u₁ u₁'
  have R := ι_μ_map (cH := cH) μ hμ (b ≫ α) u₂ u₂'
  rw [← L, ← R, e1, e2]

include hF hF' in
/-- Every pair of colimit elements has representatives at a **common** index. -/
theorem exists_common_rep (x : cF.pt) (x' : cF'.pt) :
    ∃ (i : J) (u : F.obj i) (u' : F'.obj i),
      cF.ι.app i u = x ∧ cF'.ι.app i u' = x' := by
  obtain ⟨i, u, hu⟩ := Concrete.isColimit_exists_rep F hF x
  obtain ⟨j, u', hu'⟩ := Concrete.isColimit_exists_rep F' hF' x'
  refine ⟨IsFiltered.max i j, F.map (IsFiltered.leftToMax i j) u,
      F'.map (IsFiltered.rightToMax i j) u', ?_, ?_⟩
  · rw [← hu]
    exact leg_map _ _ _
  · rw [← hu']
    exact leg_map _ _ _

include hF hF' in
/-- Two colimit elements represented at a common index in the first factor. -/
theorem exists_common_rep_left (x₁ x₂ : cF.pt) (x' : cF'.pt) :
    ∃ (p : J) (u₁ u₂ : F.obj p) (w : F'.obj p),
      cF.ι.app p u₁ = x₁ ∧ cF.ι.app p u₂ = x₂ ∧ cF'.ι.app p w = x' := by
  obtain ⟨i, u₁, hu₁⟩ := Concrete.isColimit_exists_rep F hF x₁
  obtain ⟨j, u₂, hu₂⟩ := Concrete.isColimit_exists_rep F hF x₂
  obtain ⟨l, w, hw⟩ := Concrete.isColimit_exists_rep F' hF' x'
  set m := IsFiltered.max i j with hm
  set p := IsFiltered.max m l with hp
  refine ⟨p,
      F.map (IsFiltered.leftToMax i j ≫ IsFiltered.leftToMax m l) u₁,
      F.map (IsFiltered.rightToMax i j ≫ IsFiltered.leftToMax m l) u₂,
      F'.map (IsFiltered.rightToMax m l) w, ?_, ?_, ?_⟩
  · rw [← hu₁]
    exact leg_map _ _ _
  · rw [← hu₂]
    exact leg_map _ _ _
  · rw [← hw]
    exact leg_map _ _ _

include hF hF' in
/-- Two colimit elements represented at a common index in the second factor. -/
theorem exists_common_rep_right (x : cF.pt) (x₁' x₂' : cF'.pt) :
    ∃ (p : J) (u : F.obj p) (w₁ w₂ : F'.obj p),
      cF.ι.app p u = x ∧ cF'.ι.app p w₁ = x₁' ∧ cF'.ι.app p w₂ = x₂' := by
  obtain ⟨i, u, hu⟩ := Concrete.isColimit_exists_rep F hF x
  obtain ⟨j, w₁, hw₁⟩ := Concrete.isColimit_exists_rep F' hF' x₁'
  obtain ⟨l, w₂, hw₂⟩ := Concrete.isColimit_exists_rep F' hF' x₂'
  set m := IsFiltered.max j l with hm
  set p := IsFiltered.max i m with hp
  refine ⟨p,
      F.map (IsFiltered.leftToMax i m) u,
      F'.map (IsFiltered.leftToMax j l ≫ IsFiltered.rightToMax i m) w₁,
      F'.map (IsFiltered.rightToMax j l ≫ IsFiltered.rightToMax i m) w₂, ?_, ?_, ?_⟩
  · rw [← hu]
    exact leg_map _ _ _
  · rw [← hw₁]
    exact leg_map _ _ _
  · rw [← hw₂]
    exact leg_map _ _ _

include hF hF' in
/-- The descent value on a pair of colimit elements: choose representatives at a
common index and apply `μ` there.  Well-defined by `common_indep`. -/
noncomputable def bilinDescFun (x : cF.pt) (x' : cF'.pt) : cH.pt :=
  cH.ι.app (exists_common_rep hF hF' x x').choose
    (μ _ (exists_common_rep hF hF' x x').choose_spec.choose
      (exists_common_rep hF hF' x x').choose_spec.choose_spec.choose)

include hF hF' hμ in
set_option backward.isDefEq.respectTransparency false in
/-- The defining property of `bilinDescFun`: the value computed from **any**
common-index representatives. -/
theorem bilinDescFun_eq {x : cF.pt} {x' : cF'.pt} {i : J}
    (u : F.obj i) (u' : F'.obj i)
    (hu : cF.ι.app i u = x) (hu' : cF'.ι.app i u' = x') :
    bilinDescFun hF hF' μ x x' = cH.ι.app i (μ i u u') := by
  have E := exists_common_rep hF hF' x x'
  obtain ⟨hEu, hEu'⟩ := E.choose_spec.choose_spec.choose_spec
  exact common_indep hF hF' μ hμ _ _ u u' (hEu.trans hu.symm) (hEu'.trans hu'.symm)

include hF hF' hμ in
/-- **The generic bilinear filtered-colimit descent.**  From the colimit
witnesses `hF`, `hF'` and the diagonal-natural bilinear family `μ`, the induced
bilinear map on the colimit apexes. -/
noncomputable def bilinDesc : cF.pt →ₗ[k] cF'.pt →ₗ[k] cH.pt :=
  LinearMap.mk₂ k (bilinDescFun hF hF' μ)
    (fun x₁ x₂ x' => by
      obtain ⟨p, u₁, u₂, w, h₁, h₂, hw⟩ := exists_common_rep_left hF hF' x₁ x₂ x'
      rw [bilinDescFun_eq hF hF' μ hμ u₁ w h₁ hw,
        bilinDescFun_eq hF hF' μ hμ u₂ w h₂ hw,
        bilinDescFun_eq hF hF' μ hμ (u₁ + u₂) w (by simp only [map_add, h₁, h₂]; try rfl) hw]
      simp only [map_add, LinearMap.add_apply]
      try rfl)
    (fun c x x' => by
      obtain ⟨p, u, w, hu, hw⟩ := exists_common_rep hF hF' x x'
      rw [bilinDescFun_eq hF hF' μ hμ u w hu hw,
        bilinDescFun_eq hF hF' μ hμ (c • u) w (by simp only [map_smul, hu]; try rfl) hw]
      simp only [map_smul, LinearMap.smul_apply]
      try rfl)
    (fun x x₁' x₂' => by
      obtain ⟨p, u, w₁, w₂, hu, h₁, h₂⟩ := exists_common_rep_right hF hF' x x₁' x₂'
      rw [bilinDescFun_eq hF hF' μ hμ u w₁ hu h₁,
        bilinDescFun_eq hF hF' μ hμ u w₂ hu h₂,
        bilinDescFun_eq hF hF' μ hμ u (w₁ + w₂) hu (by simp only [map_add, h₁, h₂]; try rfl)]
      simp only [map_add]
      try rfl)
    (fun c x x' => by
      obtain ⟨p, u, w, hu, hw⟩ := exists_common_rep hF hF' x x'
      rw [bilinDescFun_eq hF hF' μ hμ u w hu hw,
        bilinDescFun_eq hF hF' μ hμ u (c • w) hu (by simp only [map_smul, hw]; try rfl)]
      simp only [map_smul]
      try rfl)

include hF hF' hμ in
/-- **Factorisation compatibility.**  The induced bilinear map on the colimit
apexes, precomposed with the cocone legs, agrees with `cH.ι.app i ∘ μ i`. -/
theorem bilinDesc_ι (i : J) (u : F.obj i) (u' : F'.obj i) :
    bilinDesc hF hF' μ hμ (cF.ι.app i u) (cF'.ι.app i u') = cH.ι.app i (μ i u u') := by
  rw [bilinDesc, LinearMap.mk₂_apply]
  exact bilinDescFun_eq hF hF' μ hμ u u' rfl rfl

end ContinuousCohomology.BilinearColimitDescent
