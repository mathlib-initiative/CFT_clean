/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# For Mathlib: naturality of `ContinuousCohomology.zeroIso`

Staged for a Mathlib PR (not yet opened). Target:
`Mathlib/RepresentationTheory/Homological/ContCohomology/LowDegree.lean`, after `zeroIso`.

Mathlib has the object-level `ContinuousCohomology.zeroIso A : continuousCohomology 0 A ≅ Aᴳ`
but not its naturality in `A`. This file proves it (`zeroIso_naturality`) and packages it as the
natural isomorphism `zeroNatIso k G : functor k G 0 ≅ TopRep.invariantsFunctor k G` between the
degree-0 continuous cohomology functor (`ContinuousCohomology.functor`, staged in
`CFT/.../ContCohomology/Functoriality.lean`) and the invariants functor. It is the
object-level replacement of the natural iso `continuousCohomologyZeroIso` that `port-source`'s
retired `ContinuousCohomologyBasic` provided (`tasks/sources/CONTCOHOM_TOPREP.md` §2).

`π_zeroIso_hom` and `cocycles₀Iso_hom_kerι` describe `zeroIso` and `cocycles₀Iso` through the
projection from the cocycles and the kernel inclusion, which is what the naturality proof needs.

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

universe u v

namespace ContinuousCohomology

open CategoryTheory TopRep

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- On the zeroth cocycles, `zeroIso` is `cocycles₀Iso` followed by `d₀kerIso`. -/
@[reassoc]
theorem π_zeroIso_hom (X : TopRep.{v} k G) :
    HomologicalComplex.homologyπ (homogeneousCochains X) 0 ≫ (zeroIso X).hom =
      (cocycles₀Iso X).hom ≫ TopModuleCat.ofHom (d₀kerIso X).toContinuousLinearMap := by
  simp [zeroIso]
  rfl

/-- `cocycles₀Iso` followed by the kernel inclusion is the inclusion of the cocycles. -/
theorem cocycles₀Iso_hom_kerι (X : TopRep.{v} k G) :
    (cocycles₀Iso X).hom ≫ TopModuleCat.kerι ((homogeneousCochains X).d 0 1) =
      HomologicalComplex.iCycles (homogeneousCochains X) 0 := by
  rw [cocycles₀Iso, Limits.KernelFork.mapIsoOfIsLimit_hom]
  exact (Limits.KernelFork.mapOfIsLimit_ι (Limits.KernelFork.ofι _ _)
    (TopModuleCat.isLimitKer ((homogeneousCochains X).d 0 1)) _).trans (Category.comp_id _)

/-- **Naturality of `zeroIso`**: under `H⁰_cont(G, -) ≅ (-)ᴳ`, the map induced on degree-0
continuous cohomology by a coefficient morphism `f` is the restriction of `f` to invariants. -/
theorem zeroIso_naturality {X Y : TopRep.{v} k G} (f : X ⟶ Y) :
    (functor k G 0).map f ≫ (zeroIso Y).hom =
      (zeroIso X).hom ≫ (invariantsFunctor k G).map f := by
  rw [← cancel_epi (π X 0)]
  simp only [functor_map, map, π, HomologicalComplex.homologyπ_naturality_assoc,
    π_zeroIso_hom_assoc, π_zeroIso_hom]
  ext c
  have hX := congr($(cocycles₀Iso_hom_kerι X).hom c)
  have hY := congr($(cocycles₀Iso_hom_kerι Y).hom
    ((HomologicalComplex.cyclesMap (cochainsMap (ContinuousMonoidHom.id G) f) 0).hom c))
  have hc := congr($(HomologicalComplex.cyclesMap_i
    (cochainsMap (ContinuousMonoidHom.id G) f) 0).hom c)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, TopModuleCat.hom_ofHom]
    at hX hY hc ⊢
  have h1 := congr(($(hY.trans hc)).val 1)
  have h2 := congr(($hX).val 1)
  simp only [TopModuleCat.kerι, TopModuleCat.hom_ofHom] at h1 h2
  exact h1.trans (congrArg (fun x => (Hom.hom f) x) h2.symm)

variable (k G) in
/-- **`H⁰_cont(G, -) ≅ (-)ᴳ`, naturally**: the degree-0 continuous cohomology functor is
naturally isomorphic to the invariants functor, with components `zeroIso`. -/
noncomputable def zeroNatIso : functor k G 0 ≅ invariantsFunctor k G :=
  NatIso.ofComponents zeroIso fun f => zeroIso_naturality f

@[simp]
theorem zeroNatIso_hom_app (X : TopRep.{v} k G) :
    (zeroNatIso k G).hom.app X = (zeroIso X).hom :=
  rfl

end ContinuousCohomology
