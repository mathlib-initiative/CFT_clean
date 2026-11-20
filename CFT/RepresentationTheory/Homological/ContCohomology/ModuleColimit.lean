/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Separation.Connected

/-!
# Module-level analogue of `profinite-cohom:colim`: `A = varinjlim_U A^U`

This module formalises the *coefficient* (module) level of the profinite
colimit node `blueprint.tex \label{profinite-cohom:colim}`: for a discrete
`G`-module `A` over a profinite group `G`, the fixed submodules `A^U`
(over the open normal subgroups `U ⊴ G`, ordered by reverse inclusion) with the
inclusions `A^U ↪ A^V` (`V ≤ U`) as transition maps and the inclusions
`A^U ↪ A` as cocone structure maps exhibit `A` as the filtered colimit
`A = varinjlim_U A^U` in `ModuleCat k`.

## Main definitions

* `ContinuousCohomology.fixedModuleSystem A` — the direct system
  `U ↦ A^U` on `(OpenNormalSubgroup G)ᵒᵖ`.
* `ContinuousCohomology.fixedModuleCocone A` — the cocone with apex the
  underlying module of `A` and structure maps the inclusions `A^U ↪ A`.

## Main results

* `ContinuousCohomology.exists_openNormalSubgroup_mem_invariants` — for a
  discrete `A` every vector is fixed by some open normal subgroup (uses that in
  a profinite group every open neighbourhood of `1` contains an open normal
  subgroup, `ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`).
* `ContinuousCohomology.isColimit_fixedModuleCocone` — the colimit
  identification `A = varinjlim_U A^U`.

Reuses `IsDiscrete`, `Rep.quotientToInvariants`, `invariants_comp_subtype_mono` from
`FiniteLayers.lean`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Rep Representation

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section System

variable (A : Rep k G)

/-- The **module-level fixed-submodule direct system** as a functor on the poset
of open normal subgroups (ordered by reverse inclusion), sending `U` to the
`k`-module `A^U` with the `k`-linear inclusions `A^U ↪ A^V` (`V ≤ U`) as
transition maps. -/
-- blueprint.tex profinite-cohom:colim (the direct system `U ↦ A^U`, coefficient level)
noncomputable def fixedModuleSystem : (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k where
  obj U := ModuleCat.of k (Rep.quotientToInvariants A (U.unop : Subgroup G)).V
  map {U V} f := ModuleCat.ofHom (Submodule.inclusion
    (invariants_comp_subtype_mono (show ((V.unop : Subgroup G)) ≤ (U.unop : Subgroup G)
      from fun _ hx => (leOfHom f.unop) hx)))
  map_id U := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    rfl
  map_comp {U V W} f g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    rfl

-- `@[implicit_reducible]` is applied as a separate `attribute` command rather than as an
-- attribute on the declaration, so that the declaration's signature text stays byte-identical
-- to `port-source` (the port gate diffs signature lines; PORT_STANDARD.md §3 rules 3 and 5).
attribute [implicit_reducible] fixedModuleSystem

/-- The **coefficient cocone** with apex the underlying module of `A` over the
system `fixedModuleSystem A`: the structure map at the layer `U` is the
inclusion `A^U ↪ A`. Cocone compatibility is the equality of inclusions. -/
-- blueprint.tex profinite-cohom:colim (cocone `A^U ↪ A` into the apex `A`)
noncomputable def fixedModuleCocone : Cocone (fixedModuleSystem A) where
  pt := ModuleCat.of k A.V
  ι :=
    { app := fun U => ModuleCat.ofHom
        (Submodule.subtype (invariants (A.ρ.comp ((U.unop : Subgroup G)).subtype)))
      naturality := fun U V f => by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun x => ?_
        rfl }

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem fixedModuleCocone_pt : (fixedModuleCocone A).pt = ModuleCat.of k A.V := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem fixedModuleCocone_ι_app (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (fixedModuleCocone A).ι.app U
      = ModuleCat.ofHom
        (Submodule.subtype (invariants (A.ρ.comp ((U.unop : Subgroup G)).subtype))) := rfl

end System

section Colimit

variable {A : Rep k G}

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The defining `Iff` of `IsDiscrete` (`FiniteLayers.lean`), i.e. its intended unfolding
point: `IsDiscrete A` is exactly the openness of every stabiliser `{g | ρ g a = a}`.

`IsDiscrete` is a plain `def`, so *applying* a hypothesis `hA : IsDiscrete A` to an element
(`hA a`) is a default-transparency step (TechDebt.md Part I §8, the "`Function.Injective`
applied as a function" pattern).  Consumers go through this `Iff.rfl` lemma instead, which is
the API form of the same step and needs no transparency concession. -/
theorem isDiscrete_iff (A : Rep k G) :
    IsDiscrete A ↔ ∀ a : A, IsOpen {g : G | A.ρ g a = a} := Iff.rfl

/-- For a discrete `G`-module `A` over a profinite group `G`, every vector `a` is
fixed by some open normal subgroup, i.e. `a ∈ A^U` for some open normal `U`.
The stabiliser `{g | ρ g a = a}` is an open neighbourhood of `1` (discreteness),
and in a profinite group every such neighbourhood contains an open normal
subgroup. -/
-- blueprint.tex profinite-cohom:colim (`A = ⋃_U A^U` for discrete `A`)
theorem exists_openNormalSubgroup_mem_invariants (hA : IsDiscrete A) (a : A) :
    ∃ U : OpenNormalSubgroup G, a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype) := by
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := {g : G | A.ρ g a = a}) ((isDiscrete_iff A).mp hA a) (by simp)
  refine ⟨H, ?_⟩
  rw [mem_invariants]
  intro g
  exact hH g.property

variable (s : Cocone (fixedModuleSystem A))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Naturality of the cocone maps at the module level: including `A^X ↪ A^W`
(`W ≤ X`) and then applying `s.ι.app (op W)` recovers `s.ι.app (op X)`. -/
theorem coconeVal_incl {W X : OpenNormalSubgroup G} (hWX : W ≤ X) (a : A.V)
    (hX : a ∈ invariants (A.ρ.comp (X : Subgroup G).subtype)) :
    (s.ι.app (op X)).hom ⟨a, hX⟩
      = (s.ι.app (op W)).hom ⟨a, invariants_comp_subtype_mono (fun _ hx => hWX hx) hX⟩ := by
  have hnat := s.w ((homOfLE hWX).op)
  rw [← hnat]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The value `s.ι.app (op U) ⟨a, _⟩` is independent of the open normal subgroup
`U` fixing `a`: two choices agree via their intersection `U ⊓ V`. -/
theorem coconeVal_indep {U V : OpenNormalSubgroup G} (a : A.V)
    (hU : a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hV : a ∈ invariants (A.ρ.comp (V : Subgroup G).subtype)) :
    (s.ι.app (op U)).hom ⟨a, hU⟩ = (s.ι.app (op V)).hom ⟨a, hV⟩ := by
  rw [coconeVal_incl s (inf_le_left : U ⊓ V ≤ U) a hU,
      coconeVal_incl s (inf_le_right : U ⊓ V ≤ V) a hV]

/-- The underlying function of the descent map `A → s.pt` out of the colimit: send
`a` to `s.ι.app (op U) ⟨a, _⟩` for any open normal `U` fixing `a` (well-defined by
`coconeVal_indep`). -/
noncomputable def descFun (hA : IsDiscrete A) (a : A.V) : s.pt :=
  (s.ι.app (op (exists_openNormalSubgroup_mem_invariants hA a).choose)).hom
    ⟨a, (exists_openNormalSubgroup_mem_invariants hA a).choose_spec⟩

theorem descFun_apply (hA : IsDiscrete A) {U : OpenNormalSubgroup G} (a : A.V)
    (hU : a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype)) :
    descFun s hA a = (s.ι.app (op U)).hom ⟨a, hU⟩ :=
  coconeVal_indep s a _ hU

/-- The descent map `A → s.pt` as a `k`-linear map. -/
noncomputable def coconeDesc (hA : IsDiscrete A) : A.V →ₗ[k] s.pt where
  toFun := descFun s hA
  map_add' a b := by
    obtain ⟨Ua, hUa⟩ := exists_openNormalSubgroup_mem_invariants hA a
    obtain ⟨Ub, hUb⟩ := exists_openNormalSubgroup_mem_invariants hA b
    have haW : a ∈ invariants (A.ρ.comp ((Ua ⊓ Ub : OpenNormalSubgroup G) : Subgroup G).subtype) :=
      invariants_comp_subtype_mono (fun _ hx => (inf_le_left : Ua ⊓ Ub ≤ Ua) hx) hUa
    have hbW : b ∈ invariants (A.ρ.comp ((Ua ⊓ Ub : OpenNormalSubgroup G) : Subgroup G).subtype) :=
      invariants_comp_subtype_mono (fun _ hx => (inf_le_right : Ua ⊓ Ub ≤ Ub) hx) hUb
    rw [descFun_apply s hA a haW, descFun_apply s hA b hbW,
        descFun_apply s hA (a + b) (Submodule.add_mem _ haW hbW)]
    exact (s.ι.app (op (Ua ⊓ Ub))).hom.map_add ⟨a, haW⟩ ⟨b, hbW⟩
  map_smul' c a := by
    obtain ⟨U, hU⟩ := exists_openNormalSubgroup_mem_invariants hA a
    have hca : c • a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype) := Submodule.smul_mem _ c hU
    rw [descFun_apply s hA (c • a) hca, descFun_apply s hA a hU]
    exact (s.ι.app (op U)).hom.map_smul c ⟨a, hU⟩

end Colimit

/-- **`profinite-cohom:colim`, coefficient level.** For a discrete `G`-module `A`
over a profinite group `G`, the cocone `fixedModuleCocone A` exhibits `A` as the
filtered colimit of the fixed-submodule system `U ↦ A^U` over the open normal
`U ⊴ G`; i.e. `A = varinjlim_U A^U` in `ModuleCat k`. -/
-- blueprint.tex profinite-cohom:colim (`A = varinjlim_U A^U`, coefficient level)
noncomputable def isColimitFixedModuleCocone {A : Rep k G} (hA : IsDiscrete A) :
    IsColimit (fixedModuleCocone A) where
  desc s := ModuleCat.ofHom (coconeDesc s hA)
  fac s U := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    let y : invariants (A.ρ.comp ((U.unop : Subgroup G)).subtype) := x
    change descFun s hA (y : A.V) = (s.ι.app U).hom x
    rw [descFun_apply s hA (U := U.unop) (y : A.V) y.property]
    rfl
  uniq s m hm := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => ?_
    change m.hom a = descFun s hA a
    obtain ⟨U, hU⟩ := exists_openNormalSubgroup_mem_invariants hA a
    rw [descFun_apply s hA a hU, ← hm (op U)]
    rfl

/-- Packaged existence form of the colimit identification, matching the
deliverable signature. -/
-- blueprint.tex profinite-cohom:colim (`A = varinjlim_U A^U`, coefficient level)
theorem isColimit_fixedModuleCocone {A : Rep k G} (hA : IsDiscrete A) :
    Nonempty (IsColimit (fixedModuleCocone A)) :=
  ⟨isColimitFixedModuleCocone hA⟩

end ContinuousCohomology
