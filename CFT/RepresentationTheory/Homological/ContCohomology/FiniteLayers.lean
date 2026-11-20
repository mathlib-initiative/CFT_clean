/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Part 7: finite-layer infrastructure for profinite cohomology

This module builds the *finite-layer* inverse/direct-system infrastructure that
the profinite-cohomology colimit nodes of the blueprint
(`\label{sec:profinite-cohom}`, in particular `profinite-cohom:colim`) are stated
against. It provides only the **objects and the direct system** — no proofs of
the profinite propositions themselves (those live in the scaffold tasks
`profinite-cohom-1-2/3/4`).

Throughout `G` is a group (profinite where topology is used) and `A : Rep k G` a
`k`-linear representation; the blueprint works with *discrete* `G`-modules `A`.

## Main definitions

* `ContinuousCohomology.IsDiscrete A` — the discreteness condition on a
  representation of a topological group `G`: the stabiliser of every element is
  open (equivalently `A = ⋃_U A^U` over open subgroups `U`).
  -- blueprint.tex sec:profinite-cohom (intro: discrete `G`-modules)

* Mathlib's `Rep.quotientToInvariants A U` — the fixed submodule `A^U` viewed
  as a representation of the finite quotient `G ⧸ U`, for a normal subgroup `U`.
  Used directly; this module used to wrap it and no longer does.

* `ContinuousCohomology.canonicalInf A U n` — the canonical inflation
  `Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G, A)`. Reuse of `groupCohomology.infNatTrans`
  (`\label{foundations:inf}`).

* `ContinuousCohomology.inflationMap A h n` — for `V ≤ U` (both normal) the
  finite-layer inflation `Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G ⧸ V, A^V)`, the transition map of
  the finite-layer direct system over the open-normal poset
  (`OpenNormalSubgroup G`, ordered by reverse inclusion).

The *bundling* of these transition maps into a single
`CategoryTheory.Functor (OpenNormalSubgroup G)ᵒᵖ (ModuleCat k)` together with the
cocone compatibility `inflationMap h n ≫ canonicalInf A V n = canonicalInf A U n`
(pure functoriality bookkeeping = transitivity of inflation) is carried out in
the follow-up task `profinite-cohom-1-1-1`, which the colimit scaffold consumes.

## Reuse

All pieces are thin wrappers over Mathlib: `Rep.quotientToInvariants`
(`Mathlib/RepresentationTheory/Invariants.lean`), `groupCohomology.map` /
`groupCohomology.infNatTrans` (`.../GroupCohomology/Functoriality.lean`) and
`OpenNormalSubgroup` (`Mathlib/Topology/Algebra/OpenSubgroup.lean`).
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology

namespace ContinuousCohomology

universe u

section Discrete

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- A representation `A` of a topological group `G` is **discrete** when the
stabiliser `{g | ρ g a = a}` of every element `a` is open. For profinite `G`
this is equivalent to `A = ⋃_U A^U` over open subgroups `U`. -/
-- blueprint.tex sec:profinite-cohom (intro: discrete `G`-modules)
@[implicit_reducible]
def IsDiscrete (A : Rep k G) : Prop :=
  ∀ a : A, IsOpen {g : G | A.ρ g a = a}

end Discrete

section FixedLayers

variable {k G : Type u} [CommRing k] [Group G]

/-- The canonical inflation `Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G, A)`, the coprojection of the
finite-layer direct system into the cohomology of `G`. Reuse of
`groupCohomology.infNatTrans`. -/
-- blueprint.tex foundations:inf / profinite-cohom:colim (canonical map to `Hⁿ(G,A)`)
noncomputable abbrev canonicalInf (A : Rep k G) (U : Subgroup G) [U.Normal] (n : ℕ) :
    groupCohomology (Rep.quotientToInvariants A U) n ⟶ groupCohomology A n :=
  (groupCohomology.infNatTrans (k := k) U n).app A

variable {A : Rep k G}

/-- Monotonicity of fixed submodules: if `V ≤ U` then `A^U ⊆ A^V`. -/
theorem invariants_comp_subtype_mono {V U : Subgroup G} (h : V ≤ U) :
    invariants (A.ρ.comp U.subtype) ≤ invariants (A.ρ.comp V.subtype) :=
  fun _ hx g => hx ⟨g, h g.property⟩

/-- The `G ⧸ V`-equivariant inclusion `A^U ↪ A^V` (for `V ≤ U` normal), used as
the coefficient morphism of the finite-layer inflation. Its source is the
`G ⧸ V`-representation `A^U` obtained by restriction along the projection
`G ⧸ V ↠ G ⧸ U`. -/
-- blueprint.tex profinite-cohom:colim (inclusions `A^U ↪ A^V`)
-- Transparent wrapper: `Rep.ofHom` of `Submodule.inclusion` on a known submodule inclusion, with
-- the equivariance a `Prop` side goal.  It hides no construction, choice or limit, so it is
-- declared `implicit_reducible`; that clears the `ours` seam in
-- `ContinuousCohomology.ContinuousInfResDiagram.inflationMap_comp_res`
-- (`PORT_STANDARD.md` §3 rule 3, `verdict: tagged` in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def fixedIncl {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    res (QuotientGroup.map (N := V) U (MonoidHom.id G) (by simpa using h))
      (Rep.quotientToInvariants A U) ⟶
      Rep.quotientToInvariants A V :=
  Rep.ofHom ⟨Submodule.inclusion (invariants_comp_subtype_mono h), fun g => by
    refine QuotientGroup.induction_on g fun g => ?_
    ext a
    rfl⟩

section FixedInclAPI

variable (M : Rep k G)

/-- Unfolding API for `fixedIncl`: the
coefficient inclusion `M^U ↪ M^V` is, as a linear map, `Submodule.inclusion`. Consumers use this
`rfl` lemma instead of delta-unfolding the `Rep.ofHom` wrapper. -/
theorem fixedIncl_hom_toLinearMap {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    (fixedIncl (A := M) h).hom.toLinearMap
      = Submodule.inclusion (invariants_comp_subtype_mono h) :=
  rfl

/-- The same unfolding API for `fixedIncl` in the spelling produced by
`groupCohomology.cochainsMap_congr` on a composite, where the inclusion appears under
`(resFunctor _).map` for an arbitrary group hom into `G ⧸ V` (in practice `QuotientGroup.mk' V`
or a further quotient map `G ⧸ W → G ⧸ V`). -/
theorem resFunctor_map_fixedIncl_hom_toLinearMap {H : Type u} [Group H] {V U : Subgroup G}
    [V.Normal] [U.Normal] (h : V ≤ U) (f : H →* G ⧸ V) :
    (((resFunctor f).map (fixedIncl (A := M) h)).hom).toLinearMap
      = Submodule.inclusion (invariants_comp_subtype_mono h) :=
  rfl

end FixedInclAPI

/-- The finite-layer **inflation** `Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G ⧸ V, A^V)` for
`V ≤ U` (both open normal): inflate along `G ⧸ V ↠ G ⧸ U` with the coefficient
inclusion `A^U ↪ A^V`. These are the transition maps of the finite-layer direct
system. -/
-- blueprint.tex profinite-cohom:colim (inflation `Hⁿ(G/U,A^U) → Hⁿ(G/V,A^V)`)
-- `@[implicit_reducible]`: transparent wrapper, a single `groupCohomology.map` application.
@[implicit_reducible]
noncomputable def inflationMap {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) (n : ℕ) :
    groupCohomology (Rep.quotientToInvariants A U) n ⟶
      groupCohomology (Rep.quotientToInvariants A V) n :=
  groupCohomology.map (QuotientGroup.map (N := V) U (MonoidHom.id G) (by simpa using h))
    (fixedIncl h) n

end FixedLayers

section System

variable {k G : Type u} [CommRing k] [Group G] {A : Rep k G}

/-- Group-hom identity underlying transitivity of inflation: the quotient map
`G ⧸ V ↠ G ⧸ U` (for `V ≤ U`) precomposed with `mk' V` equals `mk' U`. -/
-- blueprint.tex profinite-cohom:colim (compatibility of the `G/U ↞ G/V` tower)
theorem quotientMap_comp_mk' {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h)).comp
        (QuotientGroup.mk' V) = QuotientGroup.mk' U := by
  ext g; rfl

/-- **Cocone compatibility** of the finite-layer direct system: inflating from
the `U`-layer to the `V`-layer (`V ≤ U`) and then applying the canonical map to
`Hⁿ(G, A)` recovers the canonical map from the `U`-layer. -/
-- blueprint.tex profinite-cohom:colim (the `canonicalInf` maps form a cocone)
theorem inflationMap_comp_canonicalInf {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (n : ℕ) :
    inflationMap (A := A) h n ≫ canonicalInf A V n = canonicalInf A U n := by
  have hcomp := groupCohomology.map_comp (A := Rep.quotientToInvariants A U)
    (B := Rep.quotientToInvariants A V) (C := A)
    (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h)) (QuotientGroup.mk' V)
    (fixedIncl h) (ofHom (A.ρ.quotientToInvariants_lift V)) n
  rw [inflationMap, canonicalInf, canonicalInf, infNatTrans_app, infNatTrans_app]
  refine hcomp.symm.trans ?_
  exact congrArg (fun c => HomologicalComplex.homologyMap c n) rfl

/-- Transition maps of the finite-layer direct system are functorial: the
identity inflation is the identity map. -/
-- blueprint.tex profinite-cohom:colim (functoriality of the transition maps)
@[simp]
theorem inflationMap_refl {U : Subgroup G} [U.Normal] (n : ℕ) :
    inflationMap (A := A) (le_refl U) n = 𝟙 _ := by
  have hf : QuotientGroup.map U U (MonoidHom.id G) (by simp) = MonoidHom.id (G ⧸ U) := by
    ext g; rfl
  rw [inflationMap]
  refine Eq.trans (groupCohomology.map_congr (f := QuotientGroup.map U U (MonoidHom.id G) (by simp))
    (g := MonoidHom.id (G ⧸ U)) (φ := fixedIncl (le_refl U))
    (ψ := 𝟙 (Rep.quotientToInvariants A U)) hf ?_ n)
    (groupCohomology.map_id (B := Rep.quotientToInvariants A U) n)
  ext x
  rfl

/-- Transition maps of the finite-layer direct system are functorial:
transitivity of inflation for `W ≤ V ≤ U`. -/
-- blueprint.tex profinite-cohom:colim (functoriality of the transition maps)
theorem inflationMap_comp {W V U : Subgroup G} [W.Normal] [V.Normal] [U.Normal]
    (h₁ : V ≤ U) (h₂ : W ≤ V) (n : ℕ) :
    inflationMap (A := A) h₁ n ≫ inflationMap (A := A) h₂ n
      = inflationMap (A := A) (h₂.trans h₁) n := by
  have hf : (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h₁)).comp
      (QuotientGroup.map W V (MonoidHom.id G) (by simpa using h₂))
      = QuotientGroup.map W U (MonoidHom.id G) (by simpa using h₂.trans h₁) := by
    ext g; rfl
  have hcomp := groupCohomology.map_comp (A := Rep.quotientToInvariants A U)
    (B := Rep.quotientToInvariants A V) (C := Rep.quotientToInvariants A W)
    (QuotientGroup.map V U (MonoidHom.id G) (by simpa using h₁))
    (QuotientGroup.map W V (MonoidHom.id G) (by simpa using h₂))
    (fixedIncl h₁) (fixedIncl h₂) n
  rw [inflationMap, inflationMap, inflationMap]
  refine hcomp.symm.trans ?_
  refine groupCohomology.map_congr hf ?_ n
  ext x
  rfl

variable (A) [TopologicalSpace G]

/-- The **finite-layer direct system** as a functor on the poset of open normal
subgroups (ordered by reverse inclusion, i.e. the opposite category), sending
`U` to `Hⁿ(G ⧸ U, A^U)` with the inflation maps as transition morphisms. Its
cocone into `Hⁿ(G, A)` is given by `canonicalInf` (compatibility:
`inflationMap_comp_canonicalInf`). -/
-- blueprint.tex profinite-cohom:colim (the inflation direct system over `U`)
@[implicit_reducible]
noncomputable def finiteLayerSystem (n : ℕ) :
    (OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k where
  obj U := groupCohomology (Rep.quotientToInvariants A (U.unop : Subgroup G)) n
  map {U V} f := inflationMap (A := A)
    (show (V.unop : Subgroup G) ≤ U.unop from fun _ hx => (leOfHom f.unop) hx) n
  map_id _ := inflationMap_refl n
  map_comp _ _ := (inflationMap_comp _ _ n).symm

end System

end ContinuousCohomology
