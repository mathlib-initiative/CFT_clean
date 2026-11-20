/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits

/-!
# Profinite abelianization `Gᵃᵇ = G/‾[G,G]‾`

This module defines, for a topological (in particular profinite) group `G`, the
**profinite abelianization**

  `Gᵃᵇ = G / ‾[G,G]‾`,

the quotient of `G` by the *topological closure* of the algebraic commutator
subgroup `[G,G]`.  This is the object required by the profinite clause of the
blueprint proposition `foundations:H-2-ab`
(`blueprint.tex \label{foundations:H-2-ab}`, trailing remark: "In the profinite
case `Gᵃᵇ = G/‾[G,G]‾` uses the *closure* of the commutator subgroup"), and it
is also the target `G^{ab}` of the profinite reciprocity map `cf:rec`.  It is
therefore placed in a single shared module rather than being reintroduced in
either consumer.

## Reuse

Mathlib already provides the underlying quotient as
`TopologicalAbelianization G := G ⧸ (commutator G).topologicalClosure`, together
with the `Subgroup.Normal` instance `instNormalCommutatorClosure` and the
`CommGroup` instance.  We wrap those and add the API the blueprint needs: the
closedness of `‾[G,G]‾`, the profinite (compact/Hausdorff/totally disconnected)
structure of the quotient, the canonical continuous projection, and the
universal property against Hausdorff abelian topological groups.

## Main definitions

* `ContinuousCohomology.commutatorClosure G` — the subgroup
  `‾[G,G]‾ = (commutator G).topologicalClosure`.
* `ContinuousCohomology.profiniteAbelianization G` — the quotient `G ⧸ ‾[G,G]‾` (defeq to
  `TopologicalAbelianization G`), with notation `Gᵃᵇ` (local).
* `ContinuousCohomology.profiniteAbelianization.mk G` — the canonical continuous
  projection `G →* Gᵃᵇ`.
* `ContinuousCohomology.profiniteAbelianization.lift` — the universal-property lift of a
  continuous hom `G →* A` (`A` Hausdorff abelian) to `Gᵃᵇ →* A`.

## Deferred

The completion of profiniteness (`TotallyDisconnectedSpace (Gᵃᵇ)`) and the
finite-layer limit description `Gᵃᵇ ≅ lim_U (G/U)ᵃᵇ` are stated here and proved
in the follow-up tasks `foundations-14-3-1-1` and `foundations-14-3-1-2`.
-/

@[expose] public section

open scoped commutatorElement
open Subgroup

namespace ContinuousCohomology

/-- **A quotient of a profinite group by a closed normal subgroup is totally
disconnected** (hence again profinite).  If `G` is compact, Hausdorff and totally
disconnected and `N` is a closed normal subgroup, then `G ⧸ N` is totally
disconnected.

Proof: it suffices (`totallyDisconnectedSpace_iff_connectedComponent_one`) to
show `connectedComponent (1 : G ⧸ N) = {1}`.  Given `y ≠ 1` in the connected
component, lift it to `g ∉ N`.  Since `G` is profinite,
`ProfiniteGrp.closedSubgroup_eq_sInf_open` writes `N` as the infimum of the open
subgroups containing it, so there is an open subgroup `M ⊇ N` with `g ∉ M`.  Its
image `M.map (mk' N)` is an *open* subgroup of `G ⧸ N` (the quotient map is open,
`QuotientGroup.isOpenQuotientMap_mk`), hence clopen
(`OpenSubgroup.isClosed_of_isOpen`); a clopen set containing `1` contains the
whole connected component of `1`, so `y` lies in it — contradicting `g ∉ M`
(using `N ≤ M`). -/
-- blueprint.tex foundations:H-2-ab (a compact-group quotient of a profinite group
-- by a closed normal subgroup is again profinite)
theorem totallyDisconnectedSpace_quotient_of_isClosed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    TotallyDisconnectedSpace (G ⧸ N) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine subset_antisymm ?_ (by simpa using mem_connectedComponent (x := (1 : G ⧸ N)))
  intro y hy
  rw [Set.mem_singleton_iff]
  by_contra hy1
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  -- `g ∉ N`, since otherwise `↑g = 1`.
  have hgN : g ∉ N := fun h => hy1 ((QuotientGroup.eq_one_iff g).mpr h)
  -- Write `N` as the infimum of the open subgroups containing it.
  have heq : (N : Subgroup G) = sInf {M : Subgroup G | IsOpen (M : Set G) ∧ N ≤ M} := by
    have := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := G) ⟨N, hN⟩
    simpa using this
  -- Hence some open subgroup `M ⊇ N` avoids `g`.
  rw [heq, Subgroup.mem_sInf] at hgN
  push Not at hgN
  obtain ⟨M, ⟨hMopen, hNM⟩, hgM⟩ := hgN
  -- The image `M.map (mk' N)` is an open, hence clopen, subgroup of `G ⧸ N`.
  set P : Subgroup (G ⧸ N) := M.map (QuotientGroup.mk' N) with hP
  have hPopen : IsOpen (P : Set (G ⧸ N)) := by
    rw [hP, Subgroup.coe_map]
    exact QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ hMopen
  have hPclopen : IsClopen (P : Set (G ⧸ N)) :=
    ⟨P.isClosed_of_isOpen hPopen, hPopen⟩
  -- The connected component of `1` lies in the clopen `P`.
  have hyP : (↑g : G ⧸ N) ∈ P :=
    hPclopen.connectedComponent_subset (one_mem P) hy
  -- But membership in `P = M.map (mk' N)` forces `g ∈ M`, a contradiction.
  rw [hP, Subgroup.mem_map] at hyP
  obtain ⟨x, hxM, hxg⟩ := hyP
  simp only [QuotientGroup.mk'_apply] at hxg
  have hxgN : x⁻¹ * g ∈ N := QuotientGroup.eq.mp hxg
  have : g = x * (x⁻¹ * g) := by group
  exact hgM (this ▸ mul_mem hxM (hNM hxgN))

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The topological closure `‾[G,G]‾` of the algebraic commutator subgroup of a
topological group `G`.  This is the subgroup one divides by to form the profinite
abelianization (`blueprint.tex foundations:H-2-ab`, profinite remark).  Thin
wrapper over Mathlib's `Subgroup.topologicalClosure` applied to `commutator G`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark: closure of the commutator)
@[implicit_reducible]
def commutatorClosure : Subgroup G := (commutator G).topologicalClosure

instance : (commutatorClosure G).Normal :=
  Subgroup.is_normal_topologicalClosure (commutator G)

/-- `‾[G,G]‾` is a closed subgroup. -/
theorem isClosed_commutatorClosure : IsClosed (commutatorClosure G : Set G) :=
  (commutator G).isClosed_topologicalClosure

/-- The algebraic commutator is contained in its closure `‾[G,G]‾`. -/
theorem commutator_le_commutatorClosure : commutator G ≤ commutatorClosure G :=
  (commutator G).le_topologicalClosure

/-- **Profinite abelianization** `Gᵃᵇ = G/‾[G,G]‾` of a topological group `G`
(`blueprint.tex foundations:H-2-ab`, profinite remark).  Defeq to Mathlib's
`TopologicalAbelianization G`; we reuse its `CommGroup`/topological-group
structure and add the profinite API. -/
-- blueprint.tex foundations:H-2-ab (Gᵃᵇ = G/‾[G,G]‾, profinite version)
abbrev profiniteAbelianization : Type _ := G ⧸ commutatorClosure G

@[inherit_doc] scoped notation:max G "ᵃᵇ" => ContinuousCohomology.profiniteAbelianization G

namespace profiniteAbelianization

/-- `Gᵃᵇ` is an abelian group. -/
instance commGroup : CommGroup (Gᵃᵇ) := TopologicalAbelianization.commGroup G

/-- `Gᵃᵇ` is a topological group (quotient topology). -/
instance : IsTopologicalGroup (Gᵃᵇ) := QuotientGroup.instIsTopologicalGroup _

/-- Since `‾[G,G]‾` is closed and normal, `Gᵃᵇ` is Hausdorff (indeed `T3`). -/
instance : T2Space (Gᵃᵇ) :=
  haveI : IsClosed (commutatorClosure G : Set G) := isClosed_commutatorClosure G
  inferInstance

/-- If `G` is compact, so is its profinite abelianization `Gᵃᵇ`. -/
instance [CompactSpace G] : CompactSpace (Gᵃᵇ) := inferInstance

/-- If `G` is profinite (compact, Hausdorff, totally disconnected), then so is
`Gᵃᵇ`: the quotient of a profinite group by a closed normal subgroup is again
totally disconnected, so `Gᵃᵇ` is profinite (`blueprint.tex foundations:H-2-ab`,
profinite remark: `Gᵃᵇ` is again a profinite group). -/
-- blueprint.tex foundations:H-2-ab (Gᵃᵇ is again profinite)
instance [CompactSpace G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (Gᵃᵇ) :=
  totallyDisconnectedSpace_quotient_of_isClosed (commutatorClosure G)
    (isClosed_commutatorClosure G)

/-- The canonical continuous projection `G →* Gᵃᵇ`
(`blueprint.tex foundations:H-2-ab`, profinite remark). -/
-- blueprint.tex foundations:H-2-ab (canonical projection G → Gᵃᵇ)
@[implicit_reducible]
def mk : G →* Gᵃᵇ := QuotientGroup.mk' (commutatorClosure G)

@[simp] theorem mk_apply (g : G) : mk G g = QuotientGroup.mk g := rfl

/-- The canonical projection `G →* Gᵃᵇ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (mk G) := QuotientGroup.continuous_mk

/-- The canonical projection `G →* Gᵃᵇ` is surjective. -/
theorem mk_surjective : Function.Surjective (mk G) := QuotientGroup.mk'_surjective _

section UniversalProperty

variable {G}
variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

omit [IsTopologicalGroup A] in
/-- The closure `‾[G,G]‾` is contained in the kernel of any continuous
homomorphism from `G` to a Hausdorff abelian group `A`.  Indeed the (algebraic)
commutator lies in the kernel because `A` is abelian, and the kernel is closed
because `A` is Hausdorff and `f` is continuous. -/
theorem commutatorClosure_le_ker {f : G →* A} (hf : Continuous f) :
    commutatorClosure G ≤ f.ker := by
  refine (commutator G).topologicalClosure_minimal (Group.Abelianization.commutator_le_ker f) ?_
  have : (f.ker : Set G) = f ⁻¹' {1} := by ext x; simp [MonoidHom.mem_ker]
  rw [this]
  exact isClosed_singleton.preimage hf

/-- **Universal property of `Gᵃᵇ` (existence).**  A continuous homomorphism from
`G` to a Hausdorff abelian topological group `A` factors through the profinite
abelianization `Gᵃᵇ`.  (`blueprint.tex foundations:H-2-ab`, profinite remark:
the profinite abelianization is universal for continuous maps to Hausdorff
abelian groups; this is what turns `H¹(G,ℚ/ℤ) = Hom_cts(G,ℚ/ℤ)` into
`(Gᵃᵇ)^∨`.) -/
-- blueprint.tex foundations:H-2-ab (universal property of the profinite abelianization)
@[implicit_reducible]
def lift (f : G →* A) (hf : Continuous f) : Gᵃᵇ →* A :=
  QuotientGroup.lift (commutatorClosure G) f (commutatorClosure_le_ker hf)

omit [IsTopologicalGroup A] in
@[simp] theorem lift_mk (f : G →* A) (hf : Continuous f) (g : G) :
    lift f hf (mk G g) = f g := rfl

omit [IsTopologicalGroup A] in
@[simp] theorem lift_coe (f : G →* A) (hf : Continuous f) (g : G) :
    lift f hf (QuotientGroup.mk g) = f g := rfl

omit [IsTopologicalGroup A] in
/-- The lift recovers `f` after precomposition with the projection. -/
theorem lift_comp_mk (f : G →* A) (hf : Continuous f) :
    (lift f hf).comp (mk G) = f := by
  ext g; rfl

omit [IsTopologicalGroup A] in
/-- The lift of a continuous homomorphism is continuous. -/
@[continuity, fun_prop]
theorem continuous_lift (f : G →* A) (hf : Continuous f) : Continuous (lift f hf) :=
  (QuotientGroup.isQuotientMap_mk (commutatorClosure G)).continuous_iff.mpr hf

omit [IsTopologicalGroup A] in
/-- **Universal property of `Gᵃᵇ` (uniqueness).**  Any homomorphism out of `Gᵃᵇ`
is determined by its precomposition with the canonical projection; in particular
the lift is the unique factorization. -/
theorem lift_unique {ψ : Gᵃᵇ →* A} {f : G →* A} (hf : Continuous f)
    (h : ψ.comp (mk G) = f) : ψ = lift f hf := by
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := mk_surjective G x
  simpa using DFunLike.congr_fun h g

end UniversalProperty

/-
Finite-layer / limit description of the profinite abelianization
(`blueprint.tex foundations:H-2-ab`, profinite remark; matching `cf:rec`'s
assembly of the finite-layer `(G/U)^{ab}`):

  `Gᵃᵇ ≅ varprojlim_U (G/U)ᵃᵇ`

over the open normal subgroups `U` of `G`, where each `(G/U)ᵃᵇ` is the (finite,
hence closure = itself) abelianization of the finite quotient `G/U`.  Stating
this faithfully requires the cofiltered inverse system of the finite quotients
`G/U` and their abelianizations `(G/U)^{ab}` (Mathlib `Group.Abelianization` on the
finite layers, `OpenNormalSubgroup G` indexing) together with the profinite
inverse-limit packaging.  It is deferred to the follow-up task
`foundations-14-3-1-2`; it is not stubbed here to avoid committing an unfaithful
placeholder object.
-/

section Limit

open CategoryTheory ProfiniteGrp

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The **finite-layer inverse system of abelianizations**
`U ↦ Group.Abelianization (G ⧸ U)` of a profinite group `G`, as a functor from the
poset of open normal subgroups (ordered by inclusion) to `FiniteGrp`.  For an
open normal `U`, the finite quotient `G ⧸ U` has a finite abelianization
`(G/U)ᵃᵇ = Group.Abelianization (G ⧸ U)`; a morphism `U ⟶ K` (i.e. `U ≤ K`) is sent to
the map `(G/U)ᵃᵇ → (G/K)ᵃᵇ` induced by the quotient projection `G/U ↠ G/K`.
This reuses Mathlib's `Group.Abelianization` functoriality (`Group.Abelianization.map`) and
the finite-layer poset `OpenNormalSubgroup G` already used in Part 7
(`FiniteLayers`), matching `cf:rec`'s assembly of the finite-layer
`(G/U)^{ab}`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark: the system `U ↦ (G/U)ᵃᵇ`)
@[implicit_reducible]
def abelianizedFiniteQuotientFunctor : OpenNormalSubgroup G ⥤ FiniteGrp where
  obj U := FiniteGrp.of (Group.Abelianization (G ⧸ U.toSubgroup))
  map {U K} f :=
    FiniteGrp.ofHom (Group.Abelianization.map (QuotientGroup.map _ _ (.id _) (leOfHom f)))
  map_id U := by
    apply ConcreteCategory.ext
    ext x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      induction g using QuotientGroup.induction_on with
      | _ g => rfl
  map_comp {U K L} f g := by
    apply ConcreteCategory.ext
    ext x
    induction x using QuotientGroup.induction_on with
    | _ q =>
      induction q using QuotientGroup.induction_on with
      | _ q => rfl

/-- The finite-layer inverse system of abelianizations viewed in `ProfiniteGrp`
(each finite abelian `(G/U)ᵃᵇ` carries the discrete topology).  This is the
diagram whose projective limit `varprojlim_U (G/U)ᵃᵇ` the blueprint identifies
with `Gᵃᵇ`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark: `varprojlim_U (G/U)ᵃᵇ`)
@[implicit_reducible]
def abelianizedDiagram : OpenNormalSubgroup G ⥤ ProfiniteGrp.{u} :=
  abelianizedFiniteQuotientFunctor G ⋙ forget₂ FiniteGrp ProfiniteGrp

variable [TotallyDisconnectedSpace G]

/-- The continuous homomorphism `G →* (G/U)ᵃᵇ`, `g ↦ [g mod U]` composed with the
canonical map into the abelianization of the finite quotient `G/U`.  This is the
map the finite-layer cone is built from. -/
-- blueprint.tex foundations:H-2-ab (profinite remark: G ↠ G/U ↠ (G/U)ᵃᵇ)
@[implicit_reducible]
def abelianizedProjHom (U : OpenNormalSubgroup G) :
    G →* Group.Abelianization (G ⧸ U.toSubgroup) :=
  (Group.Abelianization.of).comp (QuotientGroup.mk' U.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The open subgroup `U` is contained in the kernel of `G → (G/U)ᵃᵇ`. -/
theorem toOpenSubgroup_le_abelianizedProjHom_ker (U : OpenNormalSubgroup G) :
    U.toOpenSubgroup.toSubgroup ≤ (abelianizedProjHom G U).ker := by
  intro u hu
  have hu1 : QuotientGroup.mk' U.toSubgroup u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
  simp only [MonoidHom.mem_ker, abelianizedProjHom, MonoidHom.comp_apply, hu1, map_one]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The kernel of `G → (G/U)ᵃᵇ` is open (it contains the open subgroup `U`). -/
theorem isOpen_abelianizedProjHom_ker (U : OpenNormalSubgroup G) :
    IsOpen ((abelianizedProjHom G U).ker : Set G) :=
  Subgroup.isOpen_of_openSubgroup _ (U := U.toOpenSubgroup)
    (toOpenSubgroup_le_abelianizedProjHom_ker G U)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
open scoped Pointwise in
/-- Every fiber of `G → (G/U)ᵃᵇ` is open: it is either empty or a left coset of
the open kernel. -/
theorem isOpen_abelianizedProjHom_fiber (U : OpenNormalSubgroup G)
    (y : Group.Abelianization (G ⧸ U.toSubgroup)) :
    IsOpen (abelianizedProjHom G U ⁻¹' {y}) := by
  by_cases h : ∃ a, abelianizedProjHom G U a = y
  · obtain ⟨a, rfl⟩ := h
    -- The fiber over `f a` is the left coset `a • ker f`, which is open.
    have hfib : abelianizedProjHom G U ⁻¹' {abelianizedProjHom G U a}
        = a • ((abelianizedProjHom G U).ker : Set G) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, MonoidHom.mem_ker,
        smul_eq_mul, map_mul, map_inv]
      rw [inv_mul_eq_one, eq_comm]
    rw [hfib]
    exact (isOpen_abelianizedProjHom_ker G U).leftCoset a
  · -- The fiber is empty, hence open.
    have : abelianizedProjHom G U ⁻¹' {y} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
    rw [this]
    exact isOpen_empty

/-- The finite-layer cone component `Gᵃᵇ →* (G/U)ᵃᵇ`, obtained from
`abelianizedProjHom` by the universal property of `Gᵃᵇ = G/‾[G,G]‾`.  The closure
`‾[G,G]‾` lies in the (closed, indeed open) kernel of `G → (G/U)ᵃᵇ`, so the map
factors through `Gᵃᵇ`. -/
-- blueprint.tex foundations:H-2-ab (cone component Gᵃᵇ → (G/U)ᵃᵇ)
@[implicit_reducible]
def abelianizedProj (U : OpenNormalSubgroup G) :
    Gᵃᵇ →* Group.Abelianization (G ⧸ U.toSubgroup) :=
  QuotientGroup.lift (commutatorClosure G) (abelianizedProjHom G U) (by
    refine (commutator G).topologicalClosure_minimal
      (Group.Abelianization.commutator_le_ker _) ?_
    exact (abelianizedProjHom G U).ker.isClosed_of_isOpen (isOpen_abelianizedProjHom_ker G U))

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp] theorem abelianizedProj_mk (U : OpenNormalSubgroup G) (g : G) :
    abelianizedProj G U (mk G g) = Group.Abelianization.of (QuotientGroup.mk' U.toSubgroup g) := rfl

/-- **The finite-layer cone map** `Gᵃᵇ →* varprojlim_U (G/U)ᵃᵇ`, assembling the
components `abelianizedProj U` into the projective limit. -/
-- blueprint.tex foundations:H-2-ab (cone map Gᵃᵇ → varprojlim_U (G/U)ᵃᵇ)
@[implicit_reducible]
def toAbelianizedLimit :
    Gᵃᵇ →* ProfiniteGrp.limit (abelianizedDiagram G) where
  toFun x := ⟨fun U => abelianizedProj G U x, by
    intro U K π
    induction x using QuotientGroup.induction_on with
    | _ g => rfl⟩
  map_one' := Subtype.ext (funext fun U => (abelianizedProj G U).map_one)
  map_mul' a b := Subtype.ext (funext fun U => (abelianizedProj G U).map_mul a b)

omit [TotallyDisconnectedSpace G] in
@[simp] theorem toAbelianizedLimit_val_apply (x : Gᵃᵇ) (U : OpenNormalSubgroup G) :
    (toAbelianizedLimit G x).val U = abelianizedProj G U x := rfl

omit [TotallyDisconnectedSpace G] in
/-- The cone map `Gᵃᵇ → varprojlim_U (G/U)ᵃᵇ` is continuous. -/
-- blueprint.tex foundations:H-2-ab
theorem toAbelianizedLimit_continuous : Continuous (toAbelianizedLimit G) := by
  -- Mirror `ProfiniteGrp.toLimitFun_continuous`: the limit carries the induced
  -- topology from the product, so it suffices to prove each coordinate
  -- `x ↦ abelianizedProj G U x` continuous.
  apply continuous_induced_rng.mpr (continuous_pi _)
  intro U
  -- `mk G` is a quotient map, so continuity of the coordinate reduces to
  -- continuity of its precomposition with `mk G`, which is `abelianizedProjHom G U`.
  rw [(QuotientGroup.isQuotientMap_mk (commutatorClosure G)).continuous_iff]
  -- The precomposition equals `abelianizedProjHom G U` definitionally; it has
  -- open kernel, hence is locally constant (every fiber is open), hence
  -- continuous into the discrete finite target.
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  exact isOpen_abelianizedProjHom_fiber G U y

/-- The cone map `Gᵃᵇ → varprojlim_U (G/U)ᵃᵇ` is injective (cofinality:
`⋂_U U·[G,G] = ‾[G,G]‾`). -/
-- blueprint.tex foundations:H-2-ab
-- Long proof (41 tactic lines at port-source, 31 after the extraction below),
-- PORT_STANDARD rule 7. Is the length necessary? Yes: the
-- argument chains four independent inputs — kernel triviality, profinite separation of
-- `x ≠ 1` by an open normal `Hbar ⊴ Gᵃᵇ`, the pullback `V = Hbar.comap (mk G) ⊴ G` with
-- `commutator G ≤ V`, and the identification of `V`'s layer component with the class of
-- `g` in `Group.Abelianization (G ⧸ V)`. None of them can be merged with another.
-- Is there a general lemma to extract, or a construction to fix? One block was
-- extractable and is now gone: the twelve-line `⁅mk p, mk q⁆ = 1` induction proving
-- `commutator (G ⧸ V) = ⊥` is Mathlib's
-- `Subgroup.Normal.quotient_commutative_iff_commutator_le` plus `commutator_eq_bot`
-- (two lines, one `change` fewer). The remaining steps are each one Mathlib call on a
-- different object, so there is nothing left to factor and no construction is at fault.
-- Is the strategy suboptimal or circular? Not circular (the extracted step is Mathlib's,
-- and nothing here uses injectivity); the strategy is the standard one, and it is the
-- same one Mathlib's `ProfiniteGrp.toLimit_injective` uses for the non-abelianized cone
-- (kernel triviality + separation of `x ≠ 1` by an open normal subgroup).
theorem toAbelianizedLimit_injective : Function.Injective (toAbelianizedLimit G) := by
  -- It suffices to show the kernel of this `MonoidHom` is trivial.
  rw [injective_iff_map_eq_one (toAbelianizedLimit G)]
  intro x hx
  -- The vanishing of every finite-layer component of `x`.
  have hval := congrArg Subtype.val hx
  have hcomp : ∀ U : OpenNormalSubgroup G, abelianizedProj G U x = 1 := by
    intro U
    rw [← toAbelianizedLimit_val_apply, congrFun hval U]
    rfl
  -- Suppose `x ≠ 1`; separate it from `1` inside the profinite group `Gᵃᵇ`.
  by_contra hx1
  obtain ⟨Hbar, hHbar⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Gᵃᵇ)
      (isOpen_compl_singleton)
      (Set.mem_compl_singleton_iff.mpr fun a => hx1 a.symm)
  -- `x ∉ Hbar`.
  have hxHbar : x ∉ Hbar := fun h => (hHbar h) rfl
  -- Pull `Hbar` back to an open normal subgroup `V` of `G` along `mk G : G →* Gᵃᵇ`.
  set V : OpenNormalSubgroup G :=
    { toOpenSubgroup := Hbar.toOpenSubgroup.comap (mk G) (continuous_mk G)
      isNormal' := Hbar.isNormal'.comap (mk G) } with hV
  have : V.toSubgroup.Normal := V.isNormal'
  -- Since `commutatorClosure G = ker (mk G) ≤ V`, in particular `commutator G ≤ V`,
  -- so the quotient `G ⧸ V` is abelian.
  obtain ⟨g, rfl⟩ := mk_surjective G x
  have hcommG : commutator G ≤ V.toSubgroup := by
    refine (commutator_le_commutatorClosure G).trans ?_
    intro y hy
    change mk G y ∈ Hbar.toOpenSubgroup.toSubgroup
    have : mk G y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
    rw [this]; exact one_mem _
  have hcomm : IsMulCommutative (G ⧸ V.toSubgroup) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcommG
  have hbot : _root_.commutator (G ⧸ V.toSubgroup) = ⊥ := commutator_eq_bot _
  -- The `V`-component vanishing forces `g ∈ V`, i.e. `mk G g ∈ Hbar` — contradiction.
  have hgker : Group.Abelianization.of (QuotientGroup.mk' V.toSubgroup g) = 1 := hcomp V
  have hmem : QuotientGroup.mk' V.toSubgroup g ∈ _root_.commutator (G ⧸ V.toSubgroup) := by
    rw [← Group.Abelianization.ker_of]; exact hgker
  rw [hbot, Subgroup.mem_bot] at hmem
  have hgV : g ∈ V.toSubgroup := (QuotientGroup.eq_one_iff g).mp hmem
  exact hxHbar hgV

omit [TotallyDisconnectedSpace G] in
/-- **Density criterion in the finite-layer limit.**  A set `S` of compatible families
in `varprojlim_U (G/U)ᵃᵇ` is dense as soon as every single coordinate is realised
by `S`: for each `m : OpenNormalSubgroup G` and each `y ∈ (G/m)ᵃᵇ` some `s ∈ S` has
`s.val m = y`.  Given a basic product-open neighbourhood cutting out coordinates in a
finite set `J`, take the open normal subgroup `M = ⋂_{j ∈ J} j`, realise the
`M`-coordinate of the target in `S`; the cofiltered compatibility of both families
then forces agreement on every coordinate in `J`.  This is the argument of Mathlib's
`ProfiniteGrp.denseRange_toLimit`, abstracted from the cone. -/
theorem dense_of_forall_exists_val_eq (S : Set (ProfiniteGrp.limit (abelianizedDiagram G)))
    (hS : ∀ (m : OpenNormalSubgroup G) (y : (abelianizedDiagram G).obj m),
      ∃ s ∈ S, s.val m = y) :
    Dense S := by
  apply dense_iff_inter_open.mpr
  rintro U ⟨s, hsO, hsv⟩ ⟨⟨spc, hspc⟩, uDefaultSpec⟩
  simp_rw [← hsv, Set.mem_preimage] at uDefaultSpec
  rcases (isOpen_pi_iff.mp hsO) _ uDefaultSpec with ⟨J, fJ, hJ1, hJ2⟩
  let M := iInf (fun (j : J) => j.val.toOpenSubgroup.toSubgroup)
  have hM : M.Normal := Subgroup.normal_iInf_normal fun j => j.val.isNormal'
  have hMOpen : IsOpen (M : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => i.val.toOpenSubgroup.isOpen'
  let m : OpenNormalSubgroup G := { M with isOpen' := hMOpen }
  obtain ⟨t, htS, hvm⟩ := hS m (spc m)
  refine ⟨t, ?_, htS⟩
  rw [← hsv]
  apply hJ2
  intro a a_in_J
  -- The morphism `m ⟶ a` witnessing `M ≤ a`.
  let M_to_Na : m ⟶ a := (iInf_le (fun (j : J) => j.val.toOpenSubgroup.toSubgroup) ⟨a, a_in_J⟩).hom
  rw [← (t.property M_to_Na), hvm]
  exact Set.mem_of_eq_of_mem (hspc M_to_Na) (hJ1 a a_in_J).2

omit [TotallyDisconnectedSpace G] in
/-- **The finite-layer cone has dense range.**  This mirrors Mathlib's
`ProfiniteGrp.denseRange_toLimit`: by `dense_of_forall_exists_val_eq` it suffices
that every coordinate `abelianizedProj G m` is surjective, which holds because
`abelianizedProjHom G m : G → (G/m)ᵃᵇ` is (a composite of surjections). -/
-- blueprint.tex foundations:H-2-ab (profinite remark: dense range of the cone)
theorem denseRange_toAbelianizedLimit : DenseRange (toAbelianizedLimit G) := by
  refine dense_of_forall_exists_val_eq G _ fun m y => ?_
  induction y using QuotientGroup.induction_on with
  | _ q =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective m.toSubgroup q
    exact ⟨_, ⟨mk G g, rfl⟩, by rw [toAbelianizedLimit_val_apply, abelianizedProj_mk]; rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- The cone map `Gᵃᵇ → varprojlim_U (G/U)ᵃᵇ` is surjective (dense range +
compactness): the range is closed (continuous image of the compact `Gᵃᵇ` in the
Hausdorff limit) and dense, hence everything. -/
-- blueprint.tex foundations:H-2-ab
theorem toAbelianizedLimit_surjective : Function.Surjective (toAbelianizedLimit G) := by
  have hcl : IsClosed (Set.range (toAbelianizedLimit G)) :=
    (toAbelianizedLimit_continuous G).isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hcl,
    Dense.closure_eq (denseRange_toAbelianizedLimit G)]

/-- **Finite-layer limit description of the profinite abelianization**
(`blueprint.tex foundations:H-2-ab`, profinite remark).  For a profinite group
`G` there is a topological group isomorphism

  `Gᵃᵇ ≃ₜ* varprojlim_U (G/U)ᵃᵇ`

between the profinite abelianization and the projective limit of the finite
abelianizations of the quotients `G/U` over the open normal subgroups `U`,
assembled from the finite layers `(G/U)^{ab}` exactly as `cf:rec` requires.

The underlying map is the cone `Gᵃᵇ → (G/U)ᵃᵇ` induced (via the universal
property `lift`) by the projections `G ↠ G/U ↠ (G/U)ᵃᵇ`; its bijectivity is the
substantive cofinality content of the profinite remark and is proved in the
follow-up tasks: `toAbelianizedLimit` is continuous
(`foundations-14-3-1-2-1-1`), injective (`foundations-14-3-1-2-1-2`) and
surjective (`foundations-14-3-1-2-1-3`); the final bundling as a
`ContinuousMulEquiv` into the categorical limit is `foundations-14-3-1-2-1-4`. -/
-- blueprint.tex foundations:H-2-ab (Gᵃᵇ ≅ varprojlim_U (G/U)ᵃᵇ)
noncomputable def continuousMulEquivAbelianizedLimit :
    Gᵃᵇ ≃ₜ* (CategoryTheory.Limits.limit (abelianizedDiagram G) : ProfiniteGrp.{u}) :=
  -- Step 1: bundle the bijective continuous cone map into a topological group
  -- isomorphism onto the *explicit* limit `ProfiniteGrp.limit (abelianizedDiagram G)`,
  -- mirroring `ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor`.
  let e₁ : Gᵃᵇ ≃ₜ* ProfiniteGrp.limit (abelianizedDiagram G) :=
    { Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective _
          ⟨toAbelianizedLimit_injective G, toAbelianizedLimit_surjective G⟩)
        (toAbelianizedLimit_continuous G) with
      map_mul' := (toAbelianizedLimit G).map_mul' }
  -- Step 2: the canonical `ProfiniteGrp`-iso between the explicit limit cone point
  -- and the categorical `Limits.limit`, turned into a `ContinuousMulEquiv` via the
  -- underlying homeomorphism (`CompHausLike.homeoOfIso`) plus multiplicativity of
  -- the iso's hom (cf. `ProfiniteGrp`'s `ReflectsIsomorphisms` instance).
  let iso : ProfiniteGrp.limit (abelianizedDiagram G) ≅
      CategoryTheory.Limits.limit (abelianizedDiagram G) :=
    (Limits.limit.isoLimitCone
      ⟨_, ProfiniteGrp.limitConeIsLimit (abelianizedDiagram G)⟩).symm
  let e₂ : ProfiniteGrp.limit (abelianizedDiagram G) ≃ₜ*
      (CategoryTheory.Limits.limit (abelianizedDiagram G) : ProfiniteGrp.{u}) :=
    { CompHausLike.homeoOfIso ((forget₂ ProfiniteGrp Profinite).mapIso iso) with
      map_mul' := map_mul iso.hom.hom }
  e₁.trans e₂

/-- The underlying map of `continuousMulEquivAbelianizedLimit`: the cone map into the explicit
limit followed by the comparison iso to the categorical limit — the API at the intended unfolding
point of the definition. -/
theorem continuousMulEquivAbelianizedLimit_apply (x : Gᵃᵇ) :
    continuousMulEquivAbelianizedLimit G x =
      (Limits.limit.isoLimitCone
        ⟨_, ProfiniteGrp.limitConeIsLimit (abelianizedDiagram G)⟩).inv
        (toAbelianizedLimit G x) :=
  rfl

end Limit

end profiniteAbelianization

end ContinuousCohomology
