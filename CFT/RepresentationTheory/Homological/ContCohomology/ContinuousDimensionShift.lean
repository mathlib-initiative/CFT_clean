/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteContinuousMap

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Separation.Connected
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Part 7: the continuous coinduced module and the continuous dimension shift

This module supplies the **faithful definitions** for the *continuous* (profinite)
model of the dimension-shift route, blueprint `\label{foundations:ind}`: for a
profinite group `G` the induced/coinduced module is the CONTINUOUS one
`Ind_G(A) = Map(G, A) = { continuous maps G → A }`, `A` carrying the discrete
topology, with the coinduction action `(σ · x)(τ) = A.ρ σ (x (σ⁻¹ τ))`.

## Main definitions

* `ContinuousCohomology.contInd A : Rep k G` — the continuous coinduced module
  on `C(G, A)` (`ContinuousMap G A`, `A` discrete) with the coinduction action.
  -- blueprint.tex foundations:ind

* `ContinuousCohomology.contShiftUpHom A : A ⟶ contInd A` — the inclusion of
  constant maps `a ↦ (τ ↦ a)`.
  -- blueprint.tex foundations:ind

* `ContinuousCohomology.contShiftUp A : Rep k G := cokernel (contShiftUpHom A)`
  — the continuous dimension shift, mirroring `shiftUp A = cokernel (shiftUpHom A)`
  from `CFT/Foundations/DimensionShift.lean`.

## Reuse

`skeleton.md` tags `foundations:ind` as `reuse` over `Representation.coind`
(`Map_H(G, A)`). Mathlib's `Representation.coind` carries no continuity
constraint, whereas the blueprint's profinite model is built on *continuous*
maps, so we build directly on Mathlib's `ContinuousMap` module structure
(`Mathlib/Topology/ContinuousMap/Algebra.lean`): giving `A` the discrete topology
makes every `A.ρ σ` continuous and turns `C(G, A)` into a `k`-module. The
`G`-action is the coinduction action of the blueprint; continuity of
`τ ↦ A.ρ σ (x (σ⁻¹ τ))` is the composite of the continuous `x`, the continuous
left translation `τ ↦ σ⁻¹ τ` (topological group), and `A.ρ σ` (continuous out of
a discrete space). `Rep k G` is abelian (`Action` of `ModuleCat`), so the
cokernel defining `contShiftUp` exists.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousMap

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section ContInd

/-- The coinduction representation on `C(G, A)`: `(σ · x)(τ) = A.ρ σ (x (σ⁻¹ τ))`,
`A` carrying the discrete topology (blueprint `foundations:ind`). Packaged as a
local `Representation` so that `contInd`, `contShiftUpHom` and the well-definedness
facts all refer to the same action. -/
-- blueprint.tex foundations:ind (coinduction action)
noncomputable def contIndRepr (A : Rep k G)
    [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] : Representation k G C(G, A) where
  toFun σ :=
    { toFun := fun x =>
        ⟨fun τ => A.ρ σ (x (σ⁻¹ * τ)),
          (continuous_of_discreteTopology (f := A.ρ σ)).comp
            (x.continuous.comp (continuous_const.mul continuous_id))⟩
      map_add' := fun x y => by ext τ; simp
      map_smul' := fun c x => by ext τ; simp }
  map_one' := by
    refine LinearMap.ext fun x => ?_
    ext τ
    simp
  map_mul' σ σ' := by
    refine LinearMap.ext fun x => ?_
    ext τ
    change A.ρ (σ * σ') (x ((σ * σ')⁻¹ * τ))
      = A.ρ σ (A.ρ σ' (x (σ'⁻¹ * (σ⁻¹ * τ))))
    rw [map_mul, mul_inv_rev, mul_assoc]
    rfl

/-- Pointwise formula for the coinduction action `contIndRepr`. -/
theorem contIndRepr_apply_apply (A : Rep k G)
    [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] (σ : G) (x : C(G, A)) (τ : G) :
    contIndRepr A σ x τ = A.ρ σ (x (σ⁻¹ * τ)) :=
  rfl

/-- **Continuous coinduced module** `Ind_G(A) = Map(G, A)` (blueprint
`foundations:ind`): for a profinite group `G` and a discrete `G`-module `A`, the
`k`-module `C(G, A)` of continuous maps (`A` discrete) equipped with the
coinduction action `(σ · x)(τ) = A.ρ σ (x (σ⁻¹ τ))`.

`A` is given the discrete topology locally, so every `A.ρ σ` is continuous and
`C(G, A)` inherits its `k`-module structure from Mathlib's `ContinuousMap`
algebra. -/
-- blueprint.tex foundations:ind (Definition, induced/coinduced module)
@[implicit_reducible]
noncomputable def contInd (A : Rep k G) : Rep k G :=
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : IsTopologicalAddGroup A :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  haveI : ContinuousConstSMul k A := ⟨fun _ => continuous_of_discreteTopology⟩
  Rep.of (contIndRepr A)

end ContInd

section ShiftUp

/-- **Inclusion of constants** `A ↪ Ind_G(A)` (blueprint `foundations:ind`),
`a ↦ (τ ↦ a)`: a constant map is continuous. It is a morphism of `G`-modules:
`(σ · const a)(τ) = A.ρ σ ((const a)(σ⁻¹ τ)) = A.ρ σ a = const (A.ρ σ a)(τ)`. -/
-- blueprint.tex foundations:ind (inclusion of constants)
@[implicit_reducible]
noncomputable def contShiftUpHom (A : Rep k G) : A ⟶ contInd A :=
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : IsTopologicalAddGroup A :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  haveI : ContinuousConstSMul k A := ⟨fun _ => continuous_of_discreteTopology⟩
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap A.ρ (contIndRepr A)
    ({ toFun := fun a => (⟨fun _ => a, continuous_const⟩ : C(G, A))
       map_add' := fun a b => by ext τ; simp
       map_smul' := fun c a => by ext τ; simp } : A →ₗ[k] C(G, A))
    (by
      intro σ a
      ext τ
      simp only [ContinuousMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      change A.ρ σ a = A.ρ σ a
      rfl)

/-- **Continuous dimension shift** `A₁ = coker(A ↪ Ind_G(A))` (blueprint
`foundations:ind`), the continuous analogue of `shiftUp A` from
`CFT/Foundations/DimensionShift.lean`. -/
-- blueprint.tex foundations:ind (cokernel of the constant inclusion)
@[implicit_reducible]
noncomputable def contShiftUp (A : Rep k G) : Rep k G := cokernel (contShiftUpHom A)

end ShiftUp

section Discreteness

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The stabiliser `{g | A.ρ g x = x}` of a vector `x` of a representation, as a subgroup of
`G`. Used to show that a set of the form `{g | A.ρ g x = x}` is open by exhibiting an open
subgroup inside it. -/
def repStab (A : Rep k G) (x : A) : Subgroup G where
  carrier := {g : G | A.ρ g x = x}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq] at hg hh ⊢
    rw [map_mul, Module.End.mul_apply, hh, hg]
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq] at hg ⊢
    conv_lhs => rw [← hg]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_repStab {A : Rep k G} {x : A} {g : G} : g ∈ repStab A x ↔ A.ρ g x = x :=
  Iff.rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem coe_repStab (A : Rep k G) (x : A) : (repStab A x : Set G) = {g : G | A.ρ g x = x} :=
  rfl

variable [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Uniform local constancy** (tube lemma): a continuous map from a compact topological group
to a discrete space is invariant under left translation by some open neighbourhood of `1`. -/
theorem exists_isOpen_forall_mul_eq {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (f : C(G, X)) : ∃ u : Set G, IsOpen u ∧ (1 : G) ∈ u ∧ ∀ w ∈ u, ∀ τ, f (w * τ) = f τ := by
  have hn_open : IsOpen {p : G × G | f (p.1 * p.2) = f p.2} := by
    have hc : Continuous fun p : G × G => (f (p.1 * p.2), f p.2) :=
      (f.continuous.comp (continuous_fst.mul continuous_snd)).prodMk
        (f.continuous.comp continuous_snd)
    exact hc.isOpen_preimage {q : X × X | q.1 = q.2} (isOpen_discrete _)
  obtain ⟨u, v, huo, -, h1u, hunivv, hsubn⟩ :=
    generalized_tube_lemma (X := G) (Y := G) (isCompact_singleton (x := (1 : G)))
      isCompact_univ hn_open (by
        rintro ⟨w, τ⟩ ⟨hw, -⟩
        simp only [Set.mem_singleton_iff] at hw
        rw [Set.mem_ofPred_eq, hw, one_mul])
  exact ⟨u, huo, h1u rfl, fun w hw τ => hsubn (Set.mk_mem_prod hw (hunivv (Set.mem_univ τ)))⟩

/-- **Discreteness of the continuous coinduced module** (blueprint `foundations:ind`,
used by step `-2-1-1` deliverable 1): for `G` compact profinite and a discrete
`G`-module `A`, the continuous coinduced module `C(G, A)` is again discrete.

Every `x ∈ C(G, A)` is fixed by an open subgroup: a continuous map from the
compact totally-disconnected `G` to the discrete `A` has finite range and is
*uniformly* locally constant (tube lemma), so some open neighbourhood `V` of `1`
satisfies `x (w * τ) = x τ` for all `w ∈ V`; intersecting `V` with the (finitely
many, each open by `IsDiscrete A`) stabilisers of the values of `x` and shrinking
to an open normal subgroup `N` gives `N ≤ stab x`. A subgroup containing an open
subgroup is open (`Subgroup.isOpen_of_openSubgroup`). -/
-- blueprint.tex foundations:ind (discreteness of the continuous coinduced module)
theorem isDiscrete_contInd {A : Rep k G} (hA : IsDiscrete A) : IsDiscrete (contInd A) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : IsTopologicalAddGroup A :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  have : ContinuousConstSMul k A := ⟨fun _ => continuous_of_discreteTopology⟩
  intro x
  -- Reinterpret `x : ↥(contInd A)` as the continuous map it is (`↥(contInd A)`
  -- is definitionally `C(G, A)`).
  let xc : C(G, A) := x
  -- It suffices to show that the stabiliser subgroup of `x` is open.
  rw [← coe_repStab]
  -- `x` is continuous into the discrete `A`, and uniformly locally constant.
  have hxcont : Continuous (xc : G → A) := xc.continuous
  obtain ⟨u, huo, hV1, hVfix⟩ := exists_isOpen_forall_mul_eq xc
  -- The (finite) range of `x` and the intersection of value-stabilisers.
  have hFfin : (Set.range (xc : G → A)).Finite :=
    (isCompact_range hxcont).finite_of_discrete
  set T : Set G := ⋂ a ∈ Set.range (xc : G → A), {g : G | A.ρ g a = a} with hT
  have hTopen : IsOpen T := hFfin.isOpen_biInter (fun a _ => hA a)
  have hT1 : (1 : G) ∈ T := by
    simp only [hT, Set.mem_iInter, Set.mem_ofPred_eq, map_one, Module.End.one_apply,
      implies_true]
  -- The working neighbourhood `W = u ∩ T` of `1`.
  have hWopen : IsOpen (u ∩ T) := huo.inter hTopen
  have hW1 : (1 : G) ∈ u ∩ T := ⟨hV1, hT1⟩
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen hW1
  refine Subgroup.isOpen_of_openSubgroup (repStab (contInd A) x) (U := N.toOpenSubgroup) ?_
  intro g hg
  -- `g ∈ N ⊆ u ∩ T`, and `N` is a subgroup so `g⁻¹ ∈ N ⊆ u ∩ T` as well.
  have hgW : g ∈ u ∩ T := hN hg
  have hginvW : g⁻¹ ∈ u ∩ T := hN (N.toOpenSubgroup.toSubgroup.inv_mem hg)
  rw [mem_repStab]
  change (contIndRepr A) g xc = xc
  ext τ
  rw [contIndRepr_apply_apply, hVfix g⁻¹ hginvW.1 τ]
  exact Set.mem_iInter₂.1 hgW.2 (xc τ) ⟨τ, rfl⟩

/-- **Discreteness of the continuous dimension shift** (blueprint `foundations:ind`,
used by step `-2-1-1` deliverable 1): the cokernel of the constant inclusion,
`contShiftUp A`, is discrete whenever `A` is. It is a quotient of the discrete
module `contInd A`; picking a preimage `y` of an element `ȳ`, the stabiliser of
`ȳ` contains the (open) stabiliser of `y`, and a subgroup containing an open
subgroup is open. -/
-- blueprint.tex foundations:ind (discreteness of the continuous dimension shift)
theorem isDiscrete_contShiftUp {A : Rep k G} (hA : IsDiscrete A) :
    IsDiscrete (contShiftUp A) := by
  intro z
  set π := cokernel.π (contShiftUpHom A) with hπ
  obtain ⟨y, rfl⟩ := (Rep.epi_iff_surjective π).1 inferInstance z
  -- ascribe the carrier of `contShiftUp A` (not of the bare `cokernel`) so that the
  -- `Module.End` lemmas below match `(contShiftUp A).ρ g` syntactically
  set ybar : (contShiftUp A).V := π.hom y with hybar
  -- The stabiliser of `ybar = π y` contains the (open, `isDiscrete_contInd`) stabiliser of `y`.
  rw [← coe_repStab]
  refine Subgroup.isOpen_mono (H₁ := repStab (contInd A) y) (H₂ := repStab (contShiftUp A) ybar)
    ?_ ((coe_repStab (contInd A) y).symm ▸ isDiscrete_contInd hA y)
  intro g hg
  rw [mem_repStab] at hg ⊢
  change (cokernel (contShiftUpHom A)).ρ g ybar = ybar
  rw [hybar, ← Rep.hom_comm_apply, hg]

end Discreteness

section ShortExact

/-- The continuous inclusion of constants `A ↪ Ind_G(A)` is a monomorphism: on
underlying `k`-modules it is `a ↦ (τ ↦ a)`, which is injective because `G` is
inhabited (evaluate a constant map at `1`). Mirrors `mono_shiftUpHom` in
`CFT/Foundations/DimensionShift.lean`. -/
-- blueprint.tex foundations:ind (inclusion of constants is mono)
lemma mono_contShiftUpHom (A : Rep k G) : Mono (contShiftUpHom A) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  rw [Rep.mono_iff_injective]
  intro a b h
  exact ContinuousMap.congr_fun (f := (contShiftUpHom A).hom a)
    (g := (contShiftUpHom A).hom b) h (1 : G)

/-- The defining short exact sequence `0 → A → Ind_G(A) → A₁ → 0` of `G`-modules
for the continuous dimension shift, realised as the cokernel sequence of the
continuous inclusion of constants (`contShiftUp A` is `cokernel (contShiftUpHom A)`
by definition). Mirrors `shiftUpShortComplex`. -/
-- blueprint.tex foundations:ind (defining short exact sequence)
@[implicit_reducible]
noncomputable def contShiftUpShortComplex (A : Rep k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk (contShiftUpHom A) (cokernel.π (contShiftUpHom A))
    (cokernel.condition _)

/-- The sequence `0 → A → Ind_G(A) → A₁ → 0` is short exact: exactness is the
cokernel-sequence exactness, `mono_f` is `mono_contShiftUpHom`, and `epi_g` is
the built-in epi of the cokernel projection. Mirrors
`shiftUpShortComplex_shortExact`. -/
-- blueprint.tex foundations:ind (defining short exact sequence)
lemma contShiftUpShortComplex_shortExact (A : Rep k G) :
    (contShiftUpShortComplex A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := mono_contShiftUpHom A
  epi_g := by dsimp [contShiftUpShortComplex]; infer_instance

end ShortExact

end ContinuousCohomology
