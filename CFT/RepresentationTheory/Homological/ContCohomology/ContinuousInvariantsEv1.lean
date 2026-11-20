/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteContinuousMap

public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Smoothness of the induced module and the evaluation-at-1 isomorphism

Prerequisite analytic core for the surjectivity of the continuous-cochain map on a
short exact sequence of discrete modules over a **compact** group `H` (the sole
non-formal point of `forgottenContCochain_epi` in
`CFT/ProfiniteCohomology/ContinuousCochainShortExact.lean`, blueprint
`foundations:les`).

Working with Mathlib's continuous-cohomology building blocks on `TopRep k H`
(`TopRep.coind₁`, `TopRep.coind₁Functor`, `TopRep.invariantsFunctor`, the resolution tower
`TopRep.resolutionX` and its functoriality `ContinuousCohomology.resolutionMap`), this module
supplies:

* `AllSmooth N` — the `TopRep`-level analogue of `FiniteLayers.IsDiscrete`: every
  vector of `N` has *open* stabiliser (smooth action).
* `allSmooth_discreteModel_iff` — `discreteModel A` is `AllSmooth` iff
  `IsDiscrete A` (essentially definitional).
* `allSmooth_Iobj` — for `N` with **discrete underlying space**, `coind₁ N` is again
  `AllSmooth`.  The `TopRep` analogue of
  `ContinuousDimensionShift.isDiscrete_contInd` (tube-lemma / open-stabiliser
  argument).  Combined with the fact that `C(H, discrete)` is discrete for
  compact `H` (`ContinuousMap.discreteTopology_continuousMap`) this iterates to
  `allSmooth_multiIndFunctor`.
* `ev1` — the evaluation-at-1 isomorphism
  `(invariantsFunctor k H).obj (coind₁ N) ≃ₗ[k] N.V` for `AllSmooth N`.
* `invariants_map_I_surjective` — the payoff: `invariantsFunctor ∘ coind₁Functor` sends a
  morphism with surjective underlying map (from an `AllSmooth` source) to a surjective map
  on invariants.

## Reshaped statements

At `port-source` this module was stated on `Action (TopModuleCat k) H` with
`ContinuousCohomology.{Iobj, I, invariants, MultiInd.functor}`, retired by Mathlib #41144.
Following `tasks/sources/CONTCOHOM_TOPREP.md` §2: `Action (TopModuleCat k) H` is `TopRep k H`,
`Iobj N` is `TopRep.coind₁ N`, `I k H` is `TopRep.coind₁Functor k H`, `invariants k H` is
`TopRep.invariantsFunctor k H`, `(MultiInd.functor k H i).obj N` is `TopRep.resolutionX N i`
and `(MultiInd.functor k H i).map φ` is `ContinuousCohomology.resolutionMap
(ContinuousMonoidHom.id H) φ i`. Declaration names are those of `port-source`.

## Faithfulness

`AllSmooth` is genuinely required.  An `H`-invariant continuous cochain
`w ∈ (coind₁ N).ρ.invariants` is forced by `ContRepresentation.coind₁_apply_apply` to be the
orbit map `x ↦ N.ρ x (w 1)` of its value at `1`; continuity of that orbit map is exactly
the open-stabiliser (smooth) condition on `w 1`.  Without smoothness the invariants
no longer recover the base and the surjectivity (hence `forgottenContCochain_epi`)
is false — see the counterexample in the docstring of `forgottenContCochain_epi`.

-- blueprint.tex foundations:les (analytic core of the continuous-cochain LES)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology ContinuousMap TopRep

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k]
variable {H : Type u} [Group H]

section Stabilizer

/-- The action is a left action on underlying vectors: `ρ (a * b) x = ρ a (ρ b x)`. -/
theorem rho_mul_apply (M : TopRep k H) (a b : H) (x : M.V) :
    M.ρ (a * b) x = M.ρ a (M.ρ b x) := by
  rw [map_mul, mul_apply_eq_comp]

theorem rho_one_apply (M : TopRep k H) (x : M.V) :
    M.ρ 1 x = x := by
  rw [map_one, one_apply_eq_self]

/-- The stabiliser subgroup `{g | ρ g x = x}` of a vector `x` of an object
`M : TopRep k H`.  Packaged as a `Subgroup H` so that openness can
be established from a neighbourhood of `1` (`Subgroup.isOpen_of_mem_nhds`). -/
def actionStabilizer (M : TopRep k H) (x : M.V) : Subgroup H where
  carrier := {g : H | M.ρ g x = x}
  one_mem' := rho_one_apply M x
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq] at hg hh ⊢
    rw [rho_mul_apply, hh, hg]
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq] at hg ⊢
    conv_lhs => rw [← hg]
    rw [← rho_mul_apply, inv_mul_cancel, rho_one_apply]

@[simp]
theorem mem_actionStabilizer {M : TopRep k H} {x : M.V} {g : H} :
    g ∈ actionStabilizer M x ↔ M.ρ g x = x := Iff.rfl

end Stabilizer

variable [TopologicalSpace H]

/-- **Smoothness predicate for a `TopRep k H`** (`TopRep`-level analogue of
`FiniteLayers.IsDiscrete`): the stabiliser of every vector is open.

`@[implicit_reducible]`: a transparent predicate (a `∀` of `IsOpen` of a stabiliser set), like
`IsDiscrete`; consumers apply `hN x` directly without a transparency seam. -/
-- blueprint.tex sec:profinite-cohom (discrete/smooth `G`-modules), TopRep form
@[implicit_reducible]
def AllSmooth (N : TopRep k H) : Prop :=
  ∀ x : N.V, IsOpen {g : H | N.ρ g x = x}

theorem allSmooth_iff_isOpen_stabilizer {N : TopRep k H} :
    AllSmooth N ↔ ∀ x : N.V, IsOpen (actionStabilizer N x : Set H) := Iff.rfl

/-- **Deliverable 2.** The topological model `discreteModel A` of a representation
is `AllSmooth` exactly when `A` is a discrete `H`-module (`IsDiscrete A`): the
underlying map of `(discreteModel A).ρ g` is `A.ρ g`, so the two stabiliser
conditions coincide. -/
-- blueprint.tex sec:profinite-cohom (discrete `G`-module ↔ smooth topological model)
theorem allSmooth_discreteModel_iff [DiscreteTopology k] (A : Rep k H) :
    AllSmooth (discreteModelFunctor.obj A) ↔ IsDiscrete A := Iff.rfl

variable [IsTopologicalGroup H]

section Compact

variable [CompactSpace H]

/-- **Uniform local constancy.** A continuous map `w` from the compact group `H` to a
discrete space is invariant under left translation by every element of some open
neighbourhood `u` of `1`: `{p | w (p.1 * p.2) = w p.2}` is an open set containing the
compact slice `{1} × H`, so it contains a tube `u × H` (`generalized_tube_lemma`). -/
theorem exists_isOpen_one_mem_forall_mul_eq {V : Type*} [TopologicalSpace V]
    [DiscreteTopology V] (w : C(H, V)) :
    ∃ u : Set H, IsOpen u ∧ (1 : H) ∈ u ∧ ∀ g ∈ u, ∀ τ, w (g * τ) = w τ := by
  have hn_open : IsOpen {p : H × H | w (p.1 * p.2) = w p.2} := by
    have hc : Continuous fun p : H × H => (w (p.1 * p.2), w p.2) :=
      (w.continuous.comp (continuous_fst.mul continuous_snd)).prodMk
        (w.continuous.comp continuous_snd)
    exact hc.isOpen_preimage {q : V × V | q.1 = q.2} (isOpen_discrete _)
  obtain ⟨u, v, huo, _hvo, h1u, hunivv, hsubn⟩ :=
    generalized_tube_lemma (X := H) (Y := H) (isCompact_singleton (x := (1 : H)))
      isCompact_univ hn_open (by
        rintro ⟨g, τ⟩ ⟨hg, -⟩
        simp only [Set.mem_singleton_iff] at hg
        rw [Set.mem_ofPred_eq, hg, one_mul])
  exact ⟨u, huo, h1u rfl, fun g hg τ => hsubn (Set.mk_mem_prod hg (hunivv (Set.mem_univ τ)))⟩

/-- **Deliverable 3.** `coind₁ N` is `AllSmooth` whenever `N` is `AllSmooth` and its
underlying space is discrete.  This is the `TopRep` analogue of
`ContinuousDimensionShift.isDiscrete_contInd`: the same tube-lemma / open-stabiliser
argument.  A continuous `w : C(H, N.V)` from the compact `H` into the discrete `N.V`
has finite range and is uniformly locally constant, so an open neighbourhood of `1`
fixing `w` is obtained by intersecting the (uniform local constancy) tube with the
finitely many (open, by `AllSmooth N`) value-stabilisers; a subgroup containing an
open neighbourhood of `1` is open (`Subgroup.isOpen_of_mem_nhds`).

`DiscreteTopology N.V` is genuinely required: `AllSmooth N` alone does not imply
`AllSmooth (coind₁ N)` (e.g. `N.V = ℝ` with trivial action is `AllSmooth`, but the
left-regular representation on `C(H, ℝ)` has non-open stabilisers). -/
-- blueprint.tex foundations:les (smoothness of the induced module; cf. isDiscrete_contInd)
theorem allSmooth_Iobj {N : TopRep k H} [DiscreteTopology N.V]
    (hN : AllSmooth N) : AllSmooth (coind₁ N) := by
  intro w
  -- Reinterpret `w : (coind₁ N).V` as the continuous map it is.
  let wc : C(H, N.V) := w
  -- It suffices to show the stabiliser subgroup of `w` is a neighbourhood of `1`.
  suffices hnhd : (actionStabilizer (coind₁ N) w : Set H) ∈ nhds (1 : H) from
    Subgroup.isOpen_of_mem_nhds _ hnhd
  -- Uniform local constancy: `wc (g * τ) = wc τ` for `g` in an open `u ∋ 1`.
  obtain ⟨u, huo, hu1, hufix⟩ := exists_isOpen_one_mem_forall_mul_eq wc
  -- The (finite) range of `wc` and the (open) intersection `T` of its value-stabilisers.
  have hFfin : (Set.range (wc : H → N.V)).Finite :=
    (isCompact_range wc.continuous).finite_of_discrete
  set T : Set H := ⋂ a ∈ Set.range (wc : H → N.V), {g : H | N.ρ g a = a} with hT
  have hTopen : IsOpen T := hFfin.isOpen_biInter (fun a _ => hN a)
  have hT1 : (1 : H) ∈ T := Set.mem_iInter₂.2 fun a _ => rho_one_apply N a
  -- Every `g` with `g⁻¹ ∈ u` and `g ∈ T` fixes `w`.
  have hWsub : (fun g : H => g⁻¹) ⁻¹' u ∩ T ⊆ (actionStabilizer (coind₁ N) w : Set H) := by
    rintro g ⟨hginvu, hgT⟩
    rw [SetLike.mem_coe, mem_actionStabilizer]
    refine ContinuousMap.ext fun τ => ?_
    rw [ContRepresentation.coind₁_apply_apply]
    -- `w (g⁻¹ * τ) = w τ` by uniform local constancy at `g⁻¹ ∈ u`.
    have h1 : wc (g⁻¹ * τ) = wc τ := hufix g⁻¹ hginvu τ
    -- `N.ρ g (wc τ) = wc τ` because `g ∈ T` fixes each value of `wc`.
    have h2 : N.ρ g (wc τ) = wc τ := (Set.mem_iInter₂.1 hgT) (wc τ) ⟨τ, rfl⟩
    exact (congrArg (N.ρ g) h1).trans h2
  refine Filter.mem_of_superset
    (((continuous_inv.isOpen_preimage _ huo).inter hTopen).mem_nhds ⟨?_, hT1⟩) hWsub
  simpa using hu1

/-- For compact `H`, the underlying space of `coind₁ N` (namely `C(H, N.V)` with the
compact-open topology) is discrete whenever `N.V` is
(`ContinuousMap.discreteTopology_continuousMap`). -/
instance discreteTopology_Iobj_V (N : TopRep k H) [DiscreteTopology N.V] :
    DiscreteTopology ((coind₁ N).V) :=
  inferInstanceAs (DiscreteTopology C(H, N.V))

/-- **Deliverable 3 (iterated).** Every iterated continuous-induction layer
`resolutionX N i` of an `AllSmooth`, discrete-space object `N` is
again `AllSmooth` (and has discrete underlying space).  Proved by induction on `i`
using `allSmooth_Iobj` and `discreteTopology_Iobj_V` at each step. -/
-- blueprint.tex foundations:les (smoothness propagates through the cochain complex)
theorem allSmooth_and_discrete_multiIndFunctor {N : TopRep k H}
    [DiscreteTopology N.V] (hN : AllSmooth N) :
    ∀ i, AllSmooth (resolutionX N i) ∧ DiscreteTopology (resolutionX N i).V
  | 0 => ⟨hN, inferInstanceAs (DiscreteTopology N.V)⟩
  | (i + 1) => by
    obtain ⟨hi, hdi⟩ := allSmooth_and_discrete_multiIndFunctor hN i
    have : DiscreteTopology (resolutionX N i).V := hdi
    exact ⟨allSmooth_Iobj hi, discreteTopology_Iobj_V (resolutionX N i)⟩

/-- Smoothness propagates through every continuous-induction layer. -/
theorem allSmooth_multiIndFunctor {N : TopRep k H} [DiscreteTopology N.V]
    (hN : AllSmooth N) (i : ℕ) : AllSmooth (resolutionX N i) :=
  (allSmooth_and_discrete_multiIndFunctor hN i).1

/-- For compact `H`, every iterated continuous-induction layer of a discrete-space
object `N` again has discrete underlying space, by induction on `i` via
`discreteTopology_Iobj_V`.  (Unlike `allSmooth_and_discrete_multiIndFunctor` this needs
**no** smoothness hypothesis on `N` — discreteness of the underlying spaces is purely
topological and holds even when the action is not smooth.) -/
theorem discreteTopology_multiIndFunctor_obj (N : TopRep k H)
    [DiscreteTopology N.V] : ∀ i, DiscreteTopology (resolutionX N i).V
  | 0 => inferInstanceAs (DiscreteTopology N.V)
  | (i + 1) => by
    have := discreteTopology_multiIndFunctor_obj N i
    exact discreteTopology_Iobj_V (resolutionX N i)

/-- **Iterated continuous-induction preserves underlying surjectivity.**  If `φ : M ⟶ N`
is surjective on underlying vectors and the *target* `N` has discrete underlying space,
then the underlying map of `resolutionMap (ContinuousMonoidHom.id H) φ i` is again
surjective, for every `i`.

This is the homogeneous `C(H, -)` analogue of the inhomogeneous lift
`ContinuousCochain.contCochainPost_surjective`, and the second analytic-core input for
discharging `forgottenContCochain_epi` (blueprint `foundations:les`).

Proof by induction on `i`.  For `i = 0` the map is `φ` itself (`resolutionMap_zero`).  For
`i + 1` it is `coind₁ResMap` of `ψ := resolutionMap (ContinuousMonoidHom.id H) φ i`
(`resolutionMap_succ`), i.e. post-composition with `ψ`.  By the induction hypothesis `ψ` is
surjective; the target layer `resolutionX N i` has discrete underlying space
(`discreteTopology_multiIndFunctor_obj`), so any target `g : C(H, (resolutionX N i).V)` is
*locally constant*.  Composing `g` with a set-theoretic section of the (surjective) `ψ`
therefore stays locally constant, hence continuous, and post-composes back to `g`.

`DiscreteTopology N.V` is a genuine, mathematically-required hypothesis: without it a
continuous target `g` need not be locally constant and admits no continuous lift (continuous
selections through the surjection `ψ` fail in general).  In the parent both modules are
`discreteModel` objects, whose underlying spaces always carry the discrete topology, so it
is supplied automatically.  The requested `_hM : AllSmooth M` is kept for API compatibility
with the parent glue (it is not needed for this purely topological lift). -/
-- blueprint.tex foundations:les (surjectivity of the continuous-cochain map, homogeneous form)
theorem surjective_multiIndFunctor_map (i : ℕ)
    {M N : TopRep k H} [DiscreteTopology N.V]
    (φ : M ⟶ N) (_hM : AllSmooth M)
    (hφ : Function.Surjective ⇑φ.hom) :
    Function.Surjective ⇑(resolutionMap (ContinuousMonoidHom.id H) φ i).hom := by
  induction i with
  | zero =>
    rw [resolutionMap_zero (ContinuousMonoidHom.id H) φ]
    exact hφ
  | succ i ih =>
    -- The target layer has discrete underlying space, so every target cochain is
    -- locally constant.
    have : DiscreteTopology (resolutionX N i).V := discreteTopology_multiIndFunctor_obj N i
    rw [resolutionMap_succ (ContinuousMonoidHom.id H) φ i, hom_ofHom]
    intro g
    -- Reinterpret the target module element as the continuous map it is.
    let gc : C(H, (resolutionX N i).V) := g
    -- `gc` is locally constant (discrete target), hence so is the set-section composite.
    have hgc_lc : IsLocallyConstant (gc : H → (resolutionX N i).V) :=
      (IsLocallyConstant.iff_continuous _).2 gc.continuous
    have hcont : Continuous (fun x => Function.surjInv ih (gc x)) :=
      (hgc_lc.comp (Function.surjInv ih)).continuous
    refine ⟨(⟨fun x => Function.surjInv ih (gc x), hcont⟩ : C(H, (resolutionX M i).V)), ?_⟩
    refine ContinuousMap.ext fun x => ?_
    rw [ContRepresentation.coind₁ResMap_apply, ContinuousMonoidHom.coe_id, id_eq]
    exact Function.surjInv_eq ih (gc x)

end Compact

section Ev1

/-- **The orbit map** `x ↦ ρ(x) m` of a smooth vector `m`, as a continuous map
`C(H, N.V)`.  Continuity is local constancy: the stabiliser of `m` is open
(`AllSmooth N`), so the orbit map is constant on left cosets of the stabiliser. -/
-- blueprint.tex foundations:les (orbit map of a smooth vector)
noncomputable def orbitMap {N : TopRep k H} (hN : AllSmooth N) (m : N.V) :
    C(H, N.V) :=
  ⟨fun x => N.ρ x m, by
    refine IsLocallyConstant.continuous ?_
    rw [IsLocallyConstant.iff_exists_open]
    intro x₀
    refine ⟨(fun x => x₀⁻¹ * x) ⁻¹' {g : H | N.ρ g m = m}, ?_, ?_, ?_⟩
    · exact (continuous_const.mul continuous_id).isOpen_preimage _ (hN m)
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, inv_mul_cancel, rho_one_apply]
    · intro x' hx'
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx'
      rw [show x' = x₀ * (x₀⁻¹ * x') by group, rho_mul_apply, hx']⟩

@[simp]
theorem orbitMap_apply {N : TopRep k H} (hN : AllSmooth N) (m : N.V) (x : H) :
    orbitMap hN m x = N.ρ x m := rfl

/-- Underlying continuous map `C(H, N.V)` of an invariant cochain
`w ∈ (invariantsFunctor k H).obj (coind₁ N)` (the carrier is the submodule
`(coind₁ N).ρ.invariants` of `(coind₁ N).V = C(H, N.V)`).

`@[implicit_reducible]`: a transparent wrapper — the subtype projection `w.1`, so
`cochainFn w τ` and `w.1 τ` agree without a transparency seam. -/
@[implicit_reducible]
def cochainFn {N : TopRep k H}
    (w : ((invariantsFunctor k H).obj (coind₁ N))) : C(H, N.V) := w.val

/-- An `H`-invariant continuous cochain `w ∈ (invariantsFunctor k H).obj (coind₁ N)` is
forced to be the orbit map of its value at `1`: `w τ = ρ(τ) (w 1)` (blueprint
`foundations:les`). -/
theorem invariants_Iobj_apply {N : TopRep k H}
    (w : ((invariantsFunctor k H).obj (coind₁ N))) (τ : H) :
    cochainFn w τ = N.ρ τ (cochainFn w 1) := by
  have h2 := congr($((ContRepresentation.mem_invariants _).1 w.property τ) τ)
  rw [ContRepresentation.coind₁_apply_apply, inv_mul_cancel] at h2
  exact h2.symm

/-- **Deliverable 4: evaluation-at-1 isomorphism.**  For `AllSmooth N`, evaluating an
`H`-invariant continuous cochain at `1` gives a `k`-linear isomorphism
`(invariantsFunctor k H).obj (coind₁ N) ≃ₗ[k] N.V`.  The inverse sends `m` to its orbit
map `x ↦ ρ(x) m` (continuous because `m` is smooth); it lands in the invariants
because every invariant cochain is forced to be such an orbit map
(`invariants_Iobj_apply`). -/
-- blueprint.tex foundations:les (the identification `(Ind M)^H ≅ M` for smooth `M`)
noncomputable def ev1 {N : TopRep k H} (hN : AllSmooth N) :
    ((invariantsFunctor k H).obj (coind₁ N)) ≃ₗ[k] N.V where
  toFun w := cochainFn w 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨orbitMap hN m, by
      intro g
      refine ContinuousMap.ext fun τ => ?_
      rw [ContRepresentation.coind₁_apply_apply, orbitMap_apply, orbitMap_apply,
        ← rho_mul_apply, show g * (g⁻¹ * τ) = τ by group]⟩
  left_inv w := by
      refine Subtype.ext ?_
      refine ContinuousMap.ext fun τ => ?_
      rw [orbitMap_apply]
      exact (invariants_Iobj_apply w τ).symm
  right_inv m := (orbitMap_apply hN m 1).trans (rho_one_apply N m)

@[simp]
theorem ev1_apply {N : TopRep k H} (hN : AllSmooth N)
    (w : ((invariantsFunctor k H).obj (coind₁ N))) :
    ev1 hN w = cochainFn w 1 := rfl

/-- Two invariant cochains agree as soon as their values at `1` agree: both are
forced to be the orbit map of that value (`invariants_Iobj_apply`).  (No smoothness
is needed here — this is just the forced-orbit-map identity.) -/
theorem invariants_ext {N : TopRep k H}
    (w w' : ((invariantsFunctor k H).obj (coind₁ N))) (h : cochainFn w 1 = cochainFn w' 1) :
    w = w' := by
  refine Subtype.ext (ContinuousMap.ext fun τ => ?_)
  have hw := invariants_Iobj_apply w τ
  have hw' := invariants_Iobj_apply w' τ
  rw [← h] at hw'
  exact hw.trans hw'.symm

/-- `invariantsFunctor ∘ coind₁Functor` reads off the value at `1`: `ev1`-naturality
(essentially `rfl`).  The map `(coind₁Functor k H).map φ` post-composes by `φ`, so
evaluating the image at `1` gives `φ` applied to the value at `1`. -/
theorem cochainFn_invariants_map {M N : TopRep k H} (φ : M ⟶ N)
    (w : ((invariantsFunctor k H).obj (coind₁ M))) :
    cochainFn (((invariantsFunctor k H).map ((coind₁Functor k H).map φ)).hom w) 1
      = φ.hom (cochainFn w 1) := rfl

/-- **Deliverable 5: invariants-map surjectivity.**  If `M` is `AllSmooth` and
`φ : M ⟶ N` is surjective on underlying vectors, then the induced map on invariants
of the induced modules, `(invariantsFunctor k H).map ((coind₁Functor k H).map φ)`, is
surjective.

Via `ev1` (which reads off the value at `1`) the invariants map is identified with
`φ` on the bases: a target invariant cochain `y` is determined by `y 1`, which lifts
through `φ`; the orbit map of a lift is an invariant source cochain
(`ev1_M.symm`, needing `AllSmooth M`) mapping onto `y`. -/
-- blueprint.tex foundations:les (surjectivity of the continuous-cochain map on invariants)
theorem invariants_map_I_surjective {M N : TopRep k H}
    (φ : M ⟶ N) (hM : AllSmooth M)
    (hφ : Function.Surjective ⇑φ.hom) :
    Function.Surjective ⇑((invariantsFunctor k H).map ((coind₁Functor k H).map φ)).hom := by
  intro y
  obtain ⟨m, hm⟩ := hφ (cochainFn y 1)
  refine ⟨(ev1 hM).symm m, invariants_ext _ _ ?_⟩
  rw [cochainFn_invariants_map, ← ev1_apply hM, LinearEquiv.apply_symm_apply, hm]

end Ev1

end ContinuousCohomology
