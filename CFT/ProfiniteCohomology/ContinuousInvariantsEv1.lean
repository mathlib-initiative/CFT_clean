/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.FiniteGroupCohomology
import CFT.ProfiniteCohomology.DiscreteContinuousMap
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Smoothness of the induced module and the evaluation-at-1 isomorphism

Prerequisite analytic core for the surjectivity of the continuous-cochain map on a
short exact sequence of discrete modules over a **compact** group `H` (the sole
non-formal point of `forgottenContCochain_epi` in
`CFT/ProfiniteCohomology/ContinuousCochainShortExact.lean`, blueprint
`foundations:les`).

Working with Mathlib's continuous-cohomology building blocks
(`ContinuousCohomology.I`, `Iobj`, `invariants`, `MultiInd.functor`) on
`Action (TopModuleCat k) H`, this module supplies:

* `AllSmooth N` — the Action-level analogue of `FiniteLayers.IsDiscrete`: every
  vector of `N` has *open* stabiliser (smooth action).
* `allSmooth_discreteModel_iff` — `discreteModel A` is `AllSmooth` iff
  `IsDiscrete A` (essentially definitional).
* `allSmooth_Iobj` — for `N` with **discrete underlying space**, `Iobj N` is again
  `AllSmooth`.  The Action-object analogue of
  `ContinuousDimensionShift.isDiscrete_contInd` (tube-lemma / open-stabiliser
  argument).  Combined with the fact that `C(H, discrete)` is discrete for
  compact `H` (`ContinuousMap.discreteTopology_continuousMap`) this iterates to
  `allSmooth_multiIndFunctor`.
* `ev1` — the evaluation-at-1 isomorphism
  `(invariants k H).obj ((I k H).obj N) ≅ₗ[k] N.V` for `AllSmooth N`.
* `invariants_map_I_surjective` — the payoff: `invariants ∘ I` sends a morphism
  with surjective underlying map (from an `AllSmooth` source) to a surjective map
  on invariants.

## Faithfulness

`AllSmooth` is genuinely required.  An `H`-invariant continuous cochain
`w ∈ invariants (Iobj N)` is forced by `Iobj_ρ_apply` to be the orbit map
`x ↦ (N.ρ x) (w 1)` of its value at `1`; continuity of that orbit map is exactly
the open-stabiliser (smooth) condition on `w 1`.  Without smoothness the invariants
no longer recover the base and the surjectivity (hence `forgottenContCochain_epi`)
is false — see the counterexample in the docstring of `forgottenContCochain_epi`.

-- blueprint.tex foundations:les (analytic core of the continuous-cochain LES)
-/

open CategoryTheory CategoryTheory.Limits ContinuousCohomology ContinuousMap

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

section Stabilizer

/-- The stabiliser subgroup `{g | ρ g x = x}` of a vector `x` of an object
`M : Action (TopModuleCat k) H`.  Packaged as a `Subgroup H` so that openness can
be established from a neighbourhood of `1` (`Subgroup.isOpen_of_mem_nhds`). -/
def actionStabilizer (M : Action (TopModuleCat k) H) (x : M.V) : Subgroup H where
  carrier := {g : H | (M.ρ g).hom x = x}
  one_mem' := by
    change (M.ρ 1).hom x = x
    rw [Action.ρ_one]; rfl
  mul_mem' {g h} hg hh := by
    change (M.ρ (g * h)).hom x = x
    rw [map_mul, End.mul_def, TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply]
    change (M.ρ g).hom ((M.ρ h).hom x) = x
    rw [show (M.ρ h).hom x = x from hh, show (M.ρ g).hom x = x from hg]
  inv_mem' {g} hg := by
    change (M.ρ g⁻¹).hom x = x
    have hgx : (M.ρ g).hom x = x := hg
    have h2 : (M.ρ g⁻¹).hom ((M.ρ g).hom x) = (M.ρ g⁻¹).hom x := by rw [hgx]
    rw [← ContinuousLinearMap.comp_apply, ← TopModuleCat.hom_comp, ← End.mul_def,
      ← map_mul, inv_mul_cancel, Action.ρ_one] at h2
    exact h2.symm

@[simp]
theorem mem_actionStabilizer {M : Action (TopModuleCat k) H} {x : M.V} {g : H} :
    g ∈ actionStabilizer M x ↔ (M.ρ g).hom x = x := Iff.rfl

/-- The action is a left action on underlying vectors: `ρ (a * b) x = ρ a (ρ b x)`. -/
theorem rho_mul_apply (M : Action (TopModuleCat k) H) (a b : H) (x : M.V) :
    (M.ρ (a * b)).hom x = (M.ρ a).hom ((M.ρ b).hom x) := by
  rw [map_mul, End.mul_def, TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply]

theorem rho_one_apply (M : Action (TopModuleCat k) H) (x : M.V) :
    (M.ρ 1).hom x = x := by rw [Action.ρ_one]; rfl

end Stabilizer

/-- **Smoothness predicate for an `Action (TopModuleCat k) H`** (Action-level
analogue of `FiniteLayers.IsDiscrete`): the stabiliser of every vector is open. -/
-- blueprint.tex sec:profinite-cohom (discrete/smooth `G`-modules), Action-object form
def AllSmooth (N : Action (TopModuleCat k) H) : Prop :=
  ∀ x : N.V, IsOpen {g : H | (N.ρ g).hom x = x}

theorem allSmooth_iff_isOpen_stabilizer {N : Action (TopModuleCat k) H} :
    AllSmooth N ↔ ∀ x : N.V, IsOpen (actionStabilizer N x : Set H) := Iff.rfl

/-- **Deliverable 2.** The topological model `discreteModel A` of a representation
is `AllSmooth` exactly when `A` is a discrete `H`-module (`IsDiscrete A`): the
underlying map of `(discreteModel A).ρ g` is `A.ρ g`, so the two stabiliser
conditions coincide. -/
-- blueprint.tex sec:profinite-cohom (discrete `G`-module ↔ smooth topological model)
theorem allSmooth_discreteModel_iff (A : Rep k H) :
    AllSmooth (discreteModelFunctor.obj A) ↔ IsDiscrete A := Iff.rfl

section Compact

variable [CompactSpace H]

/-- **Deliverable 3.** `Iobj N` is `AllSmooth` whenever `N` is `AllSmooth` and its
underlying space is discrete.  This is the Action-object analogue of
`ContinuousDimensionShift.isDiscrete_contInd`: the same tube-lemma / open-stabiliser
argument.  A continuous `w : C(H, N.V)` from the compact `H` into the discrete `N.V`
has finite range and is uniformly locally constant, so an open neighbourhood of `1`
fixing `w` is obtained by intersecting the (uniform local constancy) tube with the
finitely many (open, by `AllSmooth N`) value-stabilisers; a subgroup containing an
open neighbourhood of `1` is open (`Subgroup.isOpen_of_mem_nhds`).

`DiscreteTopology N.V` is genuinely required: `AllSmooth N` alone does not imply
`AllSmooth (Iobj N)` (e.g. `N.V = ℝ` with trivial action is `AllSmooth`, but the
left-regular representation on `C(H, ℝ)` has non-open stabilisers). -/
-- blueprint.tex foundations:les (smoothness of the induced module; cf. isDiscrete_contInd)
theorem allSmooth_Iobj {N : Action (TopModuleCat k) H} [DiscreteTopology N.V]
    (hN : AllSmooth N) : AllSmooth (Iobj N) := by
  intro w
  -- Reinterpret `w : ↥(Iobj N).V` as the continuous map it is.
  let wc : C(H, N.V) := w
  have hwcont : Continuous (wc : H → N.V) := wc.continuous
  -- It suffices to show the stabiliser subgroup of `w` is open.
  suffices hnhd : (actionStabilizer (Iobj N) w : Set H) ∈ nhds (1 : H) from
    Subgroup.isOpen_of_mem_nhds _ hnhd
  -- Uniform local constancy: `wc (g * τ) = wc τ` for `g` in an open `u ∋ 1`.
  have hn_open : IsOpen {p : H × H | (wc (p.1 * p.2) : N.V) = wc p.2} := by
    have hc : Continuous fun p : H × H => ((wc (p.1 * p.2), wc p.2) : N.V × N.V) :=
      (hwcont.comp (continuous_fst.mul continuous_snd)).prodMk (hwcont.comp continuous_snd)
    exact hc.isOpen_preimage {q : N.V × N.V | q.1 = q.2} (isOpen_discrete _)
  obtain ⟨u, v, huo, _hvo, h1u, hunivv, hsubn⟩ :=
    generalized_tube_lemma (X := H) (Y := H) (isCompact_singleton (x := (1 : H)))
      isCompact_univ hn_open (by
        rintro ⟨g, τ⟩ ⟨hg, -⟩
        simp only [Set.mem_singleton_iff] at hg
        change (wc (g * τ) : N.V) = wc τ
        rw [hg, one_mul])
  have hV1 : (1 : H) ∈ u := h1u rfl
  have hVfix : ∀ g ∈ u, ∀ τ, (wc (g * τ) : N.V) = wc τ := fun g hg τ =>
    hsubn (Set.mk_mem_prod hg (hunivv (Set.mem_univ τ)))
  -- The (finite) range of `wc` and the intersection of its value-stabilisers.
  have hFfin : (Set.range (wc : H → N.V)).Finite :=
    (isCompact_range hwcont).finite_of_discrete
  set T : Set H := ⋂ a ∈ Set.range (wc : H → N.V), {g : H | (N.ρ g).hom a = a} with hT
  have hTopen : IsOpen T := hFfin.isOpen_biInter (fun a _ => hN a)
  have hT1 : (1 : H) ∈ T := by
    simp only [hT, Set.mem_iInter, Set.mem_setOf_eq]
    intro a _
    rw [Action.ρ_one]; rfl
  -- The open neighbourhood `W ∋ 1`, symmetrised so `g, g⁻¹ ∈ u ∩ T`.
  set W : Set H := (u ∩ T) ∩ (fun g : H => g⁻¹) ⁻¹' (u ∩ T) with hW
  have hWopen : IsOpen W :=
    (huo.inter hTopen).inter (continuous_inv.isOpen_preimage _ (huo.inter hTopen))
  have hW1 : (1 : H) ∈ W := by
    refine ⟨⟨hV1, hT1⟩, ?_⟩
    simp only [Set.mem_preimage, inv_one]
    exact ⟨hV1, hT1⟩
  -- `W` is contained in the stabiliser of `w`.
  have hWsub : W ⊆ (actionStabilizer (Iobj N) w : Set H) := by
    intro g hg
    obtain ⟨⟨hgu, hgT⟩, hginv⟩ := hg
    simp only [Set.mem_preimage] at hginv
    obtain ⟨hginvu, _hginvT⟩ := hginv
    rw [SetLike.mem_coe, mem_actionStabilizer]
    -- Prove the equality of continuous maps pointwise.
    refine ContinuousMap.ext fun τ => ?_
    rw [Iobj_ρ_apply]
    -- `w (g⁻¹ * τ) = w τ` by uniform local constancy at `g⁻¹ ∈ u`.
    have h1 : (wc (g⁻¹ * τ) : N.V) = wc τ := hVfix g⁻¹ hginvu τ
    -- `(N.ρ g) (wc τ) = wc τ` because `g ∈ T` fixes each value of `wc`.
    have h2 : (N.ρ g).hom (wc τ) = wc τ :=
      (Set.mem_iInter₂.1 hgT) (wc τ) ⟨τ, rfl⟩
    change (N.ρ g).hom (wc (g⁻¹ * τ)) = wc τ
    rw [h1, h2]
  exact Filter.mem_of_superset (hWopen.mem_nhds hW1) hWsub

/-- For compact `H`, the underlying space of `Iobj N` (namely `C(H, N.V)` with the
compact-open topology) is discrete whenever `N.V` is
(`ContinuousMap.discreteTopology_continuousMap`). -/
instance discreteTopology_Iobj_V (N : Action (TopModuleCat k) H) [DiscreteTopology N.V] :
    DiscreteTopology ((Iobj N).V) :=
  inferInstanceAs (DiscreteTopology C(H, N.V))

/-- **Deliverable 3 (iterated).** Every iterated continuous-induction layer
`(MultiInd.functor k H i).obj N` of an `AllSmooth`, discrete-space object `N` is
again `AllSmooth` (and has discrete underlying space).  Proved by induction on `i`
using `allSmooth_Iobj` and `discreteTopology_Iobj_V` at each step. -/
-- blueprint.tex foundations:les (smoothness propagates through the cochain complex)
theorem allSmooth_and_discrete_multiIndFunctor {N : Action (TopModuleCat k) H}
    [DiscreteTopology N.V] (hN : AllSmooth N) :
    ∀ i, AllSmooth ((MultiInd.functor k H i).obj N) ∧
      DiscreteTopology ((MultiInd.functor k H i).obj N).V
  | 0 => ⟨hN, inferInstanceAs (DiscreteTopology N.V)⟩
  | (i + 1) => by
    obtain ⟨hi, hdi⟩ := allSmooth_and_discrete_multiIndFunctor hN i
    haveI : DiscreteTopology ((MultiInd.functor k H i).obj N).V := hdi
    refine ⟨?_, ?_⟩
    · exact allSmooth_Iobj hi
    · exact discreteTopology_Iobj_V ((MultiInd.functor k H i).obj N)

/-- Smoothness propagates through every continuous-induction layer. -/
theorem allSmooth_multiIndFunctor {N : Action (TopModuleCat k) H} [DiscreteTopology N.V]
    (hN : AllSmooth N) (i : ℕ) : AllSmooth ((MultiInd.functor k H i).obj N) :=
  (allSmooth_and_discrete_multiIndFunctor hN i).1

/-- For compact `H`, every iterated continuous-induction layer of a discrete-space
object `N` again has discrete underlying space, by induction on `i` via
`discreteTopology_Iobj_V`.  (Unlike `allSmooth_and_discrete_multiIndFunctor` this needs
**no** smoothness hypothesis on `N` — discreteness of the underlying spaces is purely
topological and holds even when the action is not smooth.) -/
theorem discreteTopology_multiIndFunctor_obj (N : Action (TopModuleCat k) H)
    [DiscreteTopology N.V] : ∀ i, DiscreteTopology ((MultiInd.functor k H i).obj N).V
  | 0 => inferInstanceAs (DiscreteTopology N.V)
  | (i + 1) => by
    haveI := discreteTopology_multiIndFunctor_obj N i
    exact discreteTopology_Iobj_V ((MultiInd.functor k H i).obj N)

/-- **Iterated continuous-induction preserves underlying surjectivity.**  If `φ : M ⟶ N`
is surjective on underlying vectors and the *target* `N` has discrete underlying space,
then the underlying map of `(MultiInd.functor k H i).map φ` is again surjective, for
every `i`.

This is the homogeneous `C(H, -)` analogue of the inhomogeneous lift
`ContinuousCochain.contCochainPost_surjective`, and the second analytic-core input for
discharging `forgottenContCochain_epi` (blueprint `foundations:les`).

Proof by induction on `i`.  For `i = 0` the functor is the identity, so the map is
`φ.hom.hom` itself.  For `i + 1` the functor is `MultiInd.functor k H i ⋙ I k H`, so the
underlying map is `ContinuousLinearMap.compLeftContinuous` of `ψ.hom.hom` with
`ψ := (MultiInd.functor k H i).map φ`.  By the induction hypothesis `ψ.hom.hom` is
surjective; the target layer `N' := (MultiInd.functor k H i).obj N` has discrete
underlying space (`discreteTopology_multiIndFunctor_obj`), so any target
`g : C(H, N'.V)` is *locally constant*.  Composing `g` with a set-theoretic section
of the (surjective) `ψ.hom.hom` therefore stays locally constant, hence continuous,
and post-composes back to `g`.

`DiscreteTopology N.V` is a genuine, mathematically-required hypothesis (added here,
as in the sibling task): without it a continuous target `g` need not be locally
constant and admits no continuous lift (continuous selections through the surjection
`ψ.hom.hom` fail in general).  In the parent both modules are `discreteModel` objects,
whose underlying spaces always carry the discrete topology, so it is supplied
automatically.  The requested `hM : AllSmooth M` is kept for API compatibility with the
parent glue (it is not needed for this purely topological lift). -/
-- blueprint.tex foundations:les (surjectivity of the continuous-cochain map, homogeneous form)
theorem surjective_multiIndFunctor_map (i : ℕ)
    {M N : Action (TopModuleCat k) H} [DiscreteTopology N.V]
    (φ : M ⟶ N) (hM : AllSmooth M)
    (hφ : Function.Surjective ⇑φ.hom.hom) :
    Function.Surjective ⇑((MultiInd.functor k H i).map φ).hom.hom := by
  induction i with
  | zero =>
    -- `MultiInd.functor k H 0 = 𝟭`, so the underlying map is `φ.hom.hom`.
    intro y; exact hφ y
  | succ i ih =>
    -- `MultiInd.functor k H (i+1) = MultiInd.functor k H i ⋙ I k H`.
    have hmap : (MultiInd.functor k H (i + 1)).map φ
        = (I k H).map ((MultiInd.functor k H i).map φ) := rfl
    -- The target layer has discrete underlying space, so every target cochain is
    -- locally constant.
    haveI hdisc : DiscreteTopology ((MultiInd.functor k H i).obj N).V :=
      discreteTopology_multiIndFunctor_obj N i
    rw [hmap]
    intro g
    -- Reinterpret the target module element as the continuous map it is.
    let gc : C(H, ((MultiInd.functor k H i).obj N).V) := g
    -- `gc` is locally constant (discrete target), hence so is the set-section composite.
    have hgc_lc : IsLocallyConstant (gc : H → ((MultiInd.functor k H i).obj N).V) :=
      (IsLocallyConstant.iff_continuous _).2 gc.continuous
    have hcont : Continuous (fun x => Function.surjInv ih (gc x)) :=
      (hgc_lc.comp (Function.surjInv ih)).continuous
    refine ⟨⟨fun x => Function.surjInv ih (gc x), hcont⟩, ?_⟩
    refine ContinuousMap.ext fun x => ?_
    change ((MultiInd.functor k H i).map φ).hom.hom (Function.surjInv ih (gc x)) = gc x
    exact Function.surjInv_eq ih (gc x)

end Compact

section Ev1

/-- **The orbit map** `x ↦ ρ(x) m` of a smooth vector `m`, as a continuous map
`C(H, N.V)`.  Continuity is local constancy: the stabiliser of `m` is open
(`AllSmooth N`), so the orbit map is constant on left cosets of the stabiliser. -/
-- blueprint.tex foundations:les (orbit map of a smooth vector)
noncomputable def orbitMap {N : Action (TopModuleCat k) H} (hN : AllSmooth N) (m : N.V) :
    C(H, N.V) :=
  ⟨fun x => (N.ρ x).hom m, by
    refine IsLocallyConstant.continuous ?_
    rw [IsLocallyConstant.iff_exists_open]
    intro x₀
    refine ⟨(fun x => x₀⁻¹ * x) ⁻¹' {g : H | (N.ρ g).hom m = m}, ?_, ?_, ?_⟩
    · exact (continuous_const.mul continuous_id).isOpen_preimage _ (hN m)
    · simp only [Set.mem_preimage, Set.mem_setOf_eq, inv_mul_cancel, rho_one_apply]
    · intro x' hx'
      simp only [Set.mem_preimage, Set.mem_setOf_eq] at hx'
      show (N.ρ x').hom m = (N.ρ x₀).hom m
      rw [show x' = x₀ * (x₀⁻¹ * x') by group, rho_mul_apply, hx']⟩

@[simp]
theorem orbitMap_apply {N : Action (TopModuleCat k) H} (hN : AllSmooth N) (m : N.V) (x : H) :
    orbitMap hN m x = (N.ρ x).hom m := rfl

/-- Underlying continuous map `C(H, N.V)` of an invariant cochain
`w ∈ invariants (Iobj N)` (the carrier of `invariants` is a submodule of
`(Iobj N).V = C(H, N.V)`). -/
def cochainFn {N : Action (TopModuleCat k) H}
    (w : ((invariants k H).obj (Iobj N))) : C(H, N.V) := w.1

/-- An `H`-invariant continuous cochain `w ∈ invariants (Iobj N)` is forced to be the
orbit map of its value at `1`: `w τ = ρ(τ) (w 1)` (blueprint `foundations:les`). -/
theorem invariants_Iobj_apply {N : Action (TopModuleCat k) H}
    (w : ((invariants k H).obj (Iobj N))) (τ : H) :
    cochainFn w τ = (N.ρ τ).hom (cochainFn w 1) := by
  have h2 : DFunLike.coe (F := C(H, N.V)) (((Iobj N).ρ τ).hom w.1) τ
      = DFunLike.coe (F := C(H, N.V)) w.1 τ :=
    congr(DFunLike.coe (F := C(H, N.V)) $(w.2 τ) τ)
  rw [Iobj_ρ_apply, inv_mul_cancel] at h2
  exact h2.symm

/-- **Deliverable 4: evaluation-at-1 isomorphism.**  For `AllSmooth N`, evaluating an
`H`-invariant continuous cochain at `1` gives a `k`-linear isomorphism
`(invariants k H).obj ((I k H).obj N) ≅ₗ[k] N.V`.  The inverse sends `m` to its orbit
map `x ↦ ρ(x) m` (continuous because `m` is smooth); it lands in the invariants
because every invariant cochain is forced to be such an orbit map
(`invariants_Iobj_apply`). -/
-- blueprint.tex foundations:les (the identification `(Ind M)^H ≅ M` for smooth `M`)
noncomputable def ev1 {N : Action (TopModuleCat k) H} (hN : AllSmooth N) :
    ((invariants k H).obj (Iobj N)) ≃ₗ[k] N.V where
  toFun w := cochainFn w 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨orbitMap hN m, by
      intro g
      refine ContinuousMap.ext fun τ => ?_
      rw [Iobj_ρ_apply, orbitMap_apply, orbitMap_apply, ← rho_mul_apply,
        show g * (g⁻¹ * τ) = τ by group]⟩
  left_inv w := by
      refine Subtype.ext ?_
      refine ContinuousMap.ext fun τ => ?_
      rw [orbitMap_apply]
      exact (invariants_Iobj_apply w τ).symm
  right_inv m := by
      change (N.ρ 1).hom m = m
      rw [rho_one_apply]

@[simp]
theorem ev1_apply {N : Action (TopModuleCat k) H} (hN : AllSmooth N)
    (w : ((invariants k H).obj (Iobj N))) :
    ev1 hN w = cochainFn w 1 := rfl

/-- Two invariant cochains agree as soon as their values at `1` agree: both are
forced to be the orbit map of that value (`invariants_Iobj_apply`).  (No smoothness
is needed here — this is just the forced-orbit-map identity.) -/
theorem invariants_ext {N : Action (TopModuleCat k) H}
    (w w' : ((invariants k H).obj (Iobj N))) (h : cochainFn w 1 = cochainFn w' 1) :
    w = w' := by
  refine Subtype.ext (ContinuousMap.ext fun τ => ?_)
  have hw := invariants_Iobj_apply w τ
  have hw' := invariants_Iobj_apply w' τ
  change cochainFn w τ = cochainFn w' τ
  rw [hw, hw', h]

/-- `invariants ∘ I` reads off the value at `1`: `ev1`-naturality (essentially `rfl`).
The map `(I k H).map φ` post-composes by `φ`, so evaluating the image at `1` gives
`φ` applied to the value at `1`. -/
theorem cochainFn_invariants_map {M N : Action (TopModuleCat k) H} (φ : M ⟶ N)
    (w : ((invariants k H).obj (Iobj M))) :
    cochainFn (((invariants k H).map ((I k H).map φ)).hom w) 1
      = φ.hom.hom (cochainFn w 1) := rfl

/-- **Deliverable 5: invariants-map surjectivity.**  If `M` is `AllSmooth` and
`φ : M ⟶ N` is surjective on underlying vectors, then the induced map on invariants
of the induced modules, `(invariants k H).map ((I k H).map φ)`, is surjective.

Via `ev1` (which reads off the value at `1`) the invariants map is identified with
`φ` on the bases: a target invariant cochain `y` is determined by `y 1`, which lifts
through `φ`; the orbit map of a lift is an invariant source cochain
(`ev1_M.symm`, needing `AllSmooth M`) mapping onto `y`. -/
-- blueprint.tex foundations:les (surjectivity of the continuous-cochain map on invariants)
theorem invariants_map_I_surjective {M N : Action (TopModuleCat k) H}
    (φ : M ⟶ N) (hM : AllSmooth M)
    (hφ : Function.Surjective ⇑φ.hom.hom) :
    Function.Surjective ⇑((invariants k H).map ((I k H).map φ)).hom := by
  intro y
  obtain ⟨m, hm⟩ := hφ (cochainFn y 1)
  refine ⟨(ev1 hM).symm m, invariants_ext _ _ ?_⟩
  rw [cochainFn_invariants_map]
  have hval : cochainFn ((ev1 hM).symm m) 1 = m := by
    have := ev1_apply hM ((ev1 hM).symm m)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  rw [hval, hm]

end Ev1

end CFT.ProfiniteCohomology
