/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TopologicalModels

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Discrete/continuous comparison of cochains (finite discrete groups)

This module begins the finite-group discrete/continuous cochain bridge (see task
`foundations-12-3-2-2` and the Mathlib TODO in
`Mathlib/RepresentationTheory/Homological/ContCohomology/Basic.lean`:
"Show that it coincides with `groupCohomology` for discrete groups").

For a **finite** group `H` carrying the **discrete** topology and `B : Rep k H`,
Mathlib's continuous cohomology of `discreteModel B` is computed by the complex of
`H`-invariant elements of the iterated continuous-function functor
`C(H, C(H, …, C(H, B)))` (`TopRep.resolutionX`). Because `H` is
discrete, every continuous function `C(H, M)` is just an ordinary function
`H → M`, so this complex agrees degreewise with Mathlib's inhomogeneous group
cochains `groupCohomology.inhomogeneousCochains B` (whose `n`-th term is
`(Fin n → H) → B`).

The comparison is assembled in three steps: the iterated module identification
`multiIndDiscreteModuleEquiv` (peeling one `C(H, -)` layer at a time with
`contMapLinearEquivOfDiscrete`), the invariants transport
`invariantsHomogeneousCochainsEquiv`, and the classical homogeneous ↔ inhomogeneous
normalization `homogeneousInvariantsInhomogeneousEquiv`; the differentials are matched by the
alternating-sum formula `invariantsHomogeneousCochainsEquiv_d_apply`.

This module is stated on Mathlib's `TopRep` / object-level `continuousCohomology` API
(Mathlib #41144; Edison's ruling of 2026-09-30, `tasks/sources/CONTCOHOM_TOPREP.md` §2):
`(MultiInd.functor k H n).obj (discreteModel B)` of `port-source` is here
`TopRep.resolutionX (discreteModel B) n`, `(homogeneousCochains k H).obj X` is
`TopRep.homogeneousCochains X`, and `(continuousCohomology k H i).obj X` is
`continuousCohomology i X`. Declaration names, hypotheses and content are unchanged.

## Main definitions

* `contMapLinearEquivOfDiscrete` — for discrete `H`, `C(H, M) ≃ₗ[k] (H → M)`.
* `multiIndDiscreteModuleEquiv B n` — `resolutionX (discreteModel B) n ≃ₗ[k] ((Fin n → H) → B)`.
* `homogeneousCochainsDiscreteModelComplexIso B` — the forgotten continuous homogeneous
  cochains of `discreteModel B` are isomorphic to `groupCohomology.inhomogeneousCochains B`.
* `continuousCohomologyDiscreteModelIso B i` — `Hⁱ_cont(H, discreteModel B) ≅ Hⁱ(H, B)`.

## Main results

* `isZero_continuousCohomology_discreteModel_iff_groupCohomology`.

-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousMap

namespace ContinuousCohomology

universe u v

variable (k : Type u) [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable (H : Type u) [TopologicalSpace H] [DiscreteTopology H]

/-- For a discrete space `H` and a topological `k`-module `M`, the continuous
functions `C(H, M)` are exactly the ordinary functions `H → M` (continuity of any
map out of a discrete space is automatic), and this identification is `k`-linear.

This is the elementary base case of the discrete/continuous cochain comparison:
iterating it identifies the underlying module of
`TopRep.resolutionX (discreteModel B) n` with
`(Fin n → H) → B`. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
def contMapLinearEquivOfDiscrete
    (M : Type v) [AddCommGroup M] [Module k M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul k M] :
    C(H, M) ≃ₗ[k] (H → M) where
  toFun f := ⇑f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f, continuous_of_discreteTopology⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DiscreteTopology k] in
@[simp] lemma contMapLinearEquivOfDiscrete_apply
    (M : Type v) [AddCommGroup M] [Module k M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul k M] (f : C(H, M)) :
    contMapLinearEquivOfDiscrete k H M f = ⇑f := rfl

omit [DiscreteTopology k] in
@[simp] lemma contMapLinearEquivOfDiscrete_symm_apply
    (M : Type v) [AddCommGroup M] [Module k M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul k M] (f : H → M) :
    ((contMapLinearEquivOfDiscrete k H M).symm f : H → M) = f := rfl

section Resolution

variable [Group H] [IsTopologicalGroup H]

open TopRep

/-- Iterated module identification of `TopRep.resolutionX` on a discrete model.

For a finite discrete group `H`, a discrete commutative ring `k` and `B : Rep k H`,
the underlying `k`-module of `resolutionX (discreteModel B) n` is
identified with the functions `(Fin n → H) → B`. This is obtained by induction on
`n`, peeling off one continuous-function layer at a time:

* `resolutionX X 0 = X`, so degree `0` is `B` itself (`Fin 0 → H` is a singleton, so
  `((Fin 0 → H) → B) ≃ₗ[k] B`);
* `resolutionX X (n + 1) = (resolutionX X n).coind₁`, whose underlying module is
  `C(H, resolutionX X n)`; we apply `contMapLinearEquivOfDiscrete`
  (`C(H, M) ≃ₗ[k] (H → M)`), then the induction hypothesis pointwise, then curry
  and recoordinate via `Fin.consEquiv` to reach `(Fin (n + 1) → H) → B`.

The outermost `C(H, -)` (the layer added in degree `n + 1`) corresponds to the
first `Fin (n + 1)` coordinate (`Fin.cons` convention). -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
noncomputable def multiIndDiscreteModuleEquiv (B : Rep k H) :
    ∀ n, ((resolutionX (discreteModel B) n).V : Type u)
      ≃ₗ[k] ((Fin n → H) → B)
  | 0 => (LinearEquiv.funUnique (Fin 0 → H) k B).symm
  | (n + 1) =>
      (contMapLinearEquivOfDiscrete k H
          ((resolutionX (discreteModel B) n).V : Type u))
        ≪≫ₗ LinearEquiv.piCongrRight (fun _ : H => multiIndDiscreteModuleEquiv B n)
        ≪≫ₗ (LinearEquiv.curry k B H (Fin n → H)).symm
        ≪≫ₗ LinearEquiv.funCongrLeft k B (Fin.consEquiv (fun _ : Fin (n + 1) => H)).symm

/-- Evaluation formula for the iterated identification in degree `0`: `Fin 0 → H` is a
singleton, so the identification is evaluation of the constant function. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
theorem multiIndDiscreteModuleEquiv_zero_apply (B : Rep k H)
    (x : (resolutionX (discreteModel B) 0 : TopRep k H)) (z : Fin 0 → H) :
    multiIndDiscreteModuleEquiv k H B 0 x z = x := rfl

/-- Evaluation formula for the iterated identification one layer up: the outermost
`C(H, -)` layer becomes coordinate `0` (`Fin.cons` convention) and the remaining
layers are handled by `multiIndDiscreteModuleEquiv B n` on the tail. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
theorem multiIndDiscreteModuleEquiv_succ_apply (B : Rep k H) (n : ℕ)
    (f : C(H, ((resolutionX (discreteModel B) n).V : Type u)))
    (x : Fin (n + 1) → H) :
    multiIndDiscreteModuleEquiv k H B (n + 1) f x
      = multiIndDiscreteModuleEquiv k H B n (f (x 0)) (Fin.tail x) := rfl

/-- **Equivariance of the iterated identification.** Transporting the `coind₁`-iterated
`H`-action on `(resolutionX (discreteModel B) n).V` through
`multiIndDiscreteModuleEquiv B n` yields the diagonal homogeneous action
`(g • F) x = B.ρ g (F (fun i => g⁻¹ * x i))` on `(Fin n → H) → B`. Proved by
induction on `n` (base: `Fin 0 → H` is a singleton and `resolutionX X 0 = X`; step:
`ContRepresentation.coind₁_apply_apply` peels one layer). -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
theorem multiIndDiscreteModuleEquiv_ρ (B : Rep k H) (n : ℕ) (g : H)
    (x : ((resolutionX (discreteModel B) n).V : Type u)) (z : Fin n → H) :
    multiIndDiscreteModuleEquiv k H B n
        ((resolutionX (discreteModel B) n).ρ g x) z
      = B.ρ g (multiIndDiscreteModuleEquiv k H B n x (fun i => g⁻¹ * z i)) := by
  induction n with
  | zero =>
    rw [multiIndDiscreteModuleEquiv_zero_apply, multiIndDiscreteModuleEquiv_zero_apply]
    exact discreteModel_ρ_apply B g x
  | succ n ih =>
    rw [multiIndDiscreteModuleEquiv_succ_apply, multiIndDiscreteModuleEquiv_succ_apply,
      ContRepresentation.coind₁_apply_apply, ih]
    rfl

/-- The `H`-invariant **homogeneous** cochains `(Fin (n+1) → H) → B` for the diagonal
(left-multiplication) `H`-action on `Fin (n+1) → H`: those `f` with
`f (g • x) = B.ρ g (f x)`, written here as `B.ρ g (f (fun i => g⁻¹ * x i)) = f x`.

This is the target of the invariants transport of
`(resolutionX (discreteModel B) (n+1)).V` through
`multiIndDiscreteModuleEquiv`: the `coind₁` action `(g • f)(x) = B.ρ g (f (g⁻¹ • x))`
iterated over the `n+1` continuous-function layers becomes the diagonal homogeneous
action, whose invariants are exactly this submodule. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
def homogeneousInvariants (B : Rep k H) (n : ℕ) :
    Submodule k ((Fin (n + 1) → H) → B) where
  carrier := { f | ∀ (g : H) (x : Fin (n + 1) → H), B.ρ g (f fun i => g⁻¹ * x i) = f x }
  add_mem' hf hg g x := by simp [hf g x, hg g x]
  zero_mem' g x := by simp
  smul_mem' c f hf g x := by simp [hf g x]

/-- **Invariants transport** (subtask `foundations-12-3-2-2-1-2-1-1`).

The degree-`n` term of `homogeneousCochains (discreteModel B)` is (by definition, the
resolution shifted by one) the `H`-invariant
submodule of `(resolutionX (discreteModel B) (n+1)).V`. Transporting
that submodule through the iterated module identification
`multiIndDiscreteModuleEquiv B (n+1)` and the equivariance of the `coind₁` action
(`multiIndDiscreteModuleEquiv_ρ`) identifies it with the `H`-invariant
homogeneous cochains `homogeneousInvariants B n`. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
noncomputable def invariantsHomogeneousCochainsEquiv (B : Rep k H) (n : ℕ) :
    ((homogeneousCochains (discreteModel B)).X n : Type u)
      ≃ₗ[k] homogeneousInvariants k H B n :=
  let e := multiIndDiscreteModuleEquiv k H B (n + 1)
  let P := (resolutionX (discreteModel B) (n + 1)).ρ.invariants
  -- `.X n` is (by definition of `homogeneousCochains`) the `H`-invariant submodule `P` of
  -- `(resolutionX (discreteModel B) (n+1)).V`; transport `P` through
  -- `e := multiIndDiscreteModuleEquiv B (n+1)` and use the equivariance to identify
  -- its image with `homogeneousInvariants`.
  have hmap : P.map (e : _ →ₗ[k] _) = homogeneousInvariants k H B n := by
    ext f
    rw [Submodule.mem_map_equiv, ContRepresentation.mem_invariants]
    constructor
    · intro hmem g z
      have h2 := congrFun (congrArg e (hmem g)) z
      rw [multiIndDiscreteModuleEquiv_ρ, LinearEquiv.apply_symm_apply] at h2
      exact h2
    · intro hmem g
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      funext z
      rw [multiIndDiscreteModuleEquiv_ρ, LinearEquiv.apply_symm_apply]
      exact hmem g z
  (e.submoduleMap P).trans (LinearEquiv.ofEq _ _ hmap)

/-- **Homogeneous ↔ inhomogeneous normalization** (subtask
`foundations-12-3-2-2-1-2-1-2`).

The classical change of variables
`f_hom(g₀,…,gₙ) = g₀ · f_inh(g₀⁻¹g₁, …, g_{n-1}⁻¹gₙ)` with inverse
`f_inh(h₁,…,hₙ) = f_hom(1, h₁, h₁h₂, …, h₁⋯hₙ)` identifies the `H`-invariant
homogeneous cochains `homogeneousInvariants B n` with the degree-`n` inhomogeneous
cochains `(Fin n → H) → B`. This is the same normalization Mathlib uses for
`groupCohomology.inhomogeneousCochains` (via `Rep.diagonalHomEquiv`). -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
noncomputable def homogeneousInvariantsInhomogeneousEquiv (B : Rep k H) (n : ℕ) :
    (homogeneousInvariants k H B n : Type u)
      ≃ₗ[k] (((groupCohomology.inhomogeneousCochains B).X n : Type u)) where
  -- Forward (homogeneous → inhomogeneous): evaluate a homogeneous cochain on the
  -- partial products `(1, h₁, h₁h₂, …, h₁⋯hₙ) = Fin.partialProd h`.
  toFun f := fun h => (f : (Fin (n + 1) → H) → B) (Fin.partialProd h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  -- Backward (inhomogeneous → homogeneous): the classical change of variables
  -- `f_hom(g₀,…,gₙ) = g₀ · f_inh(g₀⁻¹g₁, …, g_{n-1}⁻¹gₙ)` (the outermost/first
  -- coordinate `g₀` carries the conjugation, matching `Fin.partialProd_left_inv`,
  -- i.e. Mathlib's `Rep.diagonalHomEquiv` normalization).
  invFun F :=
    ⟨fun g => B.ρ (g 0) (F fun i => (g i.castSucc)⁻¹ * g i.succ), by
      intro a x
      have harg : (fun i : Fin n => ((fun j => a⁻¹ * x j) i.castSucc)⁻¹ *
          (fun j => a⁻¹ * x j) i.succ) = fun i => (x i.castSucc)⁻¹ * x i.succ := by
        funext i; simp only; group
      change B.ρ a (B.ρ ((fun j => a⁻¹ * x j) 0)
          (F fun i => ((fun j => a⁻¹ * x j) i.castSucc)⁻¹ *
            (fun j => a⁻¹ * x j) i.succ))
          = B.ρ (x 0) (F fun i => (x i.castSucc)⁻¹ * x i.succ)
      rw [harg]
      simp only
      have hmul : a * (a⁻¹ * x 0) = x 0 := by group
      rw [← mul_apply_eq_comp, ← map_mul, hmul]⟩
  left_inv f := by
    refine Subtype.ext (funext fun g => ?_)
    change B.ρ (g 0) ((f : (Fin (n + 1) → H) → B)
        (Fin.partialProd fun i => (g i.castSucc)⁻¹ * g i.succ))
        = (f : (Fin (n + 1) → H) → B) g
    have hpp : (Fin.partialProd fun j : Fin n => (g j.castSucc)⁻¹ * g j.succ)
        = fun i => (g 0)⁻¹ * g i := by
      funext i
      have h := congrFun (Fin.partialProd_left_inv g) i
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [← h, inv_mul_cancel_left]
    rw [hpp]
    exact f.property (g 0) g
  right_inv F := by
    funext h
    change B.ρ ((Fin.partialProd h) 0)
        (F fun i => ((Fin.partialProd h) i.castSucc)⁻¹ * (Fin.partialProd h) i.succ)
        = F h
    have harg : (fun i => ((Fin.partialProd h) i.castSucc)⁻¹ *
        (Fin.partialProd h) i.succ) = h := by
      funext i; exact Fin.partialProd_right_inv h i
    rw [harg, Fin.partialProd_zero]
    simp

/-- **The full per-degree continuous ↔ inhomogeneous cochain equivalence.**

For a discrete commutative ring `k`, a discrete group `H` and `B : Rep k H`, this
is the `k`-linear equivalence between the degree-`n` term of Mathlib's
`homogeneousCochains` of the topological model `discreteModel B` and
the degree-`n` term `(Fin n → H) → B` of Mathlib's inhomogeneous group cochains
`groupCohomology.inhomogeneousCochains B`.

Unfolding the definitions, the left-hand `.X n` is
`(invariantsFunctor k H).obj (resolutionX (discreteModel B) (n+1))`
(the shifted resolution `resolution'` moves the index by one). Its
underlying module is the `H`-invariant submodule of
`(resolutionX (discreteModel B) (n+1)).V`, which the
degree-`(n+1)` iterated identification `multiIndDiscreteModuleEquiv` transports to
the `H`-invariant *homogeneous* cochains `(Fin (n+1) → H) → B`. The classical
homogeneous ↔ inhomogeneous normalization
`f_hom(g₀,…,gₙ) = g₀ · f_inh(g₀⁻¹g₁, …, g_{n-1}⁻¹gₙ)` (the same normalization
Mathlib uses for `inhomogeneousCochains` via `Rep.diagonalHomEquiv`) then matches
these invariants with `(Fin n → H) → B`.

The conjugation choice (which coordinate of `Fin (n+1) → H` corresponds to the
outermost `C(H, -)` layer) follows `multiIndDiscreteModuleEquiv`'s `Fin.cons`
convention: the outermost layer is coordinate `0`.

The construction is split into two `k`-linear equivalences, glued here:

* `invariantsHomogeneousCochainsEquiv` (invariants transport, subtask
  `foundations-12-3-2-2-1-2-1-1`): identifies the left `.X n` — the `H`-invariant
  submodule of `(resolutionX (discreteModel B) (n+1)).V` — with the
  `H`-invariant *homogeneous* cochains `homogeneousInvariants B n`, transporting
  through `multiIndDiscreteModuleEquiv B (n+1)` and the equivariance of its action;
* `homogeneousInvariantsInhomogeneousEquiv` (normalization, subtask
  `foundations-12-3-2-2-1-2-1-2`): the classical homogeneous ↔ inhomogeneous change
  of variables identifying `homogeneousInvariants B n` with `(Fin n → H) → B`.

The conjugation choice (which coordinate of `Fin (n+1) → H` corresponds to the
outermost `C(H, -)` layer) follows `multiIndDiscreteModuleEquiv`'s `Fin.cons`
convention: the outermost layer is coordinate `0`. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
noncomputable def homogeneousCochainsDiscreteModelEquiv (B : Rep k H) (n : ℕ) :
    ((homogeneousCochains (discreteModel B)).X n : Type u)
      ≃ₗ[k] (((groupCohomology.inhomogeneousCochains B).X n : Type u)) :=
  invariantsHomogeneousCochainsEquiv k H B n
    ≪≫ₗ homogeneousInvariantsInhomogeneousEquiv k H B n

omit [DiscreteTopology k] [DiscreteTopology H] in
/-- Pointwise value of the degree-`0` differential of the resolution: `d 0 = coind₁ι` is the
constant-function embedding. -/
-- blueprint.tex profinite-cohom:colim
theorem resolution_d_zero_apply (X : TopRep k H) (x : X) (h : H) :
    DFunLike.coe (F := C(H, X)) ((d X 0).hom x) h = x := by
  rw [d_zero, hom_ofHom, ContRepresentation.coind₁ι_toFun, ContinuousMap.const_apply]

omit [DiscreteTopology k] [DiscreteTopology H] in
/-- Pointwise value of the degree-`(n+1)` differential of the resolution:
`d (n+1) = coind₁ι - coind₁Map (d n)` (`TopRep.hom_d_succ`). -/
-- blueprint.tex profinite-cohom:colim
theorem resolution_d_succ_apply (X : TopRep k H) (n : ℕ) (x : resolutionX X (n + 1)) (h : H) :
    DFunLike.coe (F := C(H, resolutionX X (n + 1))) ((d X (n + 1)).hom x) h
      = x - (d X n).hom (DFunLike.coe (F := C(H, resolutionX X n)) x h) := by
  rw [hom_d_succ, ContIntertwiningMap.sub_apply, ContinuousMap.sub_apply,
    ContRepresentation.coind₁ι_toFun, ContinuousMap.const_apply,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.comp_apply]
  rfl

/-- The face `i + 1` of a tuple `y : Fin (n + 2) → H`, seen through the iterated identification
one layer up: coordinate `0` is kept (it selects the outermost `C(H, -)` layer) and the face `i`
is taken of the tail. -/
-- blueprint.tex profinite-cohom:colim
theorem multiIndDiscreteModuleEquiv_succ_succAbove (B : Rep k H) (n : ℕ)
    (x : C(H, ((resolutionX (discreteModel B) n).V : Type u))) (y : Fin (n + 2) → H)
    (i : Fin (n + 1)) :
    multiIndDiscreteModuleEquiv k H B n (x (y 0)) (fun j => (Fin.tail y) (i.succAbove j))
      = multiIndDiscreteModuleEquiv k H B (n + 1) x (fun j' => y ((i.succ).succAbove j')) := by
  rw [show (fun j' => y ((i.succ).succAbove j'))
      = Fin.cons (y 0) (fun j => (Fin.tail y) (i.succAbove j)) from ?_]
  · rw [multiIndDiscreteModuleEquiv_succ_apply]
    simp only [Fin.cons_zero, Fin.tail_cons]
  · funext j'
    refine Fin.cases ?_ (fun j => ?_) j'
    · simp
    · simp [Fin.succ_succAbove_succ, Fin.tail]

/-- **Alternating-sum formula for the transported continuous homogeneous differential**
(subtask `foundations-12-3-2-2-2-1-1`, the pointwise engine of the commutation square).

Core module computation: for `x` in the underlying module of
`resolutionX (discreteModel B) m` and `y : Fin (m+1) → H`, the value at `y`
of the transported differential `TopRep.d _ m` is the classical homogeneous coboundary
`∑_{i=0}^{m} (-1)^i · (delete coordinate i)`.

Proof by induction on `m` peeling one `TopRep.d` layer at a time:
`d 0 = coind₁ι` (the `i = 0` delete term `+ f(tail)`), and
`d (n+1) = coind₁ι − coind₁Map (d n)` (`resolution_d_succ_apply`),
where `coind₁ι` supplies the `i = 0` term and `coind₁Map (d n)` recurses inside
the outer `C(H,-)` layer (preserving coordinate `0`); the `Fin.cons`/`succAbove` bookkeeping
(`Fin.succ_succAbove_succ`, `Fin.zero_succAbove`) then reassembles the full alternating sum. -/
-- blueprint.tex profinite-cohom:colim
theorem multiIndDiscreteModuleEquiv_d_app (B : Rep k H) :
    ∀ (m : ℕ) (x : ((resolutionX (discreteModel B) m).V : Type u))
      (y : Fin (m + 1) → H),
      multiIndDiscreteModuleEquiv k H B (m + 1)
          ((d (discreteModel B) m).hom x) y
        = ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
            multiIndDiscreteModuleEquiv k H B m x (fun j => y (i.succAbove j)) := by
  intro m
  induction m with
  | zero =>
    intro x y
    rw [multiIndDiscreteModuleEquiv_succ_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rw [resolution_d_zero_apply, multiIndDiscreteModuleEquiv_zero_apply,
      multiIndDiscreteModuleEquiv_zero_apply]
  | succ n ih =>
    intro x y
    rw [multiIndDiscreteModuleEquiv_succ_apply]
    rw [resolution_d_succ_apply, map_sub, Pi.sub_apply, ih]
    -- the recursive (`coind₁Map (d n)`) sum is the sum of the faces `i + 1`
    simp only [multiIndDiscreteModuleEquiv_succ_succAbove]
    conv_rhs => rw [Fin.sum_univ_succ]
    have e0 : (-1 : k) ^ ((0 : Fin (n + 2)) : ℕ) • multiIndDiscreteModuleEquiv k H B (n + 1) x
        (fun j => y ((0 : Fin (n + 2)).succAbove j))
        = multiIndDiscreteModuleEquiv k H B (n + 1) x (Fin.tail y) := by
      have htail : (fun j => y ((0 : Fin (n + 2)).succAbove j)) = Fin.tail y := by
        funext j
        rw [Fin.succAbove_zero, Fin.tail]
      rw [Fin.val_zero, pow_zero, one_smul, htail]
    have esucc : (∑ i : Fin (n + 1), (-1 : k) ^ ((i.succ : Fin (n + 2)) : ℕ) •
          multiIndDiscreteModuleEquiv k H B (n + 1) x (fun j => y ((i.succ).succAbove j)))
        = - ∑ i : Fin (n + 1), (-1 : k) ^ ((i : ℕ)) •
          multiIndDiscreteModuleEquiv k H B (n + 1) x (fun j' => y ((i.succ).succAbove j')) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ, pow_succ, mul_comm, neg_one_mul, neg_smul]
    rw [e0, esucc, ← sub_eq_add_neg]

/-- Underlying-function value of `invariantsHomogeneousCochainsEquiv`: it is (by construction)
the iterated identification `multiIndDiscreteModuleEquiv B (m+1)` applied to the underlying
module element `g.1` of the invariants term `.X m`. -/
-- blueprint.tex profinite-cohom:colim
theorem invariantsHomogeneousCochainsEquiv_coe_apply (B : Rep k H) (m : ℕ)
    (g : ((homogeneousCochains (discreteModel B)).X m : Type u))
    (z : Fin (m + 1) → H) :
    (invariantsHomogeneousCochainsEquiv k H B m g : (Fin (m + 1) → H) → B) z
      = multiIndDiscreteModuleEquiv k H B (m + 1) g.val z := rfl

omit [DiscreteTopology H] in
/-- The forgetful image of the discrete-model continuous homogeneous differential, on
underlying module elements, is the `TopRep.d _ (n+1)` layer map (Mathlib's
`TopRep.homogeneousCochains.d_apply`). -/
-- blueprint.tex profinite-cohom:colim
theorem forget₂_homogeneousCochains_d_val (B : Rep k H) (n : ℕ)
    (f : ((homogeneousCochains (discreteModel B)).X n : Type u)) :
    (((forget₂ (TopModuleCat k) (ModuleCat k)).map
        ((homogeneousCochains (discreteModel B)).d n (n + 1)) f)).val
      = (d (discreteModel B) (n + 1)).hom f.val := by
  exact homogeneousCochains.d_apply (discreteModel B) n f

/-- **Explicit alternating-sum formula for the transported discrete continuous homogeneous
differential** (task `foundations-12-3-2-2-2-1-1`).

For discrete finite `H`, discrete `k` and `B : Rep k H`, the continuous homogeneous
differential `(homogeneousCochains (discreteModel B)).d n (n+1)` — after
forgetting the (discrete) topology via `forget₂ (TopModuleCat k) (ModuleCat k)` and
transporting the source through `invariantsHomogeneousCochainsEquiv B n` (landing in
`homogeneousInvariants k H B n ⊆ (Fin (n+1) → H) → B`) and the target through
`invariantsHomogeneousCochainsEquiv B (n+1)` (landing in
`homogeneousInvariants k H B (n+1) ⊆ (Fin (n+2) → H) → B`) — is the classical homogeneous
coboundary `(δf)(x₀,…,x_{n+1}) = ∑_{i=0}^{n+1} (-1)^i f(x₀,…,x̂_i,…,x_{n+1})` (deleting
coordinate `i` is `fun j => x (i.succAbove j)`).

Directly usable by `foundations-12-3-2-2-2-1-2` (the commutation-square assembly). -/
-- blueprint.tex profinite-cohom:colim
theorem invariantsHomogeneousCochainsEquiv_d_apply (B : Rep k H) (n : ℕ)
    (f : ((homogeneousCochains (discreteModel B)).X n : Type u))
    (y : Fin (n + 2) → H) :
    (invariantsHomogeneousCochainsEquiv k H B (n + 1)
        ((forget₂ (TopModuleCat k) (ModuleCat k)).map
          ((homogeneousCochains (discreteModel B)).d n (n + 1)) f) :
        (Fin (n + 2) → H) → B) y
      = ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) •
          (invariantsHomogeneousCochainsEquiv k H B n f : (Fin (n + 1) → H) → B)
            (fun j => y (i.succAbove j)) := by
  rw [invariantsHomogeneousCochainsEquiv_coe_apply, forget₂_homogeneousCochains_d_val,
    multiIndDiscreteModuleEquiv_d_app]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [invariantsHomogeneousCochainsEquiv_coe_apply]

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace H] [DiscreteTopology H]
  [IsTopologicalGroup H] in
/-- Value of the per-degree equivalence `homogeneousInvariantsInhomogeneousEquiv`: evaluate the
homogeneous cochain on the partial products `(1, h₁, h₁h₂, …)` of the argument. -/
-- blueprint.tex profinite-cohom:colim
theorem homogeneousInvariantsInhomogeneousEquiv_apply (B : Rep k H) (n : ℕ)
    (f : homogeneousInvariants k H B n) (h : Fin n → H) :
    homogeneousInvariantsInhomogeneousEquiv k H B n f h
      = (f : (Fin (n + 1) → H) → B) (Fin.partialProd h) := rfl

/-- Value of the full per-degree equivalence `homogeneousCochainsDiscreteModelEquiv`: the
transported homogeneous cochain evaluated on partial products. -/
-- blueprint.tex profinite-cohom:colim
theorem homogeneousCochainsDiscreteModelEquiv_apply (B : Rep k H) (n : ℕ)
    (f : ((homogeneousCochains (discreteModel B)).X n : Type u)) (h : Fin n → H) :
    homogeneousCochainsDiscreteModelEquiv k H B n f h
      = (invariantsHomogeneousCochainsEquiv k H B n f : (Fin (n + 1) → H) → B)
          (Fin.partialProd h) := rfl

/-- Function-level form of `homogeneousCochainsDiscreteModelEquiv_apply`, for rewriting under
binders (the inhomogeneous differential evaluates the cochain at several arguments). -/
-- blueprint.tex profinite-cohom:colim
theorem homogeneousCochainsDiscreteModelEquiv_eq_partialProd (B : Rep k H) (n : ℕ)
    (f : ((homogeneousCochains (discreteModel B)).X n : Type u)) :
    (homogeneousCochainsDiscreteModelEquiv k H B n f : (Fin n → H) → B)
      = fun h => (invariantsHomogeneousCochainsEquiv k H B n f : (Fin (n + 1) → H) → B)
          (Fin.partialProd h) := rfl

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace H] [DiscreteTopology H]
  [IsTopologicalGroup H] in
/-- Membership in `homogeneousInvariants` (API lemma: consumers use it instead of unfolding the
submodule). -/
-- blueprint.tex profinite-cohom:colim
theorem mem_homogeneousInvariants (B : Rep k H) (n : ℕ) (f : (Fin (n + 1) → H) → B) :
    f ∈ homogeneousInvariants k H B n ↔
      ∀ (g : H) (x : Fin (n + 1) → H), B.ρ g (f fun i => g⁻¹ * x i) = f x := Iff.rfl

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace H] [DiscreteTopology H]
  [IsTopologicalGroup H] in
/-- The `0`-th face of a homogeneous invariant cochain on partial products is the leading
conjugation term of the inhomogeneous differential: deleting coordinate `0` of
`(1, h₀, h₀h₁, …)` leaves `h₀ • (1, h₁, h₁h₂, …)`, and invariance pulls `h₀` out. -/
-- blueprint.tex profinite-cohom:colim
theorem homogeneousInvariants_partialProd_succAbove_zero (B : Rep k H) (n : ℕ)
    (G : homogeneousInvariants k H B n) (h : Fin (n + 1) → H) :
    (G : (Fin (n + 1) → H) → B) (fun j => Fin.partialProd h ((0 : Fin (n + 2)).succAbove j))
      = B.ρ (h 0) ((G : (Fin (n + 1) → H) → B) (Fin.partialProd (fun j => h j.succ))) := by
  have harg : (fun j => Fin.partialProd h ((0 : Fin (n + 2)).succAbove j))
      = (fun j => h 0 * Fin.partialProd (fun j => h j.succ) j) := by
    funext j
    rw [Fin.succAbove_zero, Fin.partialProd_succ']
    rfl
  have hi := (mem_homogeneousInvariants k H B n G).1 G.property (h 0)
    (fun j => h 0 * Fin.partialProd (fun j => h j.succ) j)
  simp only [inv_mul_cancel_left] at hi
  rw [harg, ← hi]

/-- **The commutation square of the finite discrete bridge**: the per-degree equivalences
`homogeneousCochainsDiscreteModelEquiv` intertwine the (forgotten) continuous homogeneous
differential with Mathlib's inhomogeneous differential `inhomogeneousCochains.d`
(task `foundations-12-3-2-2-2-1-2`).

Length (≈ 30 lines): the proof is the classical face-by-face comparison — peel the `0`-th face
(`homogeneousInvariants_partialProd_succAbove_zero`, extracted) and match each remaining face
with a `contractNth` merge (`Fin.partialProd_contractNth`); the alternating-sum engine is the
separate `invariantsHomogeneousCochainsEquiv_d_apply`.  No further general lemma to extract. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
theorem homogeneousCochainsDiscreteModelEquiv_comm (B : Rep k H) (i : ℕ) :
    (homogeneousCochainsDiscreteModelEquiv k H B i).toModuleIso.hom ≫
        (groupCohomology.inhomogeneousCochains B).d i (i + 1)
      = (forget₂ (TopModuleCat k) (ModuleCat k)).map
          ((homogeneousCochains (discreteModel B)).d i (i + 1)) ≫
        (homogeneousCochainsDiscreteModelEquiv k H B (i + 1)).toModuleIso.hom := by
  rw [groupCohomology.inhomogeneousCochains.d_def]
  ext f h
  simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply, inhomogeneousCochains.d_hom_apply, ModuleCat.hom_ofHom,
    LinearEquiv.coe_coe]
  rw [homogeneousCochainsDiscreteModelEquiv_eq_partialProd,
    homogeneousCochainsDiscreteModelEquiv_eq_partialProd]
  beta_reduce
  rw [invariantsHomogeneousCochainsEquiv_d_apply]
  -- Peel the `0`-th face off the right-hand alternating sum: it is the conjugation term.
  conv_rhs => rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul,
    homogeneousInvariants_partialProd_succAbove_zero]
  congr 1
  -- Each remaining face `l + 1` is a `contractNth` merge term.
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Fin.val_succ, Fin.partialProd_contractNth, Function.comp_def]

/-- **Isomorphism of cochain complexes for the finite discrete bridge.**

For a discrete commutative ring `k`, a discrete group `H` and `B : Rep k H`, the
continuous homogeneous cochain complex `homogeneousCochains
(discreteModel B)` — a `CochainComplex (TopModuleCat k) ℕ` — becomes, after
applying the forgetful functor `TopModuleCat k ⥤ ModuleCat k` (the topology is
discrete, so no information is lost), isomorphic *as a cochain complex of
`ModuleCat k`* to Mathlib's inhomogeneous group cochains
`groupCohomology.inhomogeneousCochains B`.

The degreewise components are the per-degree equivalences
`homogeneousCochainsDiscreteModelEquiv`; the content of the assembly is that these
commute with the two differentials (the continuous homogeneous differential
`TopRep.d` restricted to invariants vs.
`groupCohomology.inhomogeneousCochains.d` built via `Rep.diagonalHomEquiv`). The
commutation squares are discharged (task `foundations-12-3-2-2-2-1-2`) using the
alternating-sum formula `invariantsHomogeneousCochainsEquiv_d_apply` together with the
`Fin.partialProd`/`Fin.contractNth` normalization identities. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
noncomputable def homogeneousCochainsDiscreteModelComplexIso (B : Rep k H) :
    ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (homogeneousCochains (discreteModel B))
      ≅ groupCohomology.inhomogeneousCochains B :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (homogeneousCochainsDiscreteModelEquiv k H B n).toModuleIso)
    (fun i j hij => by
      obtain rfl : i + 1 = j := hij
      rw [Functor.mapHomologicalComplex_obj_d]
      exact homogeneousCochainsDiscreteModelEquiv_comm k H B i)

omit [DiscreteTopology k] in
/-- The forgetful functor `TopModuleCat k ⥤ ModuleCat k` detects the zero object:
for `X : TopModuleCat k`, `X` is a zero object iff its underlying `ModuleCat k`
object is. The forward direction holds because the forgetful functor preserves zero
morphisms; the reverse because it is faithful. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
lemma isZero_forget₂_iff (X : TopModuleCat k) :
    IsZero ((forget₂ (TopModuleCat k) (ModuleCat k)).obj X) ↔ IsZero X := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  constructor
  · intro h
    apply (forget₂ (TopModuleCat k) (ModuleCat k)).map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, h]
  · intro h
    rw [← CategoryTheory.Functor.map_id, h, CategoryTheory.Functor.map_zero]

section Homology

open ContinuousCohomology TopRep

/-- **Homology assembly of the finite discrete bridge**
(task `foundations-12-3-2-2-3`).

For a discrete commutative ring `k`, a discrete group `H` and `B : Rep k H`, taking
homology of the cochain-complex isomorphism
`homogeneousCochainsDiscreteModelComplexIso` yields, for every degree `i`, the
object isomorphism between the underlying `ModuleCat k` object of the continuous
cohomology `continuousCohomology i (discreteModel B)` and Mathlib's
ordinary group cohomology `groupCohomology B i`.

The forgetful functor `TopModuleCat k ⥤ ModuleCat k` is both a left adjoint
(`indiscreteAdj`) and a right adjoint (`withModuleTopologyAdj`), hence preserves
all finite limits and colimits and therefore homology; `mapHomologyIso` provides
the comparison between the homology of `discreteModel`'s continuous cochains taken
in `TopModuleCat k` (then forgotten) and taken after forgetting to `ModuleCat k`.
Composing with `HomologicalComplex.homologyMapIso` of the complex iso lands in
`groupCohomology B i = (inhomogeneousCochains B).homology i`. -/
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
noncomputable def continuousCohomologyDiscreteModelIso (B : Rep k H) (i : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj
        (continuousCohomology i (discreteModel B))
      ≅ groupCohomology B i :=
  (((homogeneousCochains (discreteModel B)).sc i).mapHomologyIso
        (forget₂ (TopModuleCat k) (ModuleCat k))).symm ≪≫
    HomologicalComplex.homologyMapIso
      (homogeneousCochainsDiscreteModelComplexIso k H B) i

/-- **`IsZero` transport corollary** consumed by `foundations-12-3-2-1`.

For finite discrete `H` and `B : Rep k H`, the continuous cohomology
`continuousCohomology i (discreteModel B)` is a zero object (in
`TopModuleCat k`) iff the ordinary group cohomology `groupCohomology B i` is a zero
object (in `ModuleCat k`). This transports vanishing across the object iso
`continuousCohomologyDiscreteModelIso`, using that `IsZero` in `TopModuleCat k` is
detected on the underlying `ModuleCat k` object (`isZero_forget₂_iff`). -/
-- Note: named `..._groupCohomology` to avoid a name collision with the
-- finite-layer bridge `isZero_continuousCohomology_discreteModel_iff` in
-- `FiniteDiscreteComparison.lean` (stated against `TateCohomology.cohomology`
-- with `[Fintype G]`, deferred to `triviality-2-3-2-1-1`). This version is more
-- general (no finiteness of `H`) and stated directly against `groupCohomology`;
-- that canonical bridge can later delegate to it.
-- blueprint.tex foundations:prime-to-order-vanish / profinite-cohom:colim
lemma isZero_continuousCohomology_discreteModel_iff_groupCohomology (B : Rep k H) (i : ℕ) :
    IsZero (continuousCohomology i (discreteModel B))
      ↔ IsZero (groupCohomology B i) := by
  rw [← isZero_forget₂_iff]
  exact ⟨fun h => h.of_iso (continuousCohomologyDiscreteModelIso k H B i).symm,
    fun h => h.of_iso (continuousCohomologyDiscreteModelIso k H B i)⟩

end Homology

end Resolution

end ContinuousCohomology
