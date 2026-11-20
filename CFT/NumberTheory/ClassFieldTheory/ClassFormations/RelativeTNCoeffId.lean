/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Coefficient identification `(A*)^N ≅ (A_N)*` as `G ⧸ N`-representations

This module discharges `class-formations-8-1-1-1-2-1-1-1-2-3`, the **coefficient
identification** used by the trivial-`ℤ` base assembly
(`class-formations-8-1-1-1-2-1-1-1-2`).

Setup: a group `G`, a normal subgroup `N ⊴ G`, and a `G`-module `A`.  The
coefficient `(Rep.ihom A).obj (Rep.trivial k G k) = Hom_k(A, k) = A*` carries the
`G`-action `(g · f)(a) = f(g⁻¹ a)`.

## Mathematical content

A functional `f : A →ₗ[k] k` is `N`-invariant iff `f(g⁻¹ a) = f(a)` for all
`g ∈ N`, `a`, iff `f` kills `I_N·A = span{g·a - a : g ∈ N}`, iff `f` factors
through the coinvariants `A_N = A / I_N·A`.  Hence
```
(A*)^N  =  Hom_k(A_N, k)  =  (A_N)*      (k-dual of the *coinvariants*, not (A^N)*).
```
The identification is a **`Q = G ⧸ N`-representation isomorphism**: on the left
the residual `Q`-action is the one on `Rep.quotientToInvariants (A*) N`, and on the right it is
the internal-Hom `Q`-action on `Hom_k(A_N, k)` where `A_N` is the residual
`Q`-representation `Rep.quotientToCoinvariants A N`.

The main declaration is `ClassFieldTheory.fixedRepDualCoinvariantsIso`; it is
the ingredient `[3]` consumed by the assembly
`class-formations-8-1-1-1-2-1-1-1-2-4`, which takes `k = ℤ`, `B = A_N` in the
clean Tate duality `class-formations-8-1-1-1-2-1-1-1-2-1`.  Proving the statement
over a general commutative ring `k` (rather than fixing `k = ℤ`) is what keeps the
`k`-module structure on the coinvariants quotient unambiguous — over `ℤ` a bare
`Coinvariants.mk` would otherwise pick up the `AddCommGroup.toIntModule` diamond
partner instead of the representation's own module instance.  Specialising the
general result to `k = ℤ` reintroduces no diamond because every module structure
is inherited from `A`.

This module lives in the `ClassFormations` part and imports no `CFT/Duality/`
module (cycle discipline).
-/

@[expose] public section

open CategoryTheory Rep Representation
-- `ContinuousCohomology.fixedRep` was retired in favour of Mathlib's
-- `Rep.quotientToInvariants` (TechDebt.md §C4; the `fixedRep` row of
-- tasks/sources/retirement_map.json).  Each `fixedRep X U` of the ported source
-- is therefore spelled `Rep.quotientToInvariants X U` below: the same term.

namespace ClassFieldTheory

variable {k : Type} [CommRing k] {G : Type} [Group G]

/-- `A_N`, the `N`-coinvariants of `A` as a `G ⧸ N`-representation. -/
noncomputable abbrev coinvariantsRep (A : Rep k G) (N : Subgroup G) [N.Normal] :
    Rep k (G ⧸ N) :=
  Rep.quotientToCoinvariants A N

variable (A : Rep k G) (N : Subgroup G) [N.Normal]

/-- The coinvariants projection `A → A_N` as a `k`-linear map, taken from the
representation morphism `Rep.toCoinvariantsMkQ`. -/
noncomputable abbrev coinvMk : A.V →ₗ[k] (coinvariantsRep A N).V :=
  (Rep.toCoinvariantsMkQ A N).hom.toLinearMap

theorem coinvMk_apply (x : A.V) :
    coinvMk A N x = Coinvariants.mk (A.ρ.comp N.subtype) x := rfl

/-- For `s ∈ N` the coinvariants projection is `A.ρ s`-invariant:
`mk (A.ρ s x) = mk x`. -/
theorem coinvMk_rho (s : G) (hs : s ∈ N) (x : A.V) :
    coinvMk A N (A.ρ s x) = coinvMk A N x := by
  rw [coinvMk_apply, coinvMk_apply]
  refine (Coinvariants.mk_eq_iff _).2 ?_
  simpa using Coinvariants.sub_mem_ker (ρ := A.ρ.comp N.subtype) ⟨s, hs⟩ x

/-- Precomposition with the coinvariants projection sends `(A_N)* → A*` and lands
in the `N`-invariant functionals: `φ ∘ mk` is `N`-invariant. -/
theorem comp_coinvMk_mem_invariants
    (φ : (coinvariantsRep A N).V →ₗ[k] (Rep.trivial k (G ⧸ N) k).V) :
    (φ ∘ₗ coinvMk A N) ∈
      invariants (((Rep.ihom A).obj (Rep.trivial k G k)).ρ.comp N.subtype) := by
  intro s
  refine LinearMap.ext fun x => ?_
  -- `((A*).ρ s) (φ ∘ mk) = (φ ∘ mk) ∘ A.ρ s⁻¹`, and `mk (A.ρ s⁻¹ x) = mk x`.
  -- (`change`, not `show`: the restatement is definitional, `linter.style.show`.)
  change φ (coinvMk A N (A.ρ (s : G)⁻¹ x)) = φ (coinvMk A N x)
  rw [coinvMk_rho A N (s : G)⁻¹ (N.inv_mem s.property) x]

/-- The forward `k`-linear map `(A_N)* → (A*)^N`, `φ ↦ φ ∘ mk` (corestricted to
the `N`-invariant functionals). -/
noncomputable def dualCoinvToFixed :
    ((Rep.ihom (coinvariantsRep A N)).obj (Rep.trivial k (G ⧸ N) k)).V →ₗ[k]
      ↑(invariants (((Rep.ihom A).obj (Rep.trivial k G k)).ρ.comp N.subtype)) :=
  (LinearMap.lcomp k k (coinvMk A N)).codRestrict
    (invariants (((Rep.ihom A).obj (Rep.trivial k G k)).ρ.comp N.subtype))
    (comp_coinvMk_mem_invariants A N)

-- A transparent wrapper: the codRestriction of the known linear map
-- `LinearMap.lcomp k k (coinvMk A N)` along `comp_coinvMk_mem_invariants`;
-- `dualCoinvToFixed_coe` is its API lemma.  Tagged `implicit_reducible` so that unfolding
-- it is not a seam (PORT_STANDARD.md rule 2).
attribute [implicit_reducible] dualCoinvToFixed

@[simp]
theorem dualCoinvToFixed_coe
    (φ : ((Rep.ihom (coinvariantsRep A N)).obj (Rep.trivial k (G ⧸ N) k)).V) :
    ((dualCoinvToFixed A N φ : ↑((Rep.ihom A).obj (Rep.trivial k G k))) : A.V →ₗ[k] k)
      = (φ : (coinvariantsRep A N).V →ₗ[k] k) ∘ₗ coinvMk A N :=
  rfl

/-- `dualCoinvToFixed` is bijective: precomposition with the surjection `mk` is
injective, and every `N`-invariant functional factors through `mk`. -/
theorem dualCoinvToFixed_bijective : Function.Bijective (dualCoinvToFixed A N) := by
  constructor
  · intro φ ψ h
    apply Coinvariants.hom_ext
    have h2 := congrArg
      (fun z : (Rep.quotientToInvariants ((Rep.ihom A).obj (Rep.trivial k G k)) N).V =>
        ((z : ↑((Rep.ihom A).obj (Rep.trivial k G k))) : A.V →ₗ[k] k)) h
    simp only [dualCoinvToFixed_coe] at h2
    exact h2
  · -- Pin `f` at the canonical carrier `A.V →ₗ[k] k` (only `default`-defeq to the
    -- `ihom` carrier) so that `f a` and the lemmas below elaborate.
    rintro ⟨(f : A.V →ₗ[k] k), hf⟩
    -- `f` is `N`-invariant, hence factors through the coinvariants.
    have hlift : ∀ s : N, (f : A.V →ₗ[k] k) ∘ₗ (A.ρ.comp N.subtype) s = (f : A.V →ₗ[k] k) := by
      intro s
      -- `((A*).ρ s⁻¹) f = f` is *definitionally* `triv ∘ f ∘ A.ρ (↑s⁻¹)⁻¹ = f`
      -- (`Rep.ihom_obj_ρ_apply` is `rfl`); evaluate at `a` and rephrase `f` at type
      -- `A.V →ₗ[k] k`.  (Term-mode: `f` lives at the `ihom` carrier, which is only
      -- `default`-defeq to `A.V →ₗ[k] k`, so `simp`/`rw` no longer see through it.)
      refine LinearMap.ext fun a => ?_
      have hs : (f : A.V →ₗ[k] k) (A.ρ (((s⁻¹ : N) : G))⁻¹ a) = (f : A.V →ₗ[k] k) a :=
        LinearMap.congr_fun (hf s⁻¹) a
      have hg : (((s⁻¹ : N) : G))⁻¹ = (s : G) := by simp
      exact (congrArg (fun t : G => (f : A.V →ₗ[k] k) (A.ρ t a)) hg).symm.trans hs
    refine ⟨Coinvariants.lift _ (f : A.V →ₗ[k] k) hlift, ?_⟩
    apply Subtype.ext
    change ((dualCoinvToFixed A N (Coinvariants.lift _ (f : A.V →ₗ[k] k) hlift) :
        ↑((Rep.ihom A).obj (Rep.trivial k G k))) : A.V →ₗ[k] k) = (f : A.V →ₗ[k] k)
    exact (dualCoinvToFixed_coe A N _).trans (Coinvariants.lift_comp_mk _ _ hlift)

/-- `dualCoinvToFixed` is `G ⧸ N`-equivariant: it intertwines the internal-Hom
`Q`-action on `(A_N)*` with the residual `Q`-action on `(A*)^N`. -/
theorem dualCoinvToFixed_equivariant (q : G ⧸ N) :
    (dualCoinvToFixed A N) ∘ₗ ((Rep.ihom (coinvariantsRep A N)).obj
        (Rep.trivial k (G ⧸ N) k)).ρ q
      = (Rep.quotientToInvariants ((Rep.ihom A).obj (Rep.trivial k G k)) N).ρ q
        ∘ₗ (dualCoinvToFixed A N) := by
  refine QuotientGroup.induction_on q fun g => ?_
  -- Pin `φ` at the canonical carrier `(A_N).V →ₗ[k] k` (only `default`-defeq to the `ihom`
  -- carrier) so that `φ _` elaborates.
  refine LinearMap.ext fun (φ : (coinvariantsRep A N).V →ₗ[k] k) =>
    Subtype.ext (LinearMap.ext fun a => ?_)
  -- Both underlying functionals reduce *definitionally*: `dualCoinvToFixed_coe` unfolds the
  -- map, the residual invariants action is the ambient action, and the two internal-Hom
  -- actions and the trivial action unfold via `Rep.ihom_obj_ρ_apply` /
  -- `Representation.trivial_apply` (all `rfl`).  Post-bump `rw`/`simp` no longer match
  -- through the `ihom` carrier, so state the reduced goal with `change` instead.
  change φ ((coinvariantsRep A N).ρ (g : G ⧸ N)⁻¹ (coinvMk A N a))
      = φ (coinvMk A N (A.ρ g⁻¹ a))
  -- Both sides equal `φ (mk (A.ρ g⁻¹ a))`.
  have harg : (coinvariantsRep A N).ρ (g : G ⧸ N)⁻¹ (coinvMk A N a)
      = coinvMk A N (A.ρ g⁻¹ a) := by
    rw [coinvMk_apply, coinvMk_apply, ← QuotientGroup.mk_inv]
    rfl
  exact congrArg φ harg

/-- **Coefficient identification** `(A*)^N ≅ (A_N)*` as `G ⧸ N`-representations.

For a group `G`, a normal subgroup `N ⊴ G`, and a `G`-module `A`, the `N`-fixed
layer of the dual `A* = Hom_k(A, k)` is isomorphic, as a `G ⧸ N`-representation,
to the `k`-dual of the `N`-coinvariants `A_N`:
```
Rep.quotientToInvariants ((Rep.ihom A).obj (Rep.trivial k G k)) N
  ≅ (Rep.ihom (A_N)).obj (Rep.trivial k (G ⧸ N) k).
```
The isomorphism is precomposition with the coinvariants projection `A → A_N`;
faithfulness of the crux (invariants ↔ coinvariants of `A` itself) is *not*
needed here — this is the exact reformulation `(A*)^N = (A_N)*`.

Specialised to `k = ℤ` this is the ingredient `[3]` consumed by
`class-formations-8-1-1-1-2-1-1-1-2-4`. -/
-- blueprint.tex tn:nakayama-tate (trivial coefficient identification for the
-- relative `N`-fixed layer: dual of coinvariants; new theory).
noncomputable def fixedRepDualCoinvariantsIso :
    Rep.quotientToInvariants ((Rep.ihom A).obj (Rep.trivial k G k)) N
      ≅ (Rep.ihom (coinvariantsRep A N)).obj (Rep.trivial k (G ⧸ N) k) :=
  (Rep.mkIso (Representation.Equiv.mk
      (LinearEquiv.ofBijective (dualCoinvToFixed A N) (dualCoinvToFixed_bijective A N))
      (dualCoinvToFixed_equivariant A N))).symm

/-- The trivial-`ℤ` coefficient identification `(A*)^N ≅ (A_N)*` used by the
faithful relative Nakayama–Tate base, with the finiteness/freeness hypotheses of
the deliverable carried explicitly (they are not needed for the identification
itself). -/
noncomputable def fixedRepDualCoinvariantsIsoZ (A : Rep ℤ G) (N : Subgroup G) [N.Normal]
    [Module.Finite ℤ A] [Module.Free ℤ A] :
    Rep.quotientToInvariants ((Rep.ihom A).obj (Rep.trivial ℤ G ℤ)) N
      ≅ (Rep.ihom (coinvariantsRep A N)).obj (Rep.trivial ℤ (G ⧸ N) ℤ) :=
  fixedRepDualCoinvariantsIso A N

end ClassFieldTheory
