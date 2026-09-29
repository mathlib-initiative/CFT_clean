/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.RepresentationTheory.Equiv
import Mathlib.GroupTheory.Complement
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.LinearAlgebra.TensorProduct.Pi
import CFT.Foundations.CochainComplex
import CFT.Foundations.Tate

/-!
# Foundations: induced / coinduced modules `Ind_G(A)` and `Ind^H_G(A)`

For a group `G` and a `G`-module `A`, the *induced* (equivalently, for our
finite/profinite setting, coinduced) module is `Ind_G(A) = Map(G, A)`, the maps
`G → A`, with the `G`-action `(σ x)(τ) = σ · x(σ⁻¹ τ)`. More generally, for a
subgroup `H ⊆ G` and an `H`-module `A`, the induced module `Ind^H_G(A)` is the
submodule of `H`-equivariant maps `G → A`,
`{x : G → A | x(τ σ) = τ · x(σ) ∀ τ ∈ H}`, with `(ρ x)(σ) = x(σ ρ)`.
-- blueprint.tex foundations:ind (Def. 1.9)

This module defines `Ind_G(A)` and `Ind^H_G(A)` and proves the induced-module
proposition `foundations:ind-acyclic` (Prop. 1.10):

* exactness of `A ↦ Ind_G(A)` (`indFunctor_map_exact`);
* stability of `IsInduced` under restriction to a subgroup (`isInduced_res_ind`),
  under `H`-invariants for normal `H` (`isInduced_quotientToInvariants_ind`) and, for
  finite `G`, `H`-coinvariants (`isInduced_quotientToCoinvariants_ind`), under tensor
  products and `Hom` (finite `G`, except `Hom` into an induced module,
  `isInduced_ihom_ind_right`), under finite direct sums (`isInduced_biprod`) and, for
  finite `G`, arbitrary coproducts (`isInduced_of_coprod`);
* the vanishing of `Hⁿ(H, Ind_G(A))` for `n ≥ 1` over every subgroup `H`
  (`isZero_groupCohomology_ind`), of `Hₙ(H, Ind_G(A))` for `n ≥ 1` (finite `G`,
  `isZero_groupHomology_ind`), and of every Tate group `Ĥⁿ(H, Ind_G(A))` (finite `G`,
  `isZero_tateCohomology_ind`, `isZero_tateCohomology_ind_full`).

## Reuse

Per `skeleton.md` the node `foundations:ind` is `reuse: Rep.coind` /
`Rep.ind` (Mathlib `.../RepresentationTheory/Coinduced.lean`,
`.../RepresentationTheory/Induced.lean`).

* `Ind^H_G(A)` is defined as `Rep.coind H.subtype A`, the coinduction along the
  subgroup-inclusion `H.subtype : H →* G`. Mathlib's `Representation.coindV φ σ`
  is `{f : G → A | ∀ (g : H) (h : G), f (φ g * h) = σ g (f h)}`, i.e.
  `x(τ σ) = τ · x(σ)` for `τ ∈ H` — matching the blueprint equivariance — and
  the `G`-action is `(ρ • f) h₁ = f (h₁ * ρ)`, i.e. `(ρ x)(σ) = x(σ ρ)`, exactly
  the blueprint convention. No transposition is needed.

* `Ind_G(A) = Map(G, A)` is defined directly as the `G`-representation on
  `G → A` with `(σ x)(τ) = σ · x(σ⁻¹ τ)` (`CFT.Foundations.indRep` / `ind`).
  This is **not** literally `coind` of the trivial subgroup: the blueprint's
  `Ind^1_G(A|_1)` is built from `A` with *no* action on the values, whereas
  `Ind_G(A)` uses the full `G`-action on the values `A`. The two are canonically
  `G`-isomorphic (blueprint remark, `x ↦ (σ ↦ σ · x(σ⁻¹))`) but not equal; that
  isomorphism is `indIsoCoindBot`. We therefore state `Ind_G(A)`
  faithfully as `Map(G, A)` with the full action rather than as a `coind`.

## Coefficients

`Ind_G(A)`, `indFunctor` and its exactness, `IsInduced`, and the stability of induced
modules under restriction to a subgroup and under finite direct sums need only
`[Ring k]`. Everything going through Mathlib's `Rep.coind`, (co)invariants, group
(co)homology, Tate cohomology, or the tensor product / internal Hom of `Rep k G` needs
`[CommRing k]`.
-/

-- Mathlib's norm/Tate API binds `[Fintype _]` while the statements below bind `[Finite _]`;
-- the enumeration is supplied from `Fintype.ofFinite`.  Declared as a named `local instance`
-- rather than a file-level `attribute [local instance] Fintype.ofFinite`
-- (PORT_STANDARD.md rule 1); the instance term is the same `Fintype.ofFinite _`, which an
-- `instance` declaration unfolds to at reducible transparency, so the pinned instances in
-- the statements below are unchanged.
noncomputable local instance instFintypeOfFiniteInduced (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

open CategoryTheory

namespace CFT.Foundations

section IndH

variable {k : Type*} {G : Type*} [CommRing k] [Group G] (H : Subgroup G) (A : Rep k H)

/-- The induced module `Ind^H_G(A)` for a subgroup `H ⊆ G` and an `H`-module `A`:
the `H`-equivariant maps `x : G → A` with `x(τ σ) = τ · x(σ)` for `τ ∈ H`, with
the `G`-action `(ρ x)(σ) = x(σ ρ)`. Defined as the coinduction `Rep.coind`
along the subgroup inclusion `H.subtype : H →* G`.
-- blueprint.tex foundations:ind (Def. 1.9) -/
noncomputable abbrev indH : Rep k G := Rep.coind H.subtype A

end IndH

section Ind

variable {k : Type*} {G : Type*} [Ring k] [Group G]

/-- The underlying `k`-linear `G`-representation of the induced module
`Ind_G(A) = Map(G, A)` for a `G`-module `A`: the `k`-module of maps `G → A`
equipped with the `G`-action `(σ x)(τ) = σ · x(σ⁻¹ τ)`.
-- blueprint.tex foundations:ind (Def. 1.9) -/
@[implicit_reducible]
noncomputable def indRep (A : Rep k G) : Representation k G (G → A) where
  toFun σ := (A.ρ σ).compLeft G ∘ₗ LinearMap.funLeft k A (σ⁻¹ * ·)
  map_one' := by
    ext x τ
    simp
  map_mul' σ σ' := by
    ext x τ
    simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearMap.compLeft_apply,
      Function.comp_apply, LinearMap.funLeft_apply, map_mul, mul_inv_rev, mul_assoc]

@[simp]
lemma indRep_apply (A : Rep k G) (σ τ : G) (x : G → A) :
    indRep A σ x τ = A.ρ σ (x (σ⁻¹ * τ)) := rfl

/-- The induced module `Ind_G(A) = Map(G, A)` for a `G`-module `A`, as an object
of `Rep k G`, with `G`-action `(σ x)(τ) = σ · x(σ⁻¹ τ)`.

For finite `G` and commutative `k` there is a `G`-isomorphism `Ind_G(A) ≅ A ⊗ k[G]`
(`indTensorIso` in `CFT/Foundations/DimensionShift.lean`; the blueprint's `A ⊗ ℤ[G]`),
and the blueprint's `Ind^1_G(A|_1)` (coinduction of the trivial subgroup) is
canonically `G`-isomorphic to `Ind_G(A)` via `x ↦ (σ ↦ σ · x(σ⁻¹))` (`indIsoCoindBot`).
-- blueprint.tex foundations:ind (Def. 1.9) -/
@[implicit_reducible]
noncomputable def ind (A : Rep k G) : Rep k G := Rep.of (indRep A)

@[simp]
lemma ind_ρ_apply (A : Rep k G) (σ τ : G) (x : G → A) :
    (ind A).ρ σ x τ = A.ρ σ (x (σ⁻¹ * τ)) := rfl

end Ind

section Exactness

universe u

variable {k : Type*} {G : Type u} [Ring k] [Group G]

open CategoryTheory Limits

/-- The morphism `Ind_G(A) ⟶ Ind_G(B)` induced by a `G`-module map `f : A ⟶ B`,
given by post-composition on the functions `G → A`. The intertwining property is
inherited from `f`'s equivariance (`hom_comm_apply`), since the `G`-action on
`Ind_G` twists both the argument and the value uniformly.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
@[implicit_reducible]
noncomputable def indMap {A B : Rep k G} (f : A ⟶ B) : ind A ⟶ ind B :=
  Rep.ofHom <| (f.hom.toLinearMap.compLeft G).intertwiningMap_of_isIntertwiningMap
    (indRep A) (indRep B) (by
      intro σ x
      funext τ
      simp only [LinearMap.compLeft_apply, Function.comp_apply, indRep_apply,
        Rep.Hom.hom]
      exact Rep.hom_comm_apply f σ (x (σ⁻¹ * τ)))

@[simp]
lemma indMap_hom_apply {A B : Rep k G} (f : A ⟶ B) (x : G → A) (τ : G) :
    (indMap f).hom x τ = f.hom (x τ) := rfl

/-- The induction functor `A ↦ Ind_G(A) = Map(G, A)` on `Rep k G`, with action on
morphisms by post-composition.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
@[implicit_reducible]
noncomputable def indFunctor : Rep.{u} k G ⥤ Rep.{u} k G where
  obj A := ind A
  map f := indMap f
  map_id A := by
    apply Rep.hom_ext; ext x; funext τ; simp
  map_comp f g := by
    apply Rep.hom_ext; ext x; funext τ; simp

@[simp]
lemma indFunctor_obj (A : Rep k G) : (indFunctor (k := k) (G := G)).obj A = ind A := rfl

@[simp]
lemma indFunctor_map {A B : Rep k G} (f : A ⟶ B) :
    (indFunctor (k := k) (G := G)).map f = indMap f := rfl

instance : (indFunctor (k := k) (G := G)).PreservesZeroMorphisms where
  map_zero A B := by
    apply Rep.hom_ext
    ext x; funext τ
    rfl

/-- **Exactness of the induced-module functor** (blueprint foundations:ind-acyclic,
Prop. 1.10): `A ↦ Ind_G(A) = Map(G, A)` sends short exact sequences to short exact
sequences. As the blueprint says, this is "checked directly on `Map(G, -)`": a
short complex of `G`-modules is exact iff it is exact on underlying `k`-modules
(the forgetful functor `Rep k G ⥤ ModuleCat k` reflects exactness), and
`Map(G, -)` is exact on modules because kernels and images are computed pointwise
in `τ : G`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem indFunctor_map_exact (S : ShortComplex (Rep.{u} k G)) (hS : S.Exact) :
    (S.map (indFunctor (k := k) (G := G))).Exact := by
  -- Underlying-module exactness of `S`, elementwise.
  have hSmod : (S.map (forget₂ (Rep k G) (ModuleCat k))).Exact := hS.map _
  rw [ShortComplex.moduleCat_exact_iff] at hSmod
  -- Reflect exactness of the target through the faithful forgetful functor.
  apply Functor.reflects_exact_of_faithful (forget₂ (Rep k G) (ModuleCat k))
  rw [← ShortComplex.map_comp, ShortComplex.moduleCat_exact_iff]
  intro x₂ hx₂
  -- `hx₂` says `τ ↦ S.g (x₂ τ)` is the zero function; deduce it pointwise.
  have hx₂' : ∀ τ : G, S.g.hom (x₂ τ) = 0 := fun τ => congrFun hx₂ τ
  -- Choose a pointwise preimage using elementwise exactness of `S`.
  choose x₁ hx₁ using fun τ => hSmod (x₂ τ) (hx₂' τ)
  exact ⟨x₁, funext fun τ => hx₁ τ⟩

/-- The induced-module functor preserves homology; the categorical form of its
exactness (blueprint foundations:ind-acyclic, Prop. 1.10). -/
noncomputable instance : (indFunctor (k := k) (G := G)).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ indFunctor_map_exact

end Exactness

section IsInduced

variable {k : Type*} {G : Type*} [Ring k] [Group G]

/-- A `G`-module `M` is *induced* if it is `Rep k G`-isomorphic to `ind A` for
some `G`-module `A`, i.e. `M ≅ Ind_G(A)` in the blueprint's notation. This is
the hypothesis appearing in the stability clauses of `foundations:ind-acyclic`
("... is induced").
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
@[implicit_reducible]
def IsInduced (M : Rep k G) : Prop := ∃ A : Rep k G, Nonempty (M ≅ ind A)

/-- The definitional characterisation of `IsInduced` (`∃ A, Nonempty (M ≅ ind A)`),
stated as an `Iff.rfl` API lemma: it is the intended unfolding point of the
definition, so consumers destructure an `IsInduced` hypothesis through it instead of
unfolding the definition inside their own proofs (PORT_STANDARD.md rule 2,
`dashboard/definitions/CFT.Foundations.IsInduced.json`). -/
theorem isInduced_iff_exists_iso_ind {k G : Type*} [Ring k] [Group G] {M : Rep k G} :
    IsInduced M ↔ ∃ A : Rep k G, Nonempty (M ≅ ind A) :=
  Iff.rfl

/-- `Ind_G(A)` is induced, for every `G`-module `A`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
lemma isInduced_ind (A : Rep k G) : IsInduced (ind A) := ⟨A, ⟨Iso.refl _⟩⟩

/-- Being induced is preserved by `Rep k G`-isomorphism. -/
lemma IsInduced.of_iso {M N : Rep k G} (h : IsInduced M) (e : N ≅ M) : IsInduced N := by
  obtain ⟨A, ⟨f⟩⟩ := h
  exact ⟨A, ⟨e ≪≫ f⟩⟩

end IsInduced

section QuotientStability

/-!
## Quotient stability (`foundations:ind-acyclic`, quotient clause)

For a normal subgroup `H ⊴ G` and a `G`-module `A`, the `H`-invariants of the
induced module `Ind_G(A) = Map(G, A)` are induced over the quotient group
`G ⧸ H`. Concretely `(Map(G, A))^H ≅ Map(G/H, A)` as `G ⧸ H`-modules.

The `H`-invariants functor is Mathlib's `Rep.quotientToInvariants`, which
equips `A^H = Representation.invariants (ρ|_H)` with the `G ⧸ H`-action descended
from the `G`-action (valid because `H` is normal). We exhibit the explicit
`G ⧸ H`-isomorphism to `Ind_{G⧸H}(A|_triv)` (the induced module of `A` with the
*trivial* `G ⧸ H`-action on values), given on the invariants by
`x ↦ (σ̄ ↦ σ⁻¹ · x(σ))` with inverse `y ↦ (σ ↦ σ · y(σ̄))`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
-/

variable {k : Type*} {G : Type*} [CommRing k] [Group G]

/-- Elements of the `H`-invariants of `Ind_G(A)` are left-`H`-equivariant:
`x(h τ) = h · x(τ)` for every `h ∈ H`. -/
lemma indInvariants_smul_apply (A : Rep k G) (H : Subgroup G)
    (x : Representation.invariants ((ind A).ρ.comp H.subtype))
    {h : G} (hh : h ∈ H) (τ : G) :
    x.val (h * τ) = A.ρ h (x.val τ) := by
  have hx : (ind A).ρ h x.val = x.val := x.2 ⟨h, hh⟩
  have hev := congrFun hx (h * τ)
  rw [ind_ρ_apply, inv_mul_cancel_left] at hev
  exact hev.symm

/-- Well-definedness of `σ̄ ↦ σ⁻¹ · x(σ)` on cosets: for `x` in the `H`-invariants
and `σ, σ'` in the same left coset (`σ⁻¹σ' ∈ H`), the values agree. Uses
normality of `H`. -/
lemma indInvariants_liftOn_wellDefined (A : Rep k G) (H : Subgroup G) [H.Normal]
    (x : Representation.invariants ((ind A).ρ.comp H.subtype)) {σ σ' : G}
    (hrel : σ⁻¹ * σ' ∈ H) :
    A.ρ σ⁻¹ (x.val σ) = A.ρ σ'⁻¹ (x.val σ') := by
  have hconj : σ' * σ⁻¹ ∈ H := by
    have h1 := ‹H.Normal›.conj_mem _ hrel σ
    have heq : σ * (σ⁻¹ * σ') * σ⁻¹ = σ' * σ⁻¹ := by group
    rwa [heq] at h1
  have hval : x.val σ' = A.ρ (σ' * σ⁻¹) (x.val σ) := by
    have key := indInvariants_smul_apply A H x hconj σ
    have h2 : σ' * σ⁻¹ * σ = σ' := by group
    rwa [h2] at key
  rw [hval, ← Module.End.mul_apply, ← map_mul,
    show σ'⁻¹ * (σ' * σ⁻¹) = σ⁻¹ from by group]

/-- The comparison map `Map(G/H, A) → (Ind_G(A))^H`, `y ↦ (σ ↦ σ · y(σ̄))`,
landing in the `H`-invariants of `Ind_G(A)`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
@[implicit_reducible]
noncomputable def indQuotInvOfMap (A : Rep k G) (H : Subgroup G) [H.Normal] :
    ((G ⧸ H) → A) →ₗ[k] Representation.invariants ((ind A).ρ.comp H.subtype) where
  toFun y := ⟨fun σ => A.ρ σ (y σ), by
    rw [Representation.mem_invariants]
    rintro ⟨g, hg⟩
    funext τ
    change ((ind A).ρ g fun σ => A.ρ σ (y ↑σ)) τ = A.ρ τ (y ↑τ)
    have hcoset : (↑(g⁻¹ * τ) : G ⧸ H) = ↑τ := by
      rw [QuotientGroup.eq]
      have h2 := ‹H.Normal›.conj_mem g hg τ⁻¹
      have heq : τ⁻¹ * g * τ⁻¹⁻¹ = (g⁻¹ * τ)⁻¹ * τ := by group
      rwa [heq] at h2
    simp only [ind_ρ_apply, hcoset, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
  map_add' y y' := by
    apply Subtype.ext; funext σ
    change A.ρ σ ((y + y') σ) = A.ρ σ (y σ) + A.ρ σ (y' σ)
    rw [Pi.add_apply, map_add]
  map_smul' r y := by
    apply Subtype.ext; funext σ
    change A.ρ σ ((r • y) σ) = r • A.ρ σ (y σ)
    rw [Pi.smul_apply, map_smul]

/-- The descended `G ⧸ H`-action on the `H`-invariants of `Ind_G(A)`, on a coset
representative, is just the `G`-action on the underlying function. -/
lemma quotientToInvariants_ind_mk_val (A : Rep k G) (H : Subgroup G) [H.Normal]
    (σ : G) (z : Representation.invariants ((ind A).ρ.comp H.subtype)) :
    ((((ind A).ρ.quotientToInvariants H) (σ : G ⧸ H)) z).val = (ind A).ρ σ z.val :=
  rfl

/-- **Quotient stability of induced modules** (`foundations:ind-acyclic`,
quotient clause): for a normal subgroup `H ⊴ G` and a `G`-module `A`, the
`H`-invariants `Ind_G(A)^H` are induced over `G ⧸ H`. The witnessing
isomorphism identifies `(Map(G, A))^H ≅ Map(G/H, A)` as `G ⧸ H`-modules.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isInduced_quotientToInvariants_ind (A : Rep k G) (H : Subgroup G) [H.Normal] :
    IsInduced ((ind A).quotientToInvariants H) := by
  refine ⟨Rep.trivial k (G ⧸ H) A, ⟨Rep.mkIso ?_⟩⟩
  -- The comparison linear map and its bijectivity.
  have hbij : Function.Bijective (indQuotInvOfMap A H) := by
    constructor
    · intro y y' hyy
      funext q
      induction q using QuotientGroup.induction_on with
      | _ σ =>
        have hval := congrArg (fun z => z.val σ) hyy
        simp only [indQuotInvOfMap, LinearMap.coe_mk, AddHom.coe_mk] at hval
        have h3 := congrArg (A.ρ σ⁻¹) hval
        simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply] using h3
    · intro x
      refine ⟨fun q => q.liftOn' (fun σ => A.ρ σ⁻¹ (x.val σ)) ?_, ?_⟩
      · intro σ σ' hσσ'
        exact indInvariants_liftOn_wellDefined A H x (QuotientGroup.leftRel_apply.mp hσσ')
      · apply Subtype.ext; funext σ
        change A.ρ σ (A.ρ σ⁻¹ (x.val σ)) = x.val σ
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  -- Equivariance of the comparison map (stated in the `Map(G/H,A) → (…)^H` direction).
  have he : ∀ q : G ⧸ H,
      (LinearEquiv.ofBijective (indQuotInvOfMap A H) hbij) ∘ₗ
          (indRep (Rep.trivial k (G ⧸ H) A) q) =
        (((ind A).ρ.quotientToInvariants H) q) ∘ₗ
          (LinearEquiv.ofBijective (indQuotInvOfMap A H) hbij) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ σ =>
      ext y
      funext τ
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
        indQuotInvOfMap, LinearMap.coe_mk, AddHom.coe_mk,
        quotientToInvariants_ind_mk_val, ind_ρ_apply, indRep_apply, Representation.trivial_apply]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      congr 2
  -- Assemble into a `G ⧸ H`-representation equivalence, then a `Rep` isomorphism.
  exact (Representation.Equiv.mk (LinearEquiv.ofBijective (indQuotInvOfMap A H) hbij) he).symm

end QuotientStability

section SubgroupStability

universe u

variable {k G : Type u} [Ring k] [Group G]

/-- **Subgroup stability of induced modules** (blueprint
`foundations:ind-acyclic`, Prop. 1.10, subgroup clause): an induced `G`-module
is also induced over every subgroup `H ⊆ G`. Concretely,
`Res^G_H Ind_G(A) = Rep.res H.subtype (ind A)` is `H`-induced.

Proof (the blueprint's `Map(G,A) ≅ Map(H, Map(H\G, A))` decomposition, checked
directly on `Map(G,-)`): choose a right transversal `T` of `H` in `G`, giving a
bijection `G ≃ H × T` (`Subgroup.IsComplement`). Take `B` to be the `H`-module
`Map(T, A)` with `H` acting only on the values via `A.ρ|_H`. The `k`-linear map
`Φ : Map(G,A) → Map(H, Map(T,A))`, `Φ(x)(η)(t) = x(η·t)`, is a bijection with
inverse `y ↦ (g ↦ y(h_g)(t_g))` for the decomposition `g = h_g · t_g`, and it
intertwines the restricted `G`-action `(h•x)(τ) = h·x(h⁻¹τ)` with the induced
`H`-action on `ind B`. Hence `Res^G_H Ind_G(A) ≅ Ind_H(B)`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isInduced_res_ind (A : Rep.{u} k G) (H : Subgroup G) :
    IsInduced (Rep.res H.subtype (ind A)) := by
  classical
  -- A right transversal `T` of `H` in `G`, giving `G ≃ ↥H × ↥T`.
  obtain ⟨T, hT, -⟩ := H.exists_isComplement_right 1
  set e := hT.equiv with he_def
  -- The `H`-module `B = Map(T, A)`, with `H` acting only on the values via `A.ρ`.
  let B : Representation k H (T → A.V) :=
    { toFun := fun h => (A.ρ (H.subtype h)).compLeft T
      map_one' := by ext f t; simp
      map_mul' := fun h h' => by ext f t; simp [Module.End.mul_apply] }
  -- The `k`-linear bijection `Φ : Map(G,A) ≃ Map(H, Map(T,A))`, `Φ(x)(η)(t) = x(η·t)`.
  let Φ : (G → A.V) ≃ₗ[k] (H → T → A.V) :=
    { toFun := fun x η t => x ((η : G) * (t : G))
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun y g => y ⟨(e g).1, (e g).1.2⟩ (e g).2
      left_inv := fun x => by
        funext g
        change x ((((e g).1 : G)) * ((e g).2 : G)) = x g
        rw [hT.equiv_fst_mul_equiv_snd g]
      right_inv := fun y => by
        funext η t
        change y ⟨((e ((η : G) * (t : G))).1 : G), _⟩ (e ((η : G) * (t : G))).2 = y η t
        have hs : e ((η : G) * (t : G)) = (⟨(η : G), η.2⟩, t) := by
          rw [← Equiv.eq_symm_apply, hT.equiv_symm_apply]
        rw [hs] }
  -- `Φ` intertwines the restricted `G`-action with the induced `H`-action on `B`.
  have he : ∀ h : H, (Φ : (G → A.V) →ₗ[k] _).comp ((ind A).ρ.comp H.subtype h)
      = (indRep (Rep.of B) h).comp (Φ : (G → A.V) →ₗ[k] _) := by
    intro h
    ext x η t
    change A.ρ (H.subtype h) (x ((H.subtype h)⁻¹ * ((η : G) * (t : G)))) =
      (A.ρ (H.subtype h)).compLeft T
        (fun t' : T => x (((h⁻¹ * η : H) : G) * (t' : G))) t
    simp only [LinearMap.compLeft_apply]
    congr 2
    simp [mul_assoc]
  exact ⟨Rep.of B, ⟨Rep.mkIso (Representation.Equiv.mk Φ he)⟩⟩

end SubgroupStability

section Untwist

/-! The untwisting of `Ind_G(A)` is plain linear algebra on `Map(G, A)` and needs only
`[Ring k]`; the isomorphism `indIsoCoindBot` built from it goes through Mathlib's
`Rep.coind`, which requires `[CommRing k]`. -/

universe u

variable {k G : Type u} [Ring k] [Group G]

open Representation in
/-- The *untwisting* `k`-linear automorphism of `Map(G, A)`,
`x ↦ (g ↦ A.ρ g (x g⁻¹))`. Its own inverse. Used to identify the induced
module `Ind_G(A)` (full `G`-action on values) with the coinduction of the
trivial subgroup (no action on values).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
noncomputable def indUntwist (A : Rep k G) : (G → A) ≃ₗ[k] (G → A) where
  toFun x g := A.ρ g (x g⁻¹)
  map_add' x y := by ext g; simp
  map_smul' c x := by ext g; simp
  invFun x g := A.ρ g (x g⁻¹)
  left_inv x := by
    ext g; simp only [inv_inv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  right_inv x := by
    ext g; simp only [inv_inv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]

open Representation in
/-- The coinduction constraint for the trivial subgroup `⊥ ≤ G` is vacuous, so
every function `G → A` lies in `coindV (⊥).subtype (Res^G_⊥ A).ρ`; that
submodule is the whole space. (`↥⊥` is a subsingleton, so the intertwining
condition is `f h = f h`.) -/
lemma coindV_bot_eq_top (A : Rep k G) :
    coindV (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A).ρ = ⊤ := by
  ext x
  simp only [Submodule.mem_top, iff_true, mem_coindV]
  intro g h
  rw [Subsingleton.elim g 1]
  simp

open Representation in
/-- The underlying `k`-linear equivalence of the untwisting isomorphism
`Ind_G(A) ≅ Coind_⊥^G(Res^G_⊥ A)`: it sends `x : G → A` to the (automatically
equivariant, since `↥⊥` is trivial) function `g ↦ A.ρ g (x g⁻¹)`. -/
noncomputable def indCoindBotEquiv (A : Rep k G) :
    (G → A) ≃ₗ[k]
      (coindV (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A).ρ) :=
  (indUntwist A).trans (Submodule.topEquiv.symm.trans
    (LinearEquiv.ofEq _ _ (coindV_bot_eq_top A).symm))

open Representation in
@[simp]
lemma indCoindBotEquiv_coe_apply (A : Rep k G) (x : G → A) (g : G) :
    (indCoindBotEquiv A x : G → A) g = A.ρ g (x g⁻¹) := rfl

end Untwist

section Acyclicity

open CategoryTheory.Limits

universe u

variable {k G : Type u} [CommRing k] [Group G]

open Representation in
/-- **Untwisting isomorphism** `Ind_G(A) ≅ Coind_⊥^G(Res^G_⊥ A)`. On values,
`x ↦ (g ↦ A.ρ g (x g⁻¹))`; this intertwines the `Ind_G` action
`(σ x) τ = A.ρ σ (x (σ⁻¹ τ))` with the coinduction right-shift action
`(σ • f) g = f (g σ)`. Since `↥(⊥ : Subgroup G)` is trivial, coinduction of
`Res^G_⊥ A` puts *no* action on the values, matching the blueprint's
`Ind^1_G(A|_1)`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
noncomputable def indIsoCoindBot (A : Rep k G) :
    ind A ≅ Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A) :=
  Rep.mkIso <| Representation.Equiv.mk (indCoindBotEquiv A) fun σ => by
    ext x g
    change (indCoindBotEquiv A (indRep A σ x) : G → A) g
      = (indCoindBotEquiv A x : G → A) (g * σ)
    rw [indCoindBotEquiv_coe_apply, indCoindBotEquiv_coe_apply, indRep_apply,
      ← Module.End.mul_apply, ← map_mul, mul_inv_rev]

/-- **Whole-group acyclicity of induced modules**: for a `G`-module `A`,
`Hⁿ(G, Ind_G(A)) = 0` for all `n ≥ 1`. Reusable helper for the general-subgroup
clause of `foundations:ind-acyclic`.

Proof: untwist `Ind_G(A) ≅ Coind_⊥^G(Res^G_⊥ A)` (`indIsoCoindBot`), transport
cohomology along `groupCohomology.functor`, apply Shapiro's lemma
(`groupCohomology.coindIso`), and use that `Hⁿ⁺¹(⊥, -) = 0` since `↥⊥` is a
subsingleton (`isZero_groupCohomology_succ_of_subsingleton`).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_groupCohomology_ind_top (A : Rep.{u} k G) (n : ℕ) :
    IsZero (groupCohomology (ind A) (n + 1)) := by
  have e1 : groupCohomology (ind A) (n + 1) ≅
      groupCohomology
        (Rep.coind (⊥ : Subgroup G).subtype (Rep.res (⊥ : Subgroup G).subtype A)) (n + 1) :=
    (groupCohomology.functor k G (n + 1)).mapIso (indIsoCoindBot A)
  have iso : groupCohomology (ind A) (n + 1) ≅
      groupCohomology (Rep.res (⊥ : Subgroup G).subtype A) (n + 1) :=
    e1 ≪≫ groupCohomology.coindIso (Rep.res (⊥ : Subgroup G).subtype A) (n + 1)
  exact (isZero_groupCohomology_succ_of_subsingleton
    (Rep.res (⊥ : Subgroup G).subtype A) n).of_iso iso

/-- **Acyclicity of induced modules** (ordinary cohomology clause): for a
`G`-module `A`, the induced module `Ind_G(A) = Map(G, A)` is cohomologically
trivial — `Hⁿ(H, Ind_G(A)) = 0` for every (closed) subgroup `H ⊆ G` and all
`n ≥ 1`. Here `Hⁿ(H, Ind_G(A))` is the group cohomology of the restriction
`Res^G_H Ind_G(A) = Rep.res H.subtype (ind A)` to `H`.

Proof: `Res^G_H Ind_G(A)` is `H`-induced (`isInduced_res_ind`), and induced modules
are acyclic over the whole group by Shapiro's lemma (`isZero_groupCohomology_ind_top`,
applied to the group `H`). The blueprint argues instead with the standard resolution
and the complex isomorphism `Xⁿ(G, Ind_G(A))^G ≅ Xⁿ(G, A)`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_groupCohomology_ind (A : Rep k G) (H : Subgroup G) (n : ℕ)
    (hn : 0 < n) :
    IsZero (groupCohomology (Rep.res H.subtype (ind A)) n) := by
  -- Write `n = m + 1` to match the `n + 1`-shape of the whole-group helper.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  -- Subgroup stability (foundations-4-2-3): `Res^G_H Ind_G(A)` is `H`-induced.
  obtain ⟨B, ⟨e⟩⟩ := isInduced_res_ind A H
  -- Transport cohomology along that `H`-iso, then apply the G-case helper at `H`.
  have iso : groupCohomology (Rep.res H.subtype (ind A)) (m + 1) ≅
      groupCohomology (ind B) (m + 1) :=
    (groupCohomology.functor k H (m + 1)).mapIso e
  exact (isZero_groupCohomology_ind_top B m).of_iso iso

/-- **Acyclicity of an induced module** (whole group): if `M` is induced then
`Hⁿ⁺¹(G, M) = 0`. Transports the whole-group vanishing `isZero_groupCohomology_ind_top`
along the defining isomorphism `M ≅ ind A`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_groupCohomology_of_isInduced {M : Rep.{u} k G} (hM : IsInduced M) (n : ℕ) :
    IsZero (groupCohomology M (n + 1)) := by
  obtain ⟨A, ⟨e⟩⟩ := hM
  exact (isZero_groupCohomology_ind_top A n).of_iso
    ((groupCohomology.functor k G (n + 1)).mapIso e)

/-- **Acyclicity of an induced module over a subgroup**: if `M` is induced then
`Hⁿ⁺¹(H, Res^G_H M) = 0` for every subgroup `H ⊆ G`. Combines subgroup-stability
of induced modules (`isZero_groupCohomology_ind`, itself using `isInduced_res_ind`)
with transport along `M ≅ ind A`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_groupCohomology_res_of_isInduced {M : Rep.{u} k G} (hM : IsInduced M)
    (H : Subgroup G) (n : ℕ) :
    IsZero (groupCohomology (Rep.res H.subtype M) (n + 1)) := by
  obtain ⟨A, ⟨e⟩⟩ := hM
  have iso : Rep.res H.subtype M ≅ Rep.res H.subtype (ind A) :=
    (Rep.resFunctor H.subtype).mapIso e
  exact (isZero_groupCohomology_ind A H (n + 1) (by omega)).of_iso
    ((groupCohomology.functor k H (n + 1)).mapIso iso)

/-- **Whole-group homology vanishing of induced modules**: for a *finite* group
`G` and a `G`-module `B`, `Hₙ(G, Ind_G(B)) = 0` for `n ≥ 1`. Reusable helper for
the general-subgroup clause of `foundations:ind-acyclic` (homology direction).

Proof (homological Shapiro): untwist `Ind_G(B) ≅ Coind_⊥^G(Res^G_⊥ B)`
(`indIsoCoindBot`); for finite `G` the trivial subgroup `⊥` has finite index, so
Mathlib's `Rep.indCoindIso` identifies `Coind_⊥^G` with `Ind_⊥^G` (= `Rep.ind`);
then `groupHomology.indIso` (Shapiro for homology) gives
`Hₙ(G, Rep.ind_⊥^G C) ≅ Hₙ(⊥, C)`, which vanishes for `n ≥ 1` since `↥⊥` is a
subsingleton (`isZero_groupHomology_succ_of_subsingleton`).

The finiteness `[Finite G]` is load-bearing: for infinite `G`, `Map(G, B)` is
coinduced but not induced and its positive homology need not vanish
(`H₁(ℤ, Map(ℤ, k)) ≅ k ≠ 0`).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_groupHomology_ind_top [Finite G] (B : Rep.{u} k G) (n : ℕ) :
    IsZero (groupHomology (ind B) (n + 1)) := by
  classical
  -- `C = Res^G_⊥ B`, the `⊥`-module underlying `B`.
  set C := Rep.res (⊥ : Subgroup G).subtype B with hC
  -- Untwist and pass coinduced → induced (finite index of `⊥`), then Shapiro.
  have iso : groupHomology (ind B) (n + 1) ≅
      groupHomology (Rep.ind (⊥ : Subgroup G).subtype C) (n + 1) :=
    (groupHomology.functor k G (n + 1)).mapIso
      (indIsoCoindBot B ≪≫ (Rep.indCoindIso C).symm)
  refine (isZero_groupHomology_succ_of_subsingleton C n).of_iso
    (iso ≪≫ groupHomology.indIso (⊥ : Subgroup G) C (n + 1))

/-- **Homology vanishing of induced modules**: for a `G`-module `A`, the induced
module `Ind_G(A) = Map(G, A)` has vanishing group *homology* in every positive
degree over every subgroup `H ⊆ G` — `Hₙ(H, Ind_G(A)) = 0` for `n ≥ 1`. Here
`Hₙ(H, Ind_G(A))` is the group homology of the restriction
`Res^G_H Ind_G(A) = Rep.res H.subtype (ind A)` to `H`.

Finiteness is load-bearing (the proof uses only that of `H`, which `[Finite G]`
supplies): homology vanishing of `Ind_G(A) = Map(G, A)` is FALSE for infinite `G`.
E.g. `G = ℤ`, `A = k` trivial, `H = ⊤`: `H₁(ℤ, Map(ℤ, k)) ≅ k ≠ 0`. Only for finite
`G` do coinduced and induced modules coincide (`Map(G, A) ≅ A ⊗ k[G]`), making them homologically
trivial; the blueprint's homology / Tate-negative vanishing clause is stated for
finite `G` only.

Proof: `Res^G_H Ind_G(A)` is `H`-induced (`isInduced_res_ind`), and induced modules
over the finite group `H` are homology-acyclic by homological Shapiro
(`isZero_groupHomology_ind_top`, applied to the group `H`).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_groupHomology_ind [Finite G] (A : Rep k G) (H : Subgroup G) (n : ℕ)
    (hn : 0 < n) :
    IsZero (groupHomology (Rep.res H.subtype (ind A)) n) := by
  -- Write `n = m + 1` to match the `n + 1`-shape of the whole-group helper.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  -- Subgroup stability (foundations-4-2-3): `Res^G_H Ind_G(A)` is `H`-induced,
  -- i.e. `≅ ind B` for some `H`-module `B`.
  obtain ⟨B, ⟨e⟩⟩ := isInduced_res_ind A H
  -- `↥H` is finite (subgroup of a finite group), so the whole-group helper applies.
  have iso : groupHomology (Rep.res H.subtype (ind A)) (m + 1) ≅
      groupHomology (ind B) (m + 1) :=
    (groupHomology.functor k H (m + 1)).mapIso e
  exact (isZero_groupHomology_ind_top B m).of_iso iso

/-- **Whole-group homology acyclicity of an induced module**: if `M` is induced
over a *finite* group `G` then `Hₙ(G, M) = 0` for `n ≥ 1`.  Homology dual of
`isZero_groupCohomology_of_isInduced`; transports the whole-group vanishing
`isZero_groupHomology_ind_top` along the defining iso `M ≅ ind A`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_groupHomology_of_isInduced [Finite G] {M : Rep.{u} k G}
    (hM : IsInduced M) (n : ℕ) : IsZero (groupHomology M (n + 1)) := by
  obtain ⟨A, ⟨e⟩⟩ := hM
  exact (isZero_groupHomology_ind_top A n).of_iso
    ((groupHomology.functor k G (n + 1)).mapIso e)

/-- **Homology acyclicity of the `N`-invariants of a restricted induced module.**
For a group `G`, a `G`-module `B`, a subgroup `K ≤ G` and a normal subgroup
`N ⊴ ↥K` of finite index, the `N`-invariants of `Res^G_K Ind_G(B)` — a `↥K ⧸ N`-module —
have vanishing group homology in every positive degree over `↥K ⧸ N`.

This is the middle-term acyclicity feeding the mono of the pushed shiftDown
connecting map (`groupHomology.mono_δ_of_isZero`, homology dimension shift over a
quotient).  Route: `Res^G_K Ind_G(B)` is `↥K`-induced (`isInduced_res_ind`); its
`N`-invariants are `↥K ⧸ N`-induced (`isInduced_quotientToInvariants_ind`); an
induced module over the finite group `↥K ⧸ N` is homology-acyclic
(`isZero_groupHomology_of_isInduced`).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
-- Only the finiteness of the quotient `↥K ⧸ N` is used (it is the group over which
-- `isZero_groupHomology_of_isInduced` is applied); neither `↥K` nor `G` need be finite. -/
theorem isZero_groupHomology_quotientToInvariants_res_ind
    (B : Rep.{u} k G) (K : Subgroup G) (N : Subgroup ↥K) [N.Normal] [Finite (↥K ⧸ N)]
    (n : ℕ) :
    IsZero (groupHomology
      ((Rep.res K.subtype (ind B)).quotientToInvariants N) (n + 1)) := by
  obtain ⟨B', ⟨e⟩⟩ := isInduced_res_ind B K
  have e2 : (Rep.res K.subtype (ind B)).quotientToInvariants N
      ≅ (ind B').quotientToInvariants N :=
    (Rep.quotientToInvariantsFunctor (k := k) N).mapIso e
  exact isZero_groupHomology_of_isInduced
    ((isInduced_quotientToInvariants_ind B' N).of_iso e2) n

/-- **Tate acyclicity of induced modules**, negative-degree clause: for a finite
group `G`, a `G`-module `A`, every subgroup `H ⊆ G` and every `m ≤ -2`, the Tate
cohomology `Ĥᵐ(H, Ind_G(A))` vanishes.

Proof: for `m ≤ -2` write `m = -(n+1)` with `n ≥ 1`; in this range Tate
cohomology agrees with group homology (`tateCohomologyIsoGroupHomology`), so
transport the homology vanishing `isZero_groupHomology_ind` across that
isomorphism.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
-- `[Finite G]` is used via `isZero_groupHomology_ind`; mathematically `[Finite H]`
-- suffices. -/
theorem isZero_tateCohomology_ind_neg [Finite G] (A : Rep k G) (H : Subgroup G)
    [Finite H] (m : ℤ) (hm : m ≤ -2) :
    IsZero (tateCohomology (Rep.res H.subtype (ind A)) m) := by
  -- Write `m = -(n+1)` with `n ≥ 1`.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -((n : ℤ) + 1) := ⟨(-m - 1).toNat, by omega⟩
  have : NeZero n := ⟨by omega⟩
  exact (isZero_groupHomology_ind A H n (by omega)).of_iso
    (tateCohomologyIsoGroupHomology (Rep.res H.subtype (ind A)) _ n rfl)

/-- **Tate acyclicity of induced modules**, positive-degree clause: for a
group `G`, a `G`-module `A`, every finite subgroup `H ⊆ G` and every `n ≥ 1`, the Tate
cohomology `Ĥⁿ(H, Ind_G(A))` vanishes.

Proof: in positive degrees Tate cohomology agrees with ordinary group cohomology
(`tateCohomologyIsoGroupCohomology`, needs `[NeZero n]`); transport the vanishing
`isZero_groupCohomology_ind` across that isomorphism.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
-- Only `[Finite H]` is needed; `G` may be infinite. -/
theorem isZero_tateCohomology_ind_pos (A : Rep k G) (H : Subgroup G)
    [Finite H] (n : ℕ) (hn : 0 < n) :
    IsZero (tateCohomology (Rep.res H.subtype (ind A)) (n : ℤ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (isZero_groupCohomology_ind A H n hn).of_iso
    (tateCohomologyIsoGroupCohomology (Rep.res H.subtype (ind A)) n)

end Acyclicity

section IndCoordinates

universe u

variable {k G : Type u} [Ring k] [Group G]

open Representation in
/-- Coordinatewise evaluation of a finite sum of elements of `Ind_G(A)`. -/
lemma ind_sum_apply {ι : Type*} (A : Rep k G) (s : Finset ι) (F : ι → (ind A)) (τ : G) :
    (∑ i ∈ s, F i) τ = ∑ i ∈ s, (F i) τ := by
  exact map_sum (LinearMap.proj (R := k) (φ := fun _ : G => A.V) τ) F s

open Representation in
/-- The `G`-action on `Ind_G(A)` sends a function supported at `1` to one
supported at `i`: `i · Pi.single 1 a = Pi.single i (i·a)`. -/
lemma ind_rho_single (A : Rep k G) [DecidableEq G] (i : G) (a : A.V) :
    (ind A).ρ i (Pi.single 1 a) = (Pi.single i (A.ρ i a) : G → A.V) := by
  funext τ
  rw [ind_ρ_apply]
  rcases eq_or_ne τ i with rfl | hτ
  · simp [inv_mul_cancel]
  · rw [Pi.single_eq_of_ne (fun he : i⁻¹ * τ = 1 => hτ (inv_mul_eq_one.1 he).symm), map_zero,
      Pi.single_eq_of_ne hτ]

open Representation in
/-- Evaluation of the norm on the induced module `Ind_G(A)` coordinatewise. -/
lemma norm_ind_apply (A : Rep k G) [Finite G] (x : G → A.V) (τ : G) :
    ((ind A).ρ.norm x) τ = ∑ g : G, A.ρ g (x (g⁻¹ * τ)) := by
  rw [Representation.norm, LinearMap.sum_apply,
    ind_sum_apply A Finset.univ (fun g => (ind A).ρ g x) τ]
  simp only [ind_ρ_apply]

end IndCoordinates

section NormAcyclicity

open CategoryTheory.Limits

universe u

variable {k G : Type u} [CommRing k] [Group G]

open Representation in
/-- On the coinvariants of the induced module `Ind_G(A)`, every class `[x]` is
represented by a function supported at `1 ∈ G`: `[x] = [Pi.single 1 (∑_g g·x(g⁻¹))]`.
This is the coinvariants side of the identification `Ind_G(A)_G ≅ A`. -/
lemma mk_eq_single_norm (A : Rep k G) [Finite G] [DecidableEq G] (x : G → A.V) :
    Coinvariants.mk (ind A).ρ x
      = Coinvariants.mk (ind A).ρ (Pi.single 1 (∑ g : G, A.ρ g (x g⁻¹))) := by
  have key : ∀ i : G, Coinvariants.mk (ind A).ρ (Pi.single i (x i))
      = Coinvariants.mk (ind A).ρ (Pi.single 1 (A.ρ i⁻¹ (x i))) := by
    intro i
    have hstep : (Pi.single i (x i) : G → A.V)
        = (ind A).ρ i (Pi.single 1 (A.ρ i⁻¹ (x i))) := by
      rw [ind_rho_single]
      congr 1
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hstep, Coinvariants.mk_self_apply]
  have combine : (∑ i : G, Pi.single (1 : G) (A.ρ i⁻¹ (x i)) : G → A.V)
      = Pi.single 1 (∑ i : G, A.ρ i⁻¹ (x i)) := by
    funext τ
    rw [Finset.sum_apply]
    simp only [Pi.single_apply]
    by_cases h : τ = 1 <;> simp [h]
  calc Coinvariants.mk (ind A).ρ x
      = Coinvariants.mk (ind A).ρ (∑ i : G, Pi.single i (x i)) :=
          congrArg (Coinvariants.mk (ind A).ρ) (Finset.univ_sum_single x).symm
    _ = ∑ i : G, Coinvariants.mk (ind A).ρ (Pi.single i (x i)) :=
          map_sum _ _ _
    _ = ∑ i : G, Coinvariants.mk (ind A).ρ (Pi.single 1 (A.ρ i⁻¹ (x i))) :=
          Finset.sum_congr rfl (fun i _ => key i)
    _ = Coinvariants.mk (ind A).ρ (∑ i : G, Pi.single 1 (A.ρ i⁻¹ (x i))) :=
          (map_sum _ _ _).symm
    _ = Coinvariants.mk (ind A).ρ (Pi.single 1 (∑ i : G, A.ρ i⁻¹ (x i))) :=
          congrArg (Coinvariants.mk (ind A).ρ) combine
    _ = Coinvariants.mk (ind A).ρ (Pi.single 1 (∑ g : G, A.ρ g (x g⁻¹))) :=
          congrArg (fun s => Coinvariants.mk (ind A).ρ (Pi.single 1 s))
            (Fintype.sum_equiv (Equiv.inv G) (fun i => A.ρ i⁻¹ (x i))
              (fun g => A.ρ g (x g⁻¹)) (fun i => by simp))

open Representation in
/-- The `k`-linear map underlying `normCoinvariantsToInvariants (ind A)`:
`Ind_G(A)_G → Ind_G(A)^G`, `[x] ↦ ∑_g g·x`. -/
@[implicit_reducible]
noncomputable def indNormLift (A : Rep k G) [Finite G] :
    Coinvariants (ind A).ρ →ₗ[k] ((ind A).ρ.invariants) :=
  Coinvariants.lift (ind A).ρ
    ((ind A).ρ.norm.codRestrict (ind A).ρ.invariants
      (fun x => (mem_invariants _ _).2 (fun g => (ind A).ρ.self_norm_apply g x)))
    (fun g => by ext x; exact (ind A).ρ.norm_self_apply g x)

open Representation in
lemma normCoinvariantsToInvariants_ind_eq (A : Rep k G) [Finite G] :
    normCoinvariantsToInvariants (ind A) = ModuleCat.ofHom (indNormLift A) := rfl

open Representation in
@[simp] lemma indNormLift_mk (A : Rep k G) [Finite G] (x : G → A.V) :
    (indNormLift A (Coinvariants.mk (ind A).ρ x)).1 = (ind A).ρ.norm x := rfl

open Representation in
/-- **Norm is an isomorphism on `Ind_G(A)`.** The underlying map of
`normCoinvariantsToInvariants (ind A)` is the bijection
`Ind_G(A)_G ≅ A ≅ Ind_G(A)^G` given by the two identifications with `A`
(coinvariants: `[x] ↦ ∑_g g·x(g⁻¹)`; invariants: `x ↦ x(1)`), under which the
norm is the identity of `A`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
lemma isIso_normCoinvariantsToInvariants_ind (A : Rep k G) [Finite G] :
    IsIso (normCoinvariantsToInvariants (ind A)) := by
  classical
  have hbij : Function.Bijective (indNormLift A) := by
    rw [Function.bijective_iff_has_inverse]
    refine ⟨fun y => Coinvariants.mk (ind A).ρ (Pi.single 1 (y.1 1)), ?_, ?_⟩
    · intro c
      induction c using Coinvariants.induction_on with
      | h x =>
        change Coinvariants.mk (ind A).ρ (Pi.single 1
            ((indNormLift A (Coinvariants.mk (ind A).ρ x)).1 1)) = Coinvariants.mk (ind A).ρ x
        rw [indNormLift_mk, norm_ind_apply]
        simp only [mul_one]
        exact (mk_eq_single_norm A x).symm
    · intro y
      apply Subtype.ext
      change (ind A).ρ.norm (Pi.single 1 (y.1 1)) = y.1
      funext τ
      rw [norm_ind_apply, Finset.sum_eq_single τ]
      · rw [inv_mul_cancel, Pi.single_eq_same]
        have hy := congrFun ((mem_invariants _ _).1 y.2 τ) τ
        rw [ind_ρ_apply, inv_mul_cancel] at hy
        exact hy
      · intro g _ hg
        rw [Pi.single_eq_of_ne (fun he : g⁻¹ * τ = 1 => hg (inv_mul_eq_one.1 he)), map_zero]
      · intro h; exact absurd (Finset.mem_univ τ) h
  rw [normCoinvariantsToInvariants_ind_eq,
    show ModuleCat.ofHom (indNormLift A)
      = (LinearEquiv.ofBijective (indNormLift A) hbij).toModuleIso.hom from rfl]
  infer_instance

/-- The definitional presentation of `CFT.Foundations.tateH0Norm` as the concrete norm
`M_G → M^G` conjugated by the degree-0 identifications, stated as an API lemma: it is the
intended unfolding point of the definition, so consumers rewrite with it instead of
unfolding `tateH0Norm` inside their own proofs (PORT_STANDARD.md rule 2,
`dashboard/definitions/CFT.Foundations.tateH0Norm.json`).  It belongs next to the
definition in `CFT/Foundations/Tate.lean`; it is stated here because that module is not
part of this contribution (see the ledger entry). -/
theorem tateH0Norm_eq_H0Iso_comp [Finite G] (A : Rep.{u} k G) :
    tateH0Norm A = (groupHomology.H0Iso A).hom ≫ normCoinvariantsToInvariants A ≫
      (groupCohomology.H0Iso A).inv := rfl

/-- **Norm is an isomorphism on induced modules.** For a finite group `G` and an
induced `G`-module `M ≅ Ind_G(A)`, the norm map `N_G : H₀(G, M) → H⁰(G, M)`
(`tateH0Norm`, i.e. `M_G → M^G`) is an isomorphism. This is the crux of the
degree-0 and degree-(-1) Tate acyclicity of induced modules: on an induced
module the norm is bijective, so both `Ĥ⁰ ≅ M^G / N M` and `Ĥ⁻¹ ≅ ₙM / I M`
vanish.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isIso_tateH0Norm_of_isInduced [Finite G] {M : Rep.{u} k G} (hM : IsInduced M) :
    IsIso (tateH0Norm M) := by
  classical
  obtain ⟨A, ⟨e⟩⟩ := hM
  have hind : IsIso (normCoinvariantsToInvariants (ind A)) :=
    isIso_normCoinvariantsToInvariants_ind A
  have hnat := normCoinvariantsToInvariants_naturality e.hom
  have hcoiso : IsIso ((Rep.coinvariantsFunctor k G).map e.hom) := inferInstance
  have hiniso : IsIso ((Rep.invariantsFunctor k G).map e.hom) := inferInstance
  have hprod : IsIso (normCoinvariantsToInvariants M
      ≫ (Rep.invariantsFunctor k G).map e.hom) := by
    rw [← hnat]; exact CategoryTheory.IsIso.comp_isIso' hcoiso hind
  have hM' : IsIso (normCoinvariantsToInvariants M) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (normCoinvariantsToInvariants M)
      ((Rep.invariantsFunctor k G).map e.hom) hiniso hprod
  rw [tateH0Norm_eq_H0Iso_comp]; infer_instance

/-- **Tate acyclicity of induced modules**, degree-0 clause: for a group
`G`, a `G`-module `A` and every finite subgroup `H ⊆ G`, the Tate cohomology
`Ĥ⁰(H, Ind_G(A))` vanishes.

Proof: `Res^G_H Ind_G(A)` is `H`-induced (`isInduced_res_ind`), so its norm map
`tateH0Norm` is an isomorphism (`isIso_tateH0Norm_of_isInduced`), hence in
particular an epimorphism, so its cokernel is zero; transport that vanishing
across the degree-0 identification `Ĥ⁰ ≅ cokernel N`
(`tateCohomologyIsoNormQuotient`).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_tateCohomology_ind_zero (A : Rep.{u} k G) (H : Subgroup G)
    [Finite H] :
    IsZero (tateCohomology (Rep.res H.subtype (ind A)) 0) := by
  have : IsIso (tateH0Norm (Rep.res H.subtype (ind A))) :=
    isIso_tateH0Norm_of_isInduced (isInduced_res_ind A H)
  exact (isZero_cokernel_of_epi (tateH0Norm (Rep.res H.subtype (ind A)))).of_iso
    (tateCohomologyIsoNormQuotient (Rep.res H.subtype (ind A)))

/-- **Tate acyclicity of induced modules**, degree-(-1) clause: for a
group `G`, a `G`-module `A` and every finite subgroup `H ⊆ G`, the Tate cohomology
`Ĥ⁻¹(H, Ind_G(A))` vanishes.

Proof: `Res^G_H Ind_G(A)` is `H`-induced (`isInduced_res_ind`), so its norm map
`tateH0Norm` is an isomorphism (`isIso_tateH0Norm_of_isInduced`), hence in
particular a monomorphism, so its kernel is zero; transport that vanishing
across the degree-(-1) identification `Ĥ⁻¹ ≅ kernel N` (`tateCohomologyNegOneIso`).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_tateCohomology_ind_negOne (A : Rep.{u} k G) (H : Subgroup G)
    [Finite H] :
    IsZero (tateCohomology (Rep.res H.subtype (ind A)) (-1)) := by
  have : IsIso (tateH0Norm (Rep.res H.subtype (ind A))) :=
    isIso_tateH0Norm_of_isInduced (isInduced_res_ind A H)
  exact (isZero_kernel_of_mono (tateH0Norm (Rep.res H.subtype (ind A)))).of_iso
    (tateCohomologyNegOneIso (Rep.res H.subtype (ind A)))

/-- **Tate acyclicity of induced modules** (finite `G`): for a finite group `G`
and a `G`-module `A`, the induced module `Ind_G(A) = Map(G, A)` is Tate-acyclic
over every subgroup `H ⊆ G` — `Ĥⁿ(H, Ind_G(A)) = 0` for all `n ∈ ℤ`.

Proof: split on `n` and apply `isZero_tateCohomology_ind_neg` (`n ≤ -2`),
`isZero_tateCohomology_ind_negOne`, `isZero_tateCohomology_ind_zero` or
`isZero_tateCohomology_ind_pos` (`n ≥ 1`).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
-- `[Finite G]` is used via `isZero_tateCohomology_ind_neg` (hence
-- `isZero_groupHomology_ind`); mathematically `[Finite H]` suffices. -/
theorem isZero_tateCohomology_ind [Finite G] (A : Rep k G) (H : Subgroup G)
    [Finite H] (n : ℤ) :
    IsZero (tateCohomology (Rep.res H.subtype (ind A)) n) := by
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  · -- `n < 0`: either `n = -1` or `n ≤ -2`.
    rcases eq_or_lt_of_le (by omega : n ≤ -1) with hone | hlt
    · subst hone; exact isZero_tateCohomology_ind_negOne A H
    · exact isZero_tateCohomology_ind_neg A H n (by omega)
  · subst hzero; exact isZero_tateCohomology_ind_zero A H
  · -- `n ≥ 1`: write `n = (m : ℤ)` with `0 < m`.
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    exact isZero_tateCohomology_ind_pos A H m (by exact_mod_cast hpos)

/-- **Whole-group Tate-acyclicity of induced modules** (finite `G`): for every
`n ∈ ℤ`, `Ĥⁿ(G, Ind_G(A)) = 0`. This is the `H = G` form of
`isZero_tateCohomology_ind`, assembled from the whole-group group-cohomology and
group-homology vanishing (`isZero_groupCohomology_ind_top`,
`isZero_groupHomology_ind_top`) and the norm-isomorphism
`isIso_tateH0Norm_of_isInduced` in degrees `0` and `-1`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_tateCohomology_ind_full [Finite G] (A : Rep.{u} k G) (n : ℤ) :
    IsZero (tateCohomology (ind A) n) := by
  have hnorm : IsIso (tateH0Norm (ind A)) :=
    isIso_tateH0Norm_of_isInduced (isInduced_ind A)
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  · rcases eq_or_lt_of_le (show n ≤ -1 by omega) with hone | hlt
    · subst hone
      exact (isZero_kernel_of_mono (tateH0Norm (ind A))).of_iso
        (tateCohomologyNegOneIso (ind A))
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -(((j : ℤ) + 1) + 1) :=
        ⟨(-n - 2).toNat, by omega⟩
      have : NeZero (j + 1) := ⟨by omega⟩
      exact (isZero_groupHomology_ind_top A j).of_iso
        (tateCohomologyIsoGroupHomology (ind A) _ (j + 1) (by push_cast; ring))
  · subst hzero
    exact (isZero_cokernel_of_epi (tateH0Norm (ind A))).of_iso
      (tateCohomologyIsoNormQuotient (ind A))
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ((j + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have : NeZero (j + 1) := ⟨by omega⟩
    exact (isZero_groupCohomology_ind_top A j).of_iso
      (tateCohomologyIsoGroupCohomology (ind A) (j + 1))

/-- **Induced modules are Tate-acyclic** (whole group): if `M` is induced then
every Tate group `Ĥⁿ(G, M)` vanishes. Transports `isZero_tateCohomology_ind_full`
along the defining isomorphism `M ≅ Ind_G(A)`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
theorem isZero_tateCohomology_of_isInduced [Finite G] {M : Rep.{u} k G} (hM : IsInduced M)
    (n : ℤ) : IsZero (tateCohomology M n) := by
  obtain ⟨A, ⟨e⟩⟩ := hM
  exact (isZero_tateCohomology_ind_full A n).of_iso ((tateCohomologyFunctor n).mapIso e)

end NormAcyclicity

section TensorHomStability

open MonoidalCategory

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **Projection-formula isomorphism** `Ind_G(A) ⊗ B ≅ Ind_G(A ⊗ B)` (finite `G`).

Because `ind`/`indRep` carries the *full* `G`-action on the values
(`(σ x)(τ) = σ · x(σ⁻¹τ)`, see `ind_ρ_apply`), no twist on `B` is needed: the map is
the *untwisted* natural map `(x ⊗ b)(σ) = x(σ) ⊗ b`, i.e. Mathlib's
`TensorProduct.piLeft`, which is a `k`-linear equivalence because `G` is finite
(finite products commute with `⊗`). It is checked `G`-equivariant: on `x ⊗ b` at `τ`
both sides are `A.ρ g (x (g⁻¹τ)) ⊗ B.ρ g b`. (With the blueprint's trivial-on-values
convention the twist `(x ⊗ b)(σ) = x(σ) ⊗ σ⁻¹·b` would appear; here the full action
absorbs it.) The same iso is re-exposed as `indTensorRightIso` in
`CFT/Foundations/DimensionShift.lean`, with the `@[simp]` pointwise lemma
`indTensorRightIso_hom_tmul`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10),
-- foundations:ind-tensor-finite (Remark) -/
noncomputable def indTensorFirstIso [Finite G] (A B : Rep.{u} k G) :
    ind A ⊗ B ≅ ind (A ⊗ B) := by
  classical
  -- The untwisted projection-formula equivalence `Map(G,A) ⊗ B ≅ Map(G, A ⊗ B)`,
  -- an iso because `G` is finite (`TensorProduct.piLeft`).
  let E : TensorProduct k (G → A.V) B.V ≃ₗ[k] (G → TensorProduct k A.V B.V) :=
    TensorProduct.piLeft k B.V (fun _ : G => A.V)
  have hE : ∀ (x : G → A.V) (b : B.V) (τ : G), E (x ⊗ₜ[k] b) τ = x τ ⊗ₜ[k] b := by
    intro x b τ
    simp [E, TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      LinearEquiv.piCongrRight_apply]
  -- `E` intertwines the tensor `G`-action with the induced action on `ind (A ⊗ B)`.
  -- We use `(indRep A).tprod B.ρ` (defeq to `(ind A ⊗ B).ρ`) so all module types are
  -- literally `G → A.V`, avoiding `↑(ind A)`-vs-`(G → A.V)` unfolding friction.
  have he : ∀ g : G,
      (E : TensorProduct k (G → A.V) B.V →ₗ[k] _) ∘ₗ ((indRep A).tprod B.ρ) g =
        (indRep (A ⊗ B) g) ∘ₗ (E : TensorProduct k (G → A.V) B.V →ₗ[k] _) := by
    intro g
    refine TensorProduct.ext' fun x b => ?_
    funext τ
    -- Both sides reduce to `A.ρ g (x (g⁻¹τ)) ⊗ B.ρ g b`.
    -- The ascription `(E : … →ₗ[k] _)` above has a metavariable codomain, so the
    -- `CoeHead` path (`LinearMap.instCoeToLinearMap`, needing `LinearMapClass F R M₁ ?M₂`)
    -- is not taken and Lean falls back to `LinearEquiv.instCoe = ⟨toLinearMap⟩`.
    -- `LinearEquiv.coe_coe` is stated for the `SemilinearMapClass.semilinearMap` spelling
    -- and so does not fire; `LinearEquiv.coe_toLinearMap` is the one that reaches `⇑E`.
    -- Unfold `E` the same way `hE` is proved, so the coercion spelling in the goal
    -- does not matter; both sides then reduce to `A.ρ g (x (g⁻¹ τ)) ⊗ₜ B.ρ g b`.
    simp [E, TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      LinearEquiv.piCongrRight_apply, LinearMap.comp_apply,
      Representation.tprod_apply, TensorProduct.map_tmul, indRep_apply]
  -- Assemble into a `Rep k G`-isomorphism `ind A ⊗ B ≅ ind (A ⊗ B)`.
  exact Rep.mkIso (Representation.Equiv.mk E he)

/-- **Projection-formula isomorphism, second factor (finite `G`)**:
`A ⊗ Ind_G(B) ≅ Ind_G(A ⊗ B)`, obtained from `indTensorFirstIso` and the
braiding of the symmetric monoidal structure on `Rep k G`. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
noncomputable def indTensorSecondIso [Finite G] (A B : Rep.{u} k G) :
    A ⊗ ind B ≅ ind (A ⊗ B) :=
  β_ A (ind B) ≪≫ indTensorFirstIso B A ≪≫ indFunctor.mapIso (β_ B A)

/-- **Tensor-stability of induced modules (finite `G`)**: for finite `G`,
`A ⊗ B` is induced as soon as one factor is. Since the monoidal structure on
`Rep k G` is symmetric it suffices to treat the case where the first factor is
`Ind_G(A) = Map(G, A)` (the other case is `isInduced_tensor_ind`); the content is the
projection-formula `G`-isomorphism `indTensorFirstIso : Map(G,A) ⊗ B ≅ Map(G, A ⊗ B)`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10),
-- foundations:ind-tensor-finite (Remark)

BLUEPRINT (reconciled by `foundations-4-2-5-4`, upstream amendment
`foundations:ind-tensor-finite`): the blueprint's induced module
(`foundations:ind`, Def. 1.9) is `Map(G,A) = ` the **continuous** maps `G → A`
for *profinite* `G` and *discrete* `A`; continuity/compactness is exactly what
makes the blueprint's projection-formula map `Map(G,A) ⊗ B → Map(G,A⊗B)`,
`(x ⊗ b)(σ) = x(σ) ⊗ σ⁻¹·b`, an isomorphism (a continuous `G → A⊗B` factors
through a finite quotient). The Lean model `ind`/`indRep` here uses **all** maps
`G → A` (no topology — the abstract engine has none on `G`), and for that
all-maps model the projection map is an isomorphism when `G` is finite
(finite (co)products commute with `⊗`) or `B` is dualizable, but is **not**
surjective for infinite `G` with infinite `B`: a function `σ ↦ a ⊗ c(σ)` with
`c : G → B` spanning infinitely many directions is not a finite sum
`Σ x_j(σ) ⊗ b_j`. The clause is therefore stated for finite `G` — the
generality that holds in every model and suffices for every downstream use (the
Tate machinery over finite `G`), matching the Hom clause. `[Finite G]` is required
by the proof: `indTensorFirstIso` needs `G` finite. -/
theorem isInduced_ind_tensor [Finite G] (A B : Rep.{u} k G) : IsInduced (ind A ⊗ B) :=
  (isInduced_ind (A ⊗ B)).of_iso (indTensorFirstIso A B)

/-- **Tensor-stability, second factor (finite `G`)**: for finite `G`,
`B ⊗ Ind_G(A)` is induced. Follows from `isInduced_ind_tensor` and the symmetry
`B ⊗ ind A ≅ ind A ⊗ B` of the monoidal structure on `Rep k G`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10),
-- foundations:ind-tensor-finite (Remark)
-- `[Finite G]` is required (the projection formula `indTensorFirstIso` needs `G` finite). -/
theorem isInduced_tensor_ind [Finite G] (A B : Rep.{u} k G) : IsInduced (B ⊗ ind A) :=
  (isInduced_ind_tensor A B).of_iso (β_ B (ind A))

/-- **Named concrete Hom-out-of-induced iso.** For finite `G`, the explicit
`G`-module isomorphism `Hom(Ind_G(A), B) ≅ Ind_G(Hom(A, B))` underlying
`isInduced_ihom_ind_left`. This factors the `fwd`/`bwd`/`e`/`key` construction
out into a named, reusable definition (e.g. as the middle component of a
short-complex iso). The target `ind ((Rep.ihom A).obj B)` is the same object as
`(indFunctor).obj ((Rep.ihom A).obj B)` (defeq, see `indFunctor_obj`).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) (iii) -/
noncomputable def ihomIndLeftIso [Finite G] (A B : Rep.{u} k G) :
    (Rep.ihom (ind A)).obj B ≅ ind ((Rep.ihom A).obj B) := by
  classical
  -- Underlying `k`-linear iso `Homₖ(Map(G,A), B) ≅ Map(G, Homₖ(A,B))`.
  -- For finite `G`, `Map(G,A) = G → A` is a finite (co)product of copies of `A`,
  -- so `Hom(⊕_g A, B) ≅ ∏_g Hom(A, B)` via `φ ↦ (φ ∘ single g)_g`. We build the
  -- `k`-linear equivalence by hand (rather than via `LinearMap.lsum`) so that all
  -- module instances are the ones the representations use.
  -- Forward map `φ ↦ (τ ↦ φ ∘ₗ single τ)`.
  let fwd : ((ind A).V →ₗ[k] B.V) →ₗ[k] (G → (A.V →ₗ[k] B.V)) :=
    { toFun := fun φ τ => φ ∘ₗ LinearMap.single k (fun _ : G => A.V) τ
      map_add' := by intro φ ψ; funext τ; exact LinearMap.add_comp _ _ _
      map_smul' := by intro c φ; funext τ; exact LinearMap.smul_comp _ _ _ }
  -- Backward map `y ↦ ∑_τ (y τ) ∘ₗ proj τ`.
  let bwd : (G → (A.V →ₗ[k] B.V)) →ₗ[k] ((ind A).V →ₗ[k] B.V) :=
    { toFun := fun y => ∑ τ : G, (y τ) ∘ₗ LinearMap.proj τ
      map_add' := by
        intro y z
        -- Same proof as Mathlib's `LinearMap.lsum.map_add'`: `Pi.add_apply` first exposes
        -- the sum `y τ + z τ` that `LinearMap.add_comp` needs.
        simp only [Pi.add_apply, LinearMap.add_comp, Finset.sum_add_distrib]
      map_smul' := by
        intro c y; simp [LinearMap.smul_comp, Finset.smul_sum] }
  have hbwd : ∀ (y : G → (A.V →ₗ[k] B.V)) (x : (ind A).V),
      bwd y x = ∑ τ : G, (y τ) (x τ) := by
    intro y x
    simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
      LinearMap.comp_apply]
    rfl
  let e : ((ind A).V →ₗ[k] B.V) ≃ₗ[k] (G → (A.V →ₗ[k] B.V)) :=
    LinearEquiv.ofLinearMap fwd bwd
      (by
        -- `fwd ∘ bwd = id`
        refine LinearMap.ext fun y => ?_
        refine funext fun τ => ?_
        refine LinearMap.ext fun a => ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
        change (bwd y) (LinearMap.single k (fun _ : G => A.V) τ a) = y τ a
        rw [hbwd]
        rw [Finset.sum_eq_single τ]
        · simp [LinearMap.single_apply, Pi.single_eq_same]
        · intro ν _ hν
          simp [LinearMap.single_apply, Pi.single_eq_of_ne hν]
        · simp)
      (by
        -- `bwd ∘ fwd = id`
        refine LinearMap.ext fun φ => ?_
        refine LinearMap.ext fun x => ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
        rw [hbwd]
        change ∑ τ : G, φ (LinearMap.single k (fun _ : G => A.V) τ (x τ)) = φ x
        rw [← map_sum]
        congr 1
        simp only [LinearMap.single_apply]
        exact Finset.univ_sum_single x)
  -- The pointwise action-transport identity making `e` a `G`-isomorphism.
  have key : ∀ (g τ : G) (a : A.V),
      (ind A).ρ g⁻¹ (LinearMap.single k (fun _ : G => A.V) τ a)
        = LinearMap.single k (fun _ : G => A.V) (g⁻¹ * τ) (A.ρ g⁻¹ a) := by
    intro g τ a
    funext ν
    simp only [ind_ρ_apply, LinearMap.single_apply, Pi.single_apply]
    by_cases h : g * ν = τ
    · have hν : ν = g⁻¹ * τ := by rw [← h]; group
      simp [hν]
    · have hν : ¬ ν = g⁻¹ * τ := fun hh => h (by rw [hh]; group)
      simp [h, hν]
  refine Rep.mkIso (Representation.Equiv.mk e ?_)
  intro g
  refine LinearMap.ext fun φ => ?_
  refine funext fun τ => ?_
  refine LinearMap.ext fun a => ?_
  -- Both sides reduce (definitionally) to the following, using `fwd`/`indRep`/`linHom`.
  change B.ρ g (φ ((ind A).ρ g⁻¹ (LinearMap.single k (fun _ : G => A.V) τ a)))
      = B.ρ g (φ (LinearMap.single k (fun _ : G => A.V) (g⁻¹ * τ) (A.ρ g⁻¹ a)))
  rw [key]

/-- **Hom-stability of induced modules (finite `G`), Hom *out of* an induced
module**: for finite `G`, `Hom(Ind_G(A), B)` is induced. The content is the
`G`-isomorphism `Homₖ(Map(G,A), B) ≅ Map(G, Homₖ(A, B))` (`ihomIndLeftIso`), valid
for finite `G`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) (iii)
-- `[Finite G]` is required: `ihomIndLeftIso` identifies `Hom(⊕_G A, B) ≅ ∏_G Hom(A, B)`,
-- which needs `G` finite (the blueprint also restricts the Hom clause to finite `G`). -/
theorem isInduced_ihom_ind_left [Finite G] (A B : Rep.{u} k G) :
    IsInduced ((Rep.ihom (ind A)).obj B) :=
  -- The exhibiting `G`-module is `C = Homₖ(A, B)`, via the named iso.
  ⟨(Rep.ihom A).obj B, ⟨ihomIndLeftIso A B⟩⟩

/-- **Hom-stability of induced modules, contravariant (`Hom(-, B)`).** For finite
`G`, if `M` is an induced `G`-module then `Hom(M, B) = (Rep.ihom M).obj B` is
induced for every `G`-module `B`.

Transports the `M = Ind_G(N)` case (`isInduced_ihom_ind_left`) across the
witnessing iso `M ≅ ind N` through the contravariant precomposition maps
`MonoidalClosed.pre`, which reverse composition (`pre_map`) and preserve the
identity (`pre_id`). Single source of truth for the downstream consumers in the original (not yet
ported) development: `CFT/Triviality/HomTensor.lean` (`Hom(-, B)`-exactness
assembly) and `CFT/ClassFormations/RelativeTNCoinduced.lean` (coinduced middle-term
input of the route-1 relative dimension shift).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) (iii), transported form. -/
theorem isInduced_ihom_of_isInduced_left [Finite G] (M B : Rep.{u} k G)
    (hM : IsInduced M) : IsInduced ((Rep.ihom M).obj B) := by
  obtain ⟨N, ⟨e⟩⟩ := hM
  -- `M ≅ ind N`, so `Hom(M, B) ≅ Hom(ind N, B)`, and the latter is induced.
  refine (isInduced_ihom_ind_left N B).of_iso ?_
  refine ⟨(MonoidalClosed.pre e.inv).app B, (MonoidalClosed.pre e.hom).app B, ?_, ?_⟩
  · change (MonoidalClosed.pre e.inv).app B ≫ (MonoidalClosed.pre e.hom).app B
        = 𝟙 ((CategoryTheory.ihom M).obj B)
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · change (MonoidalClosed.pre e.hom).app B ≫ (MonoidalClosed.pre e.inv).app B
        = 𝟙 ((CategoryTheory.ihom (ind N)).obj B)
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app]

open Classical in
/-- **Explicit forward action of `ihomIndLeftIso`.** On underlying modules the
iso `Homₖ(Map(G,A), B) ≅ Map(G, Homₖ(A,B))` sends `φ` to `τ ↦ φ ∘ₗ single τ`,
i.e. the `τ`-component restricts `φ` along the coordinate inclusion `A ↪ Map(G,A)`
at `τ`. This is `rfl` from the `fwd`/`e` construction; exposed as a lemma so
downstream commuting-square computations can rewrite the middle iso concretely (e.g.
the dual dimension-shift bridge in `CFT/Cup/TateDualShiftBridge.lean` of the original,
not yet ported, development).
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) (iii) -/
lemma ihomIndLeftIso_hom_hom_apply [Finite G] (A B : Rep.{u} k G)
    (φ : (ind A).V →ₗ[k] B.V) (τ : G) :
    ((ihomIndLeftIso A B).hom.hom.toLinearMap φ) τ
      = φ ∘ₗ LinearMap.single k (fun _ : G => A.V) τ := rfl

/-- The `k`-linear transpose equivalence `Homₖ(A, Map(G,B)) ≃ₗ Map(G, Homₖ(A,B))`,
`f ↦ (τ ↦ (a ↦ f a τ))`. This is the second-variable interchange of `Hom` with a
product `Map(G, -) = ∏_G (-)`, which is an isomorphism for arbitrary index `G`
(no finiteness required): `Hom(A, ∏_τ Bτ) ≅ ∏_τ Hom(A, Bτ)`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) (iii) -/
@[implicit_reducible]
noncomputable def ihomIndRightEquiv (A B : Rep.{u} k G) :
    (A →ₗ[k] (G → B)) ≃ₗ[k] (G → (A →ₗ[k] B)) where
  toFun f := fun τ => (LinearMap.proj τ).comp f
  map_add' f g := by ext τ a; simp
  map_smul' c f := by ext τ a; simp
  invFun := LinearMap.pi
  left_inv f := by ext a τ; simp
  right_inv y := by ext τ a; simp

@[simp]
lemma ihomIndRightEquiv_apply (A B : Rep.{u} k G) (f : A →ₗ[k] (G → B)) (τ : G)
    (a : A) : ihomIndRightEquiv A B f τ a = f a τ := rfl

@[simp]
lemma ihomIndRightEquiv_symm_apply (A B : Rep.{u} k G) (y : G → (A →ₗ[k] B))
    (a : A) (τ : G) : (ihomIndRightEquiv A B).symm y a τ = y τ a := rfl

/-- **Hom-stability of induced modules, Hom *into* an induced module**:
`Hom(A, Ind_G(B))` is induced. The content is the
`G`-isomorphism `Homₖ(A, Map(G,B)) ≅ Map(G, Homₖ(A, B))`.

The iso exhibits `Hom(A, Ind_G(B)) ≅ ind (Homₖ(A,B))`; combined with
`isInduced_ind` this shows the target is induced. This half of the Hom clause
needs no finiteness of `G`: `Hom` always commutes with the product `Map(G,-)` in
its second argument.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) (iii) -/
theorem isInduced_ihom_ind_right (A B : Rep.{u} k G) :
    IsInduced ((Rep.ihom A).obj (ind B)) :=
  (isInduced_ind ((Rep.ihom A).obj B)).of_iso <|
    Rep.mkIso <| Representation.Equiv.mk (ihomIndRightEquiv A B) <| by
      intro g
      ext f τ
      refine LinearMap.ext fun a => ?_
      rfl

end TensorHomStability

section DirectSumStability

open CategoryTheory Limits

universe u

variable {k : Type*} {G : Type u} [Ring k] [Group G]

-- `Rep k G` is abelian, hence has all finite biproducts (finite direct sums).  Declared as a
-- named `local instance` rather than a file-level
-- `attribute [local instance] Limits.HasFiniteBiproducts.of_hasFiniteProducts`
-- (PORT_STANDARD.md rule 1); `HasFiniteBiproducts` is a `Prop` class, so the instance term is
-- irrelevant to the statements.
local instance instHasFiniteBiproductsRepInduced :
    Limits.HasFiniteBiproducts (Rep.{u} k G) :=
  Limits.HasFiniteBiproducts.of_hasFiniteProducts

/-- The induction functor `A ↦ Ind_G(A)` is additive: `indMap` is post-composition
by a `G`-map, hence additive in the map.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) -/
instance indFunctor_additive : (indFunctor (k := k) (G := G)).Additive where
  map_add {A B f g} := by
    apply Rep.hom_ext
    ext x
    funext τ
    simp only [indFunctor_map]
    rfl

set_option linter.unusedFintypeInType false in
/-- **Stability of `IsInduced` under finite direct sums.** For an index type `ι`
with `[Fintype ι]` and a family `M : ι → Rep k G` of induced modules, the
biproduct (finite direct sum) `⨁ i, M i` is induced.

Route: `indFunctor` is additive, hence preserves finite biproducts
(`Functor.mapBiproduct`), giving `ind (⨁ i, A i) ≅ ⨁ i, ind (A i)`. Choosing
isomorphisms `M i ≅ ind (A i)` and combining via `biproduct.mapIso` exhibits
`⨁ i, M i` as `≅ ind (⨁ i, A i)`, so `isInduced_ind` finishes.

Note on generality: this is the *finite direct sum* (biproduct) version over a
`Fintype ι`. It requires **no** finiteness on `G` — for a finite index set the
coproduct is a finite product, which commutes with the product-like
`ind A = (G → A)` for every `G`. The `[Finite G]` restriction in the blueprint
remark is only needed for direct sums over *infinite* index sets (arbitrary
coproducts), which are `isInduced_of_coprod` below. The consumer
(`triviality-3-1-3-1-2`), building `V = ⊕_{basis A^G} 𝔽_p[G]`, uses this finite
biproduct form.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) / triviality:p-elementary -/
theorem isInduced_biprod {ι : Type} [Fintype ι] {M : ι → Rep.{u} k G}
    (hM : ∀ i, IsInduced (M i)) : IsInduced (⨁ M) := by
  classical
  choose A hA using hM
  -- `biproduct.mapIso` from the chosen `M i ≅ ind (A i)`, then
  -- `ind (⨁ A) ≅ ⨁ (ind (A i))` (additivity of `indFunctor`) reversed.
  refine (isInduced_ind (⨁ A)).of_iso
    (biproduct.mapIso (fun i => (hA i).some) ≪≫
      ((indFunctor (k := k) (G := G)).mapBiproduct A).symm)

end DirectSumStability

section ArbitraryIndexCoprod

open CategoryTheory Limits

universe u

section

variable {k G : Type u} [Ring k] [Monoid G]

/-- `Rep k G` is cocomplete for arbitrary (`u`-small) coproducts: transport the
coproducts of `Action (ModuleCat k) G` across the equivalence
`Rep k G ≃ Action (ModuleCat k) G`. Provided as a (global) instance so that
`∐ (M : ι → Rep k G)` elaborates for an arbitrary index type `ι : Type u` (any ring
`k`, any monoid `G`). -/
instance repHasCoproductsOfShape (J : Type u) :
    Limits.HasCoproductsOfShape J (Rep.{u} k G) :=
  Adjunction.hasColimitsOfShape_of_equivalence (Rep.RepToAction k G)

end

variable {k G : Type u} [CommRing k] [Group G]

/-- **Untwisting, natural version.** The induction functor `indFunctor`
(`A ↦ Ind_G(A) = Map(G,A)`, full `G`-action on values) is naturally isomorphic
to `Res^G_⊥ ⋙ Coind_⊥^G`, i.e. `A ↦ Coind_⊥^G(Res^G_⊥ A)`. Pointwise this is the
untwisting isomorphism `indIsoCoindBot`, `x ↦ (g ↦ A.ρ g (x g⁻¹))`.

This is the functorial packaging that lets us transport colimit-preservation:
`Rep.resFunctor` is a left adjoint (`resCoindAdjunction`), and — because `⊥` has
finite index in a finite group — so is `Rep.coindFunctor ⊥.subtype`
(`coindResAdjunction`); hence their composite preserves all colimits, and via
this natural iso so does `indFunctor` (for finite `G`).
-- blueprint.tex foundations:ind-acyclic / triviality:p-elementary -/
noncomputable def indFunctorIsoResCoindBot :
    indFunctor.{u} (k := k) (G := G) ≅
      Rep.resFunctor (⊥ : Subgroup G).subtype ⋙
        Rep.coindFunctor k (⊥ : Subgroup G).subtype :=
  NatIso.ofComponents (fun A => indIsoCoindBot A) <| by
    intro A B f
    apply Rep.hom_ext
    ext x
    apply Subtype.ext
    funext g
    simp only [Functor.comp_map, indFunctor_map, Rep.coindFunctor_map, Rep.hom_comp,
      indIsoCoindBot]
    exact (Rep.hom_comm_apply f g (x g⁻¹)).symm

/-- **Stability of `IsInduced` under arbitrary-index coproducts (finite `G`).**
For a finite group `G` (`[Finite G]`), an ARBITRARY index type `ι` (no
`Fintype ι`), and a family `M : ι → Rep k G` of induced modules, the categorical
coproduct `∐ i, M i` (`Limits.sigmaObj`, which exists because `Rep k G` is
cocomplete) is induced.

This is the infinite-index counterpart of `isInduced_biprod` (which is restricted
to `[Fintype ι]`). The consumer `triviality-3-1-3-1-2` builds
`V = ⊕_{i ∈ I} 𝔽_p[G]` with `I` an `𝔽_p`-basis of the possibly-infinite module
`A^G`, so `I` need not be finite.

Route (blueprint `foundations:ind-acyclic`): `ind A = Map(G, A)` is a *finite*
product over `G` (since `[Finite G]`), and finite products commute with
arbitrary coproducts; concretely, `indFunctor` is (via `indFunctorIsoResCoindBot`)
naturally isomorphic to the composite of the two left adjoints
`Res^G_⊥ ⋙ Coind_⊥^G` (the latter a left adjoint precisely because `⊥` has
finite index in the finite group `G`), hence preserves the coproduct. Therefore
`ind (∐ A) ≅ ∐ i, ind (A i)` (`PreservesCoproduct.iso`); combining with the
chosen isos `M i ≅ ind (A i)` exhibits `∐ M ≅ ind (∐ A)`, and `isInduced_ind`
finishes. The `[Finite G]` hypothesis is genuinely required: for infinite `G`,
`Map(G, A)` is product-like and does NOT commute with arbitrary coproducts.
-- blueprint.tex foundations:ind-acyclic / triviality:p-elementary -/
theorem isInduced_of_coprod [Finite G] {ι : Type u} {M : ι → Rep.{u} k G}
    (hM : ∀ i, IsInduced (M i)) : IsInduced (∐ M) := by
  classical
  choose A hA using hM
  -- `⊥ ≤ G` has finite index (finite group), making `Coind_⊥^G` a left adjoint,
  -- so the composite `Res^G_⊥ ⋙ Coind_⊥^G` preserves colimits.
  have : (⊥ : Subgroup G).FiniteIndex := inferInstance
  have : PreservesColimitsOfShape (Discrete ι)
      (Rep.resFunctor (⊥ : Subgroup G).subtype ⋙
        Rep.coindFunctor k (⊥ : Subgroup G).subtype) := inferInstance
  -- Transport preservation along the untwisting natural iso to `indFunctor`.
  have : PreservesColimitsOfShape (Discrete ι) (indFunctor.{u} (k := k) (G := G)) :=
    preservesColimitsOfShape_of_natIso indFunctorIsoResCoindBot.symm
  -- `ind (∐ A) ≅ ∐ i, ind (A i)`.
  have hpre : (indFunctor.{u} (k := k) (G := G)).obj (∐ A) ≅
      ∐ fun i => (indFunctor.{u} (k := k) (G := G)).obj (A i) :=
    PreservesCoproduct.iso (indFunctor.{u} (k := k) (G := G)) A
  refine (isInduced_ind (∐ A)).of_iso ?_
  exact Sigma.mapIso (fun i => (hA i).some) ≪≫ hpre.symm

end ArbitraryIndexCoprod

section QuotientStabilityCoinvariants

/-!
## Quotient stability, coinvariants/homology side (`foundations:ind-acyclic`)

Dual to `isInduced_quotientToInvariants_ind`: for a normal subgroup `H ⊴ G` and a
`G`-module `A`, the `H`-*coinvariants* of the induced module
`Ind_G(A) = Map(G, A)` are again induced over the quotient group `G ⧸ H`.
Concretely `(Map(G, A))_H ≅ Map(G/H, A)` as `G ⧸ H`-modules.

Unlike the invariants side, this requires `[Finite G]`: the `H`-coinvariants of
an `H`-induced module are computed by a *norm/averaging* over each `H`-coset,
which needs the cosets to be finite. (For infinite `H` the coinvariants of
`Map(H, A)` are genuinely different from `A`, so the stated witnessing
isomorphism fails; the finite case is exactly what the Tate-cohomology consumers
need.)

The comparison map is `φ : Map(G, A) → Map(G/H, A)`,
`φ(x)(q) = ∑_{τ ∈ q} τ⁻¹ · x(τ)` (coset-summed *descent* `d(x)(τ) = τ⁻¹·x(τ)`),
which is `H`-invariant hence factors through the coinvariants; its inverse is
the single-representative section `y ↦ [ τ ↦ (τ = out(τ̄)) ? τ·y(τ̄) : 0 ]`.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) (coinvariants clause)
-/

open Representation

section

variable {k : Type*} {G : Type*} [Ring k] [Group G]

/-- Left multiplication by an element of a normal subgroup `H` fixes the coset in
`G ⧸ H`: `↑(h * τ) = ↑τ` for `h ∈ H`. -/
lemma coe_mul_mem_left {H : Subgroup G} [hN : H.Normal] {h : G} (hh : h ∈ H) (τ : G) :
    ((h * τ : G) : G ⧸ H) = (τ : G ⧸ H) := by
  rw [QuotientGroup.eq]
  have h2 : (h * τ)⁻¹ * τ = τ⁻¹ * h⁻¹ * τ⁻¹⁻¹ := by group
  rw [h2]
  exact hN.conj_mem h⁻¹ (inv_mem hh) τ⁻¹

/-- The *descent* underlying the coinvariants comparison map: `d(x)(τ) = τ⁻¹·x(τ)`.
Not coset-invariant itself, but its sum over each `H`-coset is (`φ`, below). -/
@[implicit_reducible]
noncomputable def indDescent (A : Rep k G) (x : G → A) : G → A :=
  fun τ => A.ρ τ⁻¹ (x τ)

/-- The `H`-action on `Ind_G(A)` translates the descent's argument:
`d((ind A).ρ h x)(τ) = d(x)(h⁻¹ τ)`. This is what makes each coset-sum of the
descent `H`-invariant. -/
lemma indDescent_ind_apply (A : Rep k G) (h : G) (x : G → A) (τ : G) :
    indDescent A ((ind A).ρ h x) τ = indDescent A x (h⁻¹ * τ) := by
  change A.ρ τ⁻¹ ((ind A).ρ h x τ) = A.ρ (h⁻¹ * τ)⁻¹ (x (h⁻¹ * τ))
  rw [ind_ρ_apply, ← Module.End.mul_apply, ← map_mul,
    show τ⁻¹ * h = (h⁻¹ * τ)⁻¹ from by group]

/-- The `G`-action on a function supported at a single point:
`g · Pi.single r a = Pi.single (g r) (g·a)`. -/
lemma ind_rho_single' (A : Rep k G) [DecidableEq G] (g r : G) (a : A) :
    (ind A).ρ g (Pi.single r a) = (Pi.single (g * r) (A.ρ g a) : G → A) := by
  funext τ
  rw [ind_ρ_apply]
  rcases eq_or_ne τ (g * r) with rfl | hτ
  · rw [show g⁻¹ * (g * r) = r from by group, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hτ, Pi.single_eq_of_ne (fun he => hτ (by rw [← he]; group)),
      map_zero]

end

variable {k : Type*} {G : Type*} [CommRing k] [Group G]

set_option backward.isDefEq.respectTransparency false in
/-- **Quotient stability of induced modules, coinvariants clause**
(`foundations:ind-acyclic`, Prop. 1.10): for a finite group `G`, a normal
subgroup `H ⊴ G` and a `G`-module `A`, the `H`-coinvariants `Ind_G(A)_H` are
induced over `G ⧸ H`. The witnessing isomorphism identifies
`(Map(G, A))_H ≅ Map(G/H, A)` as `G ⧸ H`-modules.

This is the homology/coinvariants analogue of
`isInduced_quotientToInvariants_ind`; it feeds the coinvariants-side Tate-norm
bridge (`Hₙ(G/H, (ind A)_H) = 0` for `n ≥ 1`, via `isInduced_res_ind` +
`isZero_groupHomology_ind`). `[Finite G]` is required (see the module note): the
coset norm/averaging is where finiteness enters.
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10) (coinvariants clause) -/
theorem isInduced_quotientToCoinvariants_ind [Finite G]
    (A : Rep k G) (H : Subgroup G) [hN : H.Normal] :
    IsInduced ((ind A).quotientToCoinvariants H) := by
  classical
  -- The `H`-restricted representation whose coinvariants we form.
  set ρc : Representation k H (G → A) := (ind A).ρ.comp H.subtype with hρc
  -- Comparison map `φ : Map(G, A) → Map(G/H, A)`, `φ(x)(q) = ∑_{↑τ = q} d(x)(τ)`.
  let φ : (G → A) →ₗ[k] (G ⧸ H → A) :=
    { toFun := fun x q => ∑ τ : G, if (↑τ : G ⧸ H) = q then indDescent A x τ else 0
      map_add' := fun x y => by
        funext q
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        by_cases h : (↑τ : G ⧸ H) = q
        · simp only [h, ite_true, indDescent, Pi.add_apply, map_add]
        · simp [h]
      map_smul' := fun c x => by
        funext q
        simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        by_cases h : (↑τ : G ⧸ H) = q
        · simp only [h, ite_true, indDescent, Pi.smul_apply, map_smul]
        · simp [h] }
  have hφ_apply : ∀ (x : G → A) (q : G ⧸ H),
      φ x q = ∑ τ : G, if (↑τ : G ⧸ H) = q then indDescent A x τ else 0 := fun _ _ => rfl
  -- `φ` is `H`-invariant, so it factors through the coinvariants.
  have hinv : ∀ η : H, φ.comp (ρc η) = φ := by
    intro η
    refine LinearMap.ext fun x => ?_
    funext q
    refine Fintype.sum_equiv (Equiv.mulLeft ((H.subtype η : G)⁻¹))
      (fun τ => if (↑τ : G ⧸ H) = q then indDescent A ((ind A).ρ (H.subtype η) x) τ else 0)
      (fun σ => if (↑σ : G ⧸ H) = q then indDescent A x σ else 0) (fun τ => ?_)
    simp only [Equiv.coe_mulLeft, indDescent_ind_apply]
    rw [coe_mul_mem_left (h := (H.subtype η : G)⁻¹) (inv_mem η.2)]
  -- The map out of the coinvariants.
  let Lφ : Coinvariants ρc →ₗ[k] (G ⧸ H → A) := Coinvariants.lift ρc φ hinv
  -- The single-representative section, into the coinvariants.
  let ψ : (G ⧸ H → A) →ₗ[k] Coinvariants ρc :=
    { toFun := fun y => Coinvariants.mk ρc
        (fun τ => if τ = (↑τ : G ⧸ H).out then A.ρ τ (y ↑τ) else 0)
      map_add' := fun y y' => by
        rw [← map_add]
        congr 1
        funext τ
        by_cases h : τ = (↑τ : G ⧸ H).out
        · simp only [Pi.add_apply]; rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, map_add]
        · simp only [Pi.add_apply, ite_eq_right h, add_zero]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        funext τ
        by_cases h : τ = (↑τ : G ⧸ H).out
        · simp only [Pi.smul_apply]; rw [ite_eq_left h, ite_eq_left h, map_smul]
        · simp only [Pi.smul_apply, ite_eq_right h, smul_zero] }
  -- `Lφ ∘ ψ = id`: the section splits the descent.
  have hLψ : Lφ.comp ψ = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    funext q
    change (∑ τ : G, if (↑τ : G ⧸ H) = q then
            indDescent A (fun σ => if σ = (↑σ : G ⧸ H).out then A.ρ σ (y ↑σ) else 0) τ else 0)
        = y q
    rw [Finset.sum_eq_single q.out]
    · have hq : (↑(q.out) : G ⧸ H) = q := Quotient.out_eq' q
      have hmain : indDescent A
          (fun σ => if σ = (↑σ : G ⧸ H).out then A.ρ σ (y ↑σ) else 0) q.out = y q := by
        change A.ρ (q.out)⁻¹
            (if q.out = (↑(q.out) : G ⧸ H).out then A.ρ (q.out) (y ↑(q.out)) else 0) = y q
        rw [hq, ite_eq_left rfl, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply]
      rw [ite_eq_left hq, hmain]
    · intro τ _ hτ
      by_cases hτq : (↑τ : G ⧸ H) = q
      · rw [ite_eq_left hτq]
        change A.ρ τ⁻¹ (if τ = (↑τ : G ⧸ H).out then A.ρ τ (y ↑τ) else 0) = 0
        rw [ite_eq_right (show τ ≠ (↑τ : G ⧸ H).out by rw [hτq]; exact hτ), map_zero]
      · rw [ite_eq_right hτq]
    · intro h; exact absurd (Finset.mem_univ q.out) h
  -- `ψ ∘ Lφ = id`: every coinvariant class equals its single-representative form.
  have hψL : ψ.comp Lφ = LinearMap.id := by
    refine LinearMap.ext fun c => ?_
    induction c using Coinvariants.induction_on with
    | h v =>
      change Coinvariants.mk ρc
          (fun τ => if τ = (↑τ : G ⧸ H).out then A.ρ τ (φ v ↑τ) else 0)
        = Coinvariants.mk ρc v
      -- move each `Pi.single τ (v τ)` onto the coset representative `out(τ̄)`
      have single_move : ∀ τ : G, Coinvariants.mk ρc (Pi.single τ (v τ))
          = Coinvariants.mk ρc
              (Pi.single (↑τ : G ⧸ H).out
                (A.ρ (↑τ : G ⧸ H).out (indDescent A v τ))) := by
        intro τ
        set r := (↑τ : G ⧸ H).out with hr
        have hcoe : (↑r : G ⧸ H) = (↑τ : G ⧸ H) := Quotient.out_eq' _
        have hmem : r⁻¹ * τ ∈ H := QuotientGroup.eq.mp hcoe
        have hg : τ * r⁻¹ ∈ H := by
          have := hN.conj_mem (r⁻¹ * τ) hmem τ
          rwa [show τ * (r⁻¹ * τ) * τ⁻¹ = τ * r⁻¹ from by group] at this
        have hrw : Pi.single τ (v τ)
            = (ind A).ρ (τ * r⁻¹) (Pi.single r (A.ρ (r * τ⁻¹) (v τ))) := by
          rw [ind_rho_single', show (τ * r⁻¹) * r = τ from by group]
          congr 1
          rw [← Module.End.mul_apply, ← map_mul, show (τ * r⁻¹) * (r * τ⁻¹) = 1 from by group,
            map_one, Module.End.one_apply]
        rw [hrw,
          show (ind A).ρ (τ * r⁻¹) (Pi.single r (A.ρ (r * τ⁻¹) (v τ)))
            = ρc ⟨τ * r⁻¹, hg⟩ (Pi.single r (A.ρ (r * τ⁻¹) (v τ))) from rfl,
          Coinvariants.mk_self_apply]
        have harg : A.ρ (r * τ⁻¹) (v τ) = A.ρ r (indDescent A v τ) := by
          change A.ρ (r * τ⁻¹) (v τ) = A.ρ r (A.ρ τ⁻¹ (v τ))
          rw [← Module.End.mul_apply, ← map_mul]
        rw [harg]
      -- sum over `τ`, then group by coset
      have hsum : Coinvariants.mk ρc v
          = ∑ τ : G, Coinvariants.mk ρc
              (Pi.single (↑τ : G ⧸ H).out
                (A.ρ (↑τ : G ⧸ H).out (indDescent A v τ))) := by
        rw [← Finset.sum_congr rfl (fun τ _ => single_move τ), ← map_sum]
        exact congrArg (Coinvariants.mk ρc) (Finset.univ_sum_single v).symm
      -- the single-representative gathered function equals `secLift (φ v)`
      have hgather : (fun τ : G => if τ = (↑τ : G ⧸ H).out then A.ρ τ (φ v ↑τ) else 0)
          = ∑ q : G ⧸ H, Pi.single q.out (A.ρ q.out (φ v q)) := by
        funext σ
        rw [Finset.sum_apply, Finset.sum_eq_single (↑σ : G ⧸ H)]
        · by_cases h : σ = (↑σ : G ⧸ H).out
          · rw [ite_eq_left h, Pi.single_apply, ite_eq_left h, ← h]
          · rw [ite_eq_right h, Pi.single_apply, ite_eq_right h]
        · intro q _ hq
          rw [Pi.single_apply, ite_eq_right]
          intro he
          exact hq (by rw [he]; exact (Quotient.out_eq' q).symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hgather, map_sum]
      rw [hsum, ← Finset.sum_fiberwise Finset.univ (fun τ : G => (↑τ : G ⧸ H))
        (fun τ => Coinvariants.mk ρc
          (Pi.single (↑τ : G ⧸ H).out (A.ρ (↑τ : G ⧸ H).out (indDescent A v τ))))]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      -- the linear map `a ↦ [Pi.single q.out (q.out · a)]` pushing into the
      -- coset-representative slot; used to pull the coset-sum outside `mk`
      set T : (A : Type _) →ₗ[k] Coinvariants ρc :=
        (Coinvariants.mk ρc).comp
          ((LinearMap.single k (fun _ : G => (A : Type _)) q.out).comp (A.ρ q.out)) with hT
      have hTa : ∀ a : A,
          Coinvariants.mk ρc (Pi.single q.out (A.ρ q.out a)) = T a := fun _ => rfl
      rw [hφ_apply, hTa,
        show (∑ τ : G, if (↑τ : G ⧸ H) = q then indDescent A v τ else 0)
            = ∑ a ∈ Finset.univ.filter (fun a : G => (↑a : G ⧸ H) = q), indDescent A v a
          from (Finset.sum_filter _ _).symm,
        map_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [Finset.mem_filter] at ha
      rw [ha.2]
      exact (hTa (indDescent A v a)).symm
  -- Assemble the linear equivalence and check `G ⧸ H`-equivariance.
  let L : Coinvariants ρc ≃ₗ[k] (G ⧸ H → A) := LinearEquiv.ofLinearMap Lφ ψ hLψ hψL
  refine ⟨Rep.trivial k (G ⧸ H) A, ⟨Rep.mkIso (Representation.Equiv.mk L ?_)⟩⟩
  intro g
  refine LinearMap.ext fun c => ?_
  induction c using Coinvariants.induction_on with
  | h x =>
    induction g using QuotientGroup.induction_on with
    | _ σ =>
      funext q
      change φ ((ind A).ρ σ x) q
          = (indRep (Rep.trivial k (G ⧸ H) A) (↑σ) (φ x)) q
      rw [indRep_apply, Representation.trivial_apply, hφ_apply, hφ_apply]
      refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹)
        (fun τ => if (↑τ : G ⧸ H) = q then indDescent A ((ind A).ρ σ x) τ else 0)
        (fun τ => if (↑τ : G ⧸ H) = (↑σ : G ⧸ H)⁻¹ * q then indDescent A x τ else 0)
        (fun τ => ?_)
      simp only [Equiv.coe_mulLeft]
      rw [indDescent_ind_apply,
        show ((σ⁻¹ * τ : G) : G ⧸ H) = (↑σ : G ⧸ H)⁻¹ * ↑τ from by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]]
      by_cases h : (↑τ : G ⧸ H) = q
      · rw [ite_eq_left h, ite_eq_left (by rw [h])]
      · rw [ite_eq_right h, ite_eq_right (fun he => h (mul_left_cancel he))]

end QuotientStabilityCoinvariants

end CFT.Foundations
