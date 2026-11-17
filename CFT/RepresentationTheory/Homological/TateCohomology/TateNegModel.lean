/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.DiagonalHomEquivComp

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import CFT.RepresentationTheory.Homological.TateCohomology.DiagonalHomEquivComp

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Foundations: value-function model of negative-degree complete-resolution cochains

blueprint.tex `foundations:tate-def` (Def. 1.11).

A homogeneous cochain of the complete standard resolution in negative degree
`-(n+1)` (`n ≥ 1`) with coefficients in `A : Rep k G` is a `Rep`-morphism out of
the negative term `X_{-(n+1)}` of the complete resolution.  In this project the
negative half is realized by
`TateCohomology.dualStandardComplex k G : CochainComplex (Rep k G) ℕ`, whose
`n`-th term is identified with the permutation module `k[G^{n+1}] =
Rep.ofMulAction k G (Fin (n+1) → G)` by
`TateCohomology.dualStandardComplex_xIso`.  Hence such a cochain is an element
of `((dualStandardComplex k G).X n ⟶ A) ≅ (ofMulAction k G (Fin (n+1) → G) ⟶ A)
= Hom_G(k[G^{n+1}], A)`.

A `Rep`-morphism out of a permutation module `Rep.ofMulAction k G S` is freely
determined by its *equivariant value function* on the basis tuples: the map
`s ↦ f (MonoidAlgebra.single s 1)` is an element of

  `{ x : S → A // ∀ g s, x (g • s) = A.ρ g (x s) }`,

and every such value function extends uniquely (`Finsupp.linearCombination`) to a
`Rep`-morphism.  This module packages that as the `k`-linear equivalence
`Rep.ofMulActionValueEquiv` and specializes it to the negative complete-resolution
term as `TateCohomology.dualStandardComplexValueEquiv`.

## Main definitions

* `Rep.EquivariantValueFun A S` — the subtype of `G`-equivariant value functions
  `{ x : S → A // ∀ g s, x (g • s) = A.ρ g (x s) }`.
* `Rep.ofMulActionValueEquiv A S : (ofMulAction k G S ⟶ A) ≃ₗ[k]
  EquivariantValueFun A S` — the permutation-module universal property, `k`-linear.
* `TateCohomology.dualStandardComplexValueEquiv A n :
  ((dualStandardComplex k G).X n ⟶ A) ≃ₗ[k]
    Rep.EquivariantValueFun A (Fin (n+1) → G)` — the value-function description of
  a negative-degree `-(n+1)` complete-resolution cochain.
-/

@[expose] public section

open CategoryTheory Finsupp

universe u

namespace Rep

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

variable (A : Rep k G) (S : Type u) [MulAction G S]

/-- **Equivariant value functions.**  The `G`-equivariant functions
`{ x : S → A // ∀ g s, x (g • s) = A.ρ g (x s) }`.  These are exactly the value
functions (on the basis tuples) of `Rep`-morphisms out of the permutation module
`Rep.ofMulAction k G S`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
def EquivariantValueFun : Submodule k (S → A) where
  carrier := { x | ∀ (g : G) (s : S), x (g • s) = A.ρ g (x s) }
  add_mem' {x y} hx hy g s := by simp [hx g s, hy g s]
  zero_mem' g s := by simp
  smul_mem' c x hx g s := by simp [hx g s]

@[simp]
lemma mem_equivariantValueFun {x : S → A} :
    x ∈ EquivariantValueFun A S ↔ ∀ (g : G) (s : S), x (g • s) = A.ρ g (x s) :=
  Iff.rfl

variable {A S} in
/-- The equivariance of an equivariant value function, as a named lemma: consumers use it
instead of applying the membership proof `x.2` as a function, which unfolds the carrier of
`EquivariantValueFun` (a transparency seam). -/
lemma EquivariantValueFun.apply_smul (x : EquivariantValueFun A S) (g : G) (s : S) :
    (x : S → A) (g • s) = A.ρ g ((x : S → A) s) :=
  (mem_equivariantValueFun A S).1 x.2 g s

/-- **Permutation-module universal property (value-function form).**  A
`Rep`-morphism out of the permutation module `k[S] = Rep.ofMulAction k G S` is
`k`-linearly equivalent to its equivariant value function `s ↦ f (MonoidAlgebra.single s 1)`;
the inverse extends a value function by `Finsupp.linearCombination`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
noncomputable def ofMulActionValueEquiv :
    (ofMulAction k G S ⟶ A) ≃ₗ[k] EquivariantValueFun A S where
  toFun f :=
    ⟨fun s => f.hom (MonoidAlgebra.single s (1 : k)), by
      intro g s
      have h := Representation.IntertwiningMap.isIntertwining
        (ρ := (ofMulAction k G S).ρ) (σ := A.ρ) f.hom g (MonoidAlgebra.single s (1 : k))
      rwa [Representation.ofMulAction_single] at h⟩
  map_add' f₁ f₂ := by ext s; simp [Rep.add_hom]
  map_smul' c f := by ext s; simp [Rep.smul_hom]
  invFun x := homEquiv.symm <|
    (Finsupp.linearCombination k (x : S → A) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap).intertwiningMap_of_isIntertwiningMap
      (Representation.ofMulAction k G S) A.ρ (by
        intro g v
        induction v using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single s r =>
          simp only [Representation.ofMulAction_single]
          -- `coeffLinearEquiv` of a `single` is a `Finsupp.single` by `rfl`; cross it with `show`
          change Finsupp.linearCombination k (x : S → A) (Finsupp.single (g • s) r)
            = A.ρ g (Finsupp.linearCombination k (x : S → A) (Finsupp.single s r))
          rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
            map_smul, x.2 g s])
  left_inv f := by
    refine homEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    refine Representation.IntertwiningMap.ext ?_
    refine MonoidAlgebra.lhom_ext' (fun s => LinearMap.ext_ring ?_)
    change Finsupp.linearCombination k (fun s => f.hom (MonoidAlgebra.single s (1 : k)))
      (Finsupp.single s (1 : k)) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  right_inv x := by
    refine Subtype.ext (funext (fun s => ?_))
    change Finsupp.linearCombination k (x : S → A) (Finsupp.single s (1 : k)) = (x : S → A) s
    rw [Finsupp.linearCombination_single, one_smul]

/-- The value function of a `Rep`-morphism `f` out of the permutation module is
`s ↦ f (MonoidAlgebra.single s 1)`: the pointwise API of `ofMulActionValueEquiv`, which
consumers use instead of unfolding it. -/
lemma ofMulActionValueEquiv_apply_coe (f : ofMulAction k G S ⟶ A) (s : S) :
    ((ofMulActionValueEquiv A S f : EquivariantValueFun A S) : S → A) s
      = f.hom (MonoidAlgebra.single s (1 : k)) :=
  rfl

/-- The morphism recovered from an equivariant value function `x` by
`Rep.ofMulActionValueEquiv A S`'s inverse takes the basis tuple `MonoidAlgebra.single s 1` back to
the value `x s`.  This is the pointwise interface used by the reduce compatibility
lemmas.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma ofMulActionValueEquiv_symm_hom_single (x : EquivariantValueFun A S) (s : S) :
    ((ofMulActionValueEquiv A S).symm x).hom (MonoidAlgebra.single s (1 : k)) = (x : S → A) s :=
  congrArg (fun (y : EquivariantValueFun A S) => (y : S → A) s)
    ((ofMulActionValueEquiv A S).apply_symm_apply x)

/-- **Coefficient functoriality of equivariant value functions.**  A `Rep`-morphism
`φ : A ⟶ B` post-composes with a value function `x : EquivariantValueFun A S` to
give `φ.hom ∘ x : EquivariantValueFun B S`; equivariance is preserved because
`φ.hom` is `G`-intertwining.  This is the value-function-level shadow of
postcomposition `f ↦ f ≫ φ` on `Rep`-morphisms out of a permutation module
(mirroring `ofMulActionValueEquiv`).

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
def mapValueFun {A B : Rep k G} {S : Type u} [MulAction G S] (φ : A ⟶ B) :
    EquivariantValueFun A S →ₗ[k] EquivariantValueFun B S where
  toFun x :=
    ⟨fun s => φ.hom ((x : S → A) s), fun g s => by
      change φ.hom ((x : S → A) (g • s)) = B.ρ g (φ.hom ((x : S → A) s))
      rw [x.2 g s]
      exact Representation.IntertwiningMap.isIntertwining
        (ρ := A.ρ) (σ := B.ρ) φ.hom g ((x : S → A) s)⟩
  map_add' x y := by
    refine Subtype.ext (funext fun s => ?_); simp
  map_smul' c x := by
    refine Subtype.ext (funext fun s => ?_); simp

@[simp]
lemma mapValueFun_coe {A B : Rep k G} {S : Type u} [MulAction G S] (φ : A ⟶ B)
    (x : EquivariantValueFun A S) (s : S) :
    ((mapValueFun φ x : EquivariantValueFun B S) : S → B) s = φ.hom ((x : S → A) s) :=
  rfl

/-- **Naturality of `ofMulActionValueEquiv` in the coefficient.**  Post-composing
the `Rep`-morphism recovered from a value function `x` with `φ : A ⟶ B` recovers
the morphism of the transported value function `mapValueFun φ x`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma ofMulActionValueEquiv_symm_mapValueFun {A B : Rep k G} {S : Type u} [MulAction G S]
    (φ : A ⟶ B) (x : EquivariantValueFun A S) :
    (ofMulActionValueEquiv B S).symm (mapValueFun φ x)
      = (ofMulActionValueEquiv A S).symm x ≫ φ := by
  apply (ofMulActionValueEquiv B S).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Subtype.ext (funext fun s => ?_)
  rw [mapValueFun_coe, ofMulActionValueEquiv_apply_coe, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply,
    ofMulActionValueEquiv_symm_hom_single]

end Rep

namespace TateCohomology

open Rep

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Finite G] [DecidableEq G]

attribute [local instance] Fintype.ofFinite in
/-- **Value-function description of a negative-degree `-(n+1)` complete-resolution
cochain.**  A homogeneous cochain of the complete standard resolution in negative
degree `-(n+1)` with coefficients in `A : Rep k G` is an element of
`((dualStandardComplex k G).X n ⟶ A)`; via the degreewise identification
`dualStandardComplex_xIso : (dualStandardComplex k G).X n ≅ ofMulAction k G
(Fin (n+1) → G)` and the permutation-module universal property
`Rep.ofMulActionValueEquiv`, it corresponds `k`-linearly to its equivariant value
function `{ x : (Fin (n+1) → G) → A // ∀ g τ, x (g • τ) = A.ρ g (x τ) }`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
noncomputable def dualStandardComplexValueEquiv (A : Rep k G) (n : ℕ) :
    ((dualStandardComplex k G).X n ⟶ A) ≃ₗ[k]
      Rep.EquivariantValueFun A (Fin (n + 1) → G) :=
  (Linear.homCongr k (dualStandardComplex_xIso k G n) (Iso.refl A)) ≪≫ₗ
    Rep.ofMulActionValueEquiv A (Fin (n + 1) → G)

attribute [local instance] Fintype.ofFinite in
/-- Pointwise API of `dualStandardComplexValueEquiv`: the value function of a cochain `f` at a
tuple `c` is `f` (transported along `dualStandardComplex_xIso`) on the basis tuple
`MonoidAlgebra.single c 1`.  Consumers rewrite with it instead of unfolding the equivalence. -/
lemma dualStandardComplexValueEquiv_apply_coe (A : Rep k G) (n : ℕ)
    (f : (dualStandardComplex k G).X n ⟶ A) (c : Fin (n + 1) → G) :
    (dualStandardComplexValueEquiv A n f : (Fin (n + 1) → G) → A) c
      = (Linear.homCongr k (dualStandardComplex_xIso k G n) (Iso.refl A) f).hom
          (MonoidAlgebra.single c 1) := by
  rw [dualStandardComplexValueEquiv, LinearEquiv.trans_apply,
    Rep.ofMulActionValueEquiv_apply_coe]

open MonoidalCategory Finsupp

attribute [local instance] Fintype.ofFinite in
/-- **Self-duality of the permutation module at coinvariants (forward map).**  A
`Rep`-morphism `f : k[G^{n+1}] ⟶ A` out of the diagonal permutation module
`diagonal k G (n+1) = ofMulAction k G (Fin (n+1) → G)` maps to the class in the
coinvariants of the tensor `(A ⊗ k[G^{n+1}])_G` given by the (finite, as `G` is
finite) duality sum `∑_τ ⟦ f(e_τ) ⊗ e_τ ⟧`.

This realizes the `k`-linear duality identification
`Hom_G(X_{-(n+1)}, A) = Hom_G(dual X_n, A) ≅ (A ⊗ X_n)_G` (with `X_n = k[G^{n+1}]`
self-dual), which — unlike a bare reindexing — is the genuine content of the
negative-degree (homological) reduction.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
noncomputable def dualityCoinvMap (A : Rep k G) (n : ℕ) :
    (diagonal k G (n + 1) ⟶ A) →ₗ[k]
      ((coinvariantsTensor k G).obj A).obj (diagonal k G (n + 1)) where
  -- Sum over a MonoidAlgebra.single representative per `G`-orbit: the section `{ τ : τ 0 = 1 }`,
  -- parameterized by `y : Fin n → G` via `Fin.partialProd y` (note
  -- `(Fin.partialProd y) 0 = 1`).  Summing over ALL `τ` overcounts each orbit `|G|`
  -- times, inserting a spurious `|G|` factor and destroying injectivity over general `k`.
  toFun f := ∑ y : Fin n → G,
    coinvariantsTensorMk A (diagonal k G (n + 1))
      (f.hom (MonoidAlgebra.single (Fin.partialProd y) (1 : k))) (MonoidAlgebra.single
        (Fin.partialProd y) (1 : k))
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply, map_add,
      LinearMap.add_apply]
  map_smul' c f := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Rep.smul_hom, Representation.IntertwiningMap.smul_apply, map_smul, LinearMap.smul_apply]

omit [DecidableEq G] in
attribute [local instance] Fintype.ofFinite in
/-- The defining formula of `dualityCoinvMap`: the duality sum over the section
representatives `Fin.partialProd y`.  Consumers rewrite with this instead of unfolding the
definition. -/
lemma dualityCoinvMap_apply (A : Rep k G) (n : ℕ) (f : diagonal k G (n + 1) ⟶ A) :
    dualityCoinvMap A n f = ∑ y : Fin n → G,
      coinvariantsTensorMk A (diagonal k G (n + 1))
        (f.hom (MonoidAlgebra.single (Fin.partialProd y) (1 : k)))
        (MonoidAlgebra.single (Fin.partialProd y) (1 : k)) := rfl

/-- **`k`-linear reduce map into the inhomogeneous chains model.**  Sends an
equivariant value function `x` (the value-function description of a negative-degree
`-(n+1)` complete-resolution cochain, i.e. an element of `Hom_G(X_{-(n+1)}, A)`) to
an inhomogeneous chain in `(inhomogeneousChains A).X n = (Fin n → G) →₀ A`
(Mathlib `groupHomology.inhomogeneousChains`).

The map is the genuine `k`-linear DUALITY reduction, not an ad-hoc reindexing:
1. `Rep.ofMulActionValueEquiv A (Fin (n+1) → G) |>.symm` turns the value function
   back into the morphism `f : k[G^{n+1}] ⟶ A`;
2. `dualityCoinvMap` uses the self-duality of `X_n = k[G^{n+1}]` to land `f` in the
   tensor coinvariants `(A ⊗ k[G^{n+1}])_G`;
3. the diagonal isomorphism `Rep.diagonalSuccIsoFree k G n : k[G^{n+1}] ≅
   free k G (Fin n → G)` transports these coinvariants to `(A ⊗ free k G (Fin n → G))_G`;
4. `Rep.coinvariantsTensorFreeLEquiv A (Fin n → G)` identifies that with
   `(Fin n → G) →₀ A`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
noncomputable def reduce (A : Rep k G) (n : ℕ) :
    Rep.EquivariantValueFun A (Fin (n + 1) → G) →ₗ[k] ((Fin n → G) →₀ A) :=
  (Rep.coinvariantsTensorFreeLEquiv A (Fin n → G)).toLinearMap ∘ₗ
    (((coinvariantsTensor k G).obj A).map (Rep.diagonalSuccIsoFree k G n).hom).hom ∘ₗ
    dualityCoinvMap A n ∘ₗ
    (Rep.ofMulActionValueEquiv A (Fin (n + 1) → G)).symm.toLinearMap

/-- The codomain of `TateCohomology.reduce A n` is precisely the degree-`n` term
`(inhomogeneousChains A).X n` of Mathlib's inhomogeneous chains complex. -/
example (A : Rep k G) (n : ℕ) :
    ((Fin n → G) →₀ A) = (groupHomology.inhomogeneousChains A).X n := rfl

/-! ### Compatibility lemmas (Deliverable 1, point 3)

These are the degreewise interface consumed by the cocycle↔cycle translation and
the homology iso: they tie the `reduce` map both to the negative-degree bookkeeping
isos of the glued complete complex (`isoNeg`/`X_negSucc`) and to the underlying
duality/finsupp identification of `reduce`'s definition. -/

omit [DecidableEq G] in
attribute [local instance] Fintype.ofFinite in
/-- **(b) reduce-from-value-function agrees with the duality identification.**  The
self-duality coinvariants map `dualityCoinvMap` computed on the morphism recovered
from an equivariant value function `x` is the duality sum `∑_τ ⟦ x(τ) ⊗ e_τ ⟧`
written directly in terms of the value function.  This is the pointwise identity
underlying `reduce`'s definition.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma dualityCoinvMap_ofMulActionValueEquiv_symm (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    dualityCoinvMap A n ((Rep.ofMulActionValueEquiv A (Fin (n + 1) → G)).symm x)
      = ∑ y : Fin n → G,
          coinvariantsTensorMk A (diagonal k G (n + 1))
            ((x : (Fin (n + 1) → G) → A) (Fin.partialProd y))
            (MonoidAlgebra.single (Fin.partialProd y) (1 : k)) := by
  rw [dualityCoinvMap_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Rep.ofMulActionValueEquiv_symm_hom_single]

omit [DecidableEq G] in
attribute [local instance] Fintype.ofFinite in
/-- **reduce written from the value function.**  Unfolding `reduce` and applying the
duality identity above, `reduce A n x` is the duality sum `∑_τ ⟦ x(τ) ⊗ e_τ ⟧`,
transported through the diagonal iso and the free-coinvariants identification into
`(Fin n → G) →₀ A`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma reduce_apply (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    reduce A n x
      = Rep.coinvariantsTensorFreeLEquiv A (Fin n → G)
          ((((coinvariantsTensor k G).obj A).map (Rep.diagonalSuccIsoFree k G n).hom).hom
            (∑ y : Fin n → G,
              coinvariantsTensorMk A (diagonal k G (n + 1))
                ((x : (Fin (n + 1) → G) → A) (Fin.partialProd y))
                (MonoidAlgebra.single (Fin.partialProd y) (1 : k)))) := by
  rw [reduce]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    dualityCoinvMap_ofMulActionValueEquiv_symm]

omit [Finite G] [DecidableEq G] in
/-- **Functor-map of `coinvariantsTensor` on a duality generator.**  The image of a
tensor-coinvariants class `⟦ a ⊗ b ⟧` under `((coinvariantsTensor k G).obj A).map φ`
(for a `Rep`-morphism `φ : B ⟶ B'`) is `⟦ a ⊗ φ(b) ⟧`.  This is the concrete action
of the diagonal iso on the duality sum used by `reduce`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma coinvariantsTensor_obj_map_hom_coinvariantsTensorMk
    {A B B' : Rep k G} (φ : B ⟶ B') (a : A) (b : B) :
    (((coinvariantsTensor k G).obj A).map φ).hom (coinvariantsTensorMk A B a b)
      = coinvariantsTensorMk A B' a (φ.hom b) := by
  rfl

open scoped Classical in
omit [Finite G] [DecidableEq G] in
/-- **The free-coinvariants identification on a generator, at the `coinvariantsTensorMk`
spelling.**  `Rep.coinvariantsTensorFreeLEquiv` sends the class `⟦ x ⊗ single i (single h r) ⟧`
to `single i (r • A.ρ h⁻¹ x)`.  This is Mathlib's
`Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single` restated at the
`coinvariantsTensorMk`/`LinearEquiv` spelling the consumers below produce, so they rewrite with
it by plain `rw`. -/
lemma coinvariantsTensorFreeLEquiv_coinvariantsTensorMk_single (A : Rep k G)
    {β : Type u} (x : A) (i : β) (h : G) (r : k) :
    Rep.coinvariantsTensorFreeLEquiv A β
        (coinvariantsTensorMk A (Rep.free k G β) x
          (Finsupp.single i (MonoidAlgebra.single h r)))
      = Finsupp.single i (r • A.ρ h⁻¹ x) :=
  Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single (A := A) x i h r

omit [DecidableEq G] in
open scoped Classical in
attribute [local instance] Fintype.ofFinite in
/-- **Clean coefficient form of `reduce`** (blueprint.tex `foundations:tate-def`,
Def. 1.11).  After collapsing each `G`-orbit to its section representative
`Fin.partialProd y`, the duality reduction is the genuine inhomogeneous chain
`∑_y ⟦y⟧ ↦ x(Fin.partialProd y)`:
`reduce A n x = ∑_{y : Fin n → G} MonoidAlgebra.single y (x (Fin.partialProd y))`.

This is the perfect self-duality pairing of `k[G^{n+1}]` written down explicitly;
in particular it exhibits `reduce` as injective. -/
lemma reduce_apply_single_sum (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    reduce A n x
      = ∑ y : Fin n → G, Finsupp.single y ((x : (Fin (n + 1) → G) → A) (Fin.partialProd y)) := by
  rw [reduce_apply]
  rw [map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h0 : (Fin.partialProd y) 0 = 1 := Fin.partialProd_zero y
  have hd : (fun i => ((Fin.partialProd y) i.castSucc)⁻¹ * (Fin.partialProd y) i.succ) = y :=
    funext fun i => Fin.partialProd_right_inv y i
  rw [coinvariantsTensor_obj_map_hom_coinvariantsTensorMk, diagonalSuccIsoFree_hom_hom_single,
    h0, hd, coinvariantsTensorFreeLEquiv_coinvariantsTensorMk_single, inv_one, map_one]
  simp

omit [DecidableEq G] in
open scoped Classical in
/-- **Injectivity of `reduce`** (blueprint.tex `foundations:tate-def`, Def. 1.11).
The `k`-linear duality reduction is injective: it is the clean inhomogeneous chain
`∑_y MonoidAlgebra.single y (x (Fin.partialProd y))`, whose `y`-coefficient recovers
`x (Fin.partialProd y)`; since every tuple `τ` lies in the `G`-orbit of some
`Fin.partialProd y` and `x` is equivariant, these section values determine `x`. -/
lemma reduce_injective (A : Rep k G) (n : ℕ) :
    Function.Injective (reduce A n) := by
  intro x₁ x₂ h
  rw [reduce_apply_single_sum, reduce_apply_single_sum] at h
  -- Coefficients agree: `x₁ (partialProd y) = x₂ (partialProd y)` for all `y`.
  have hcoeff : ∀ y : Fin n → G,
      (x₁ : (Fin (n + 1) → G) → A) (Fin.partialProd y)
        = (x₂ : (Fin (n + 1) → G) → A) (Fin.partialProd y) := by
    intro y
    have := congrArg (fun f => f y) h
    simpa [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq'] using this
  -- Every tuple `τ` is `(τ 0) • partialProd (d τ)`; equivariance finishes it.
  refine Subtype.ext (funext fun τ => ?_)
  have hτ : (τ 0 : G) • (Fin.partialProd fun i => (τ i.castSucc)⁻¹ * τ i.succ) = τ :=
    Fin.partialProd_left_inv τ
  have e1 := EquivariantValueFun.apply_smul x₁ (τ 0)
    (Fin.partialProd fun i => (τ i.castSucc)⁻¹ * τ i.succ)
  have e2 := EquivariantValueFun.apply_smul x₂ (τ 0)
    (Fin.partialProd fun i => (τ i.castSucc)⁻¹ * τ i.succ)
  rw [hτ] at e1 e2
  rw [e1, e2, hcoeff]

attribute [local instance] Fintype.ofFinite in
/-- **Equivariant projectivity lift through the norm map `ν`.**  For `A : Rep k G`
and an equivariant value function `x : (Fin (m+1) → G) → A` of a negative-degree
complete-resolution cochain, the tuple module `X_{-(m+1)} = k[G^{m+1}]` is a *free*
`k[G]`-module (basis: the `Fin.partialProd`-normalised tuples `s` with `s 0 = 1`),
so `x` lifts through the surjective `G`-map `ν = normHom A : ind A ⟶ A` to an
equivariant value function `F` valued in `ind A = Map(G, A)`.

Concretely, on a normalised basis tuple `s` (with `s 0 = 1`) the recipe of the
dimension-shift chase sets `F(s) : G → A := fun σ => if σ = 1 then x s else 0`
and extends by `F(g • s) = (ind A).ρ g (F s)`; solving this closed form out gives,
for an arbitrary tuple `t`, `F(t) = fun τ => if τ = t 0 then x t else 0` (since
`t = (t 0) • (t 0)⁻¹ • t` with the second factor normalised, and equivariance of
`x` supplies `A.ρ (t 0) (x ((t 0)⁻¹ • t)) = x t`).  Then `ν (F t) = x t`
(`normHom_hom_normEquivariantLift`).

blueprint.tex `foundations:dim-shift` (Prop.); used by
`profinite-cup-1-1-1-1-3-2-2-2` for the seam-shift construction (blueprint
`cup:tate-explicit` Prop. 2.14, case p ≤ -2). -/
noncomputable def normEquivariantLift (A : Rep k G) (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 1) → G)) :
    Rep.EquivariantValueFun (ind A) (Fin (m + 1) → G) := by
  refine ⟨fun t τ => if τ = t 0 then (x : (Fin (m + 1) → G) → A) t else 0, ?_⟩
  intro g t
  funext τ
  have hst : (g • t) 0 = g * t 0 := by rw [Pi.smul_apply, smul_eq_mul]
  have hiff : (g⁻¹ * τ = t 0) ↔ (τ = g * t 0) := inv_mul_eq_iff_eq_mul
  rw [ind_ρ_apply]
  change (if τ = (g • t) 0 then (x : (Fin (m + 1) → G) → A) (g • t) else 0)
      = A.ρ g (if g⁻¹ * τ = t 0 then (x : (Fin (m + 1) → G) → A) t else 0)
  rw [hst]
  by_cases h : τ = g * t 0
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    exact x.2 g t
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mp hc)), map_zero]

omit [Finite G] in
@[simp] lemma normEquivariantLift_apply (A : Rep k G) (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 1) → G)) (t : Fin (m + 1) → G) (τ : G) :
    ((normEquivariantLift A m x : (Fin (m + 1) → G) → ind A) t) τ
      = if τ = t 0 then (x : (Fin (m + 1) → G) → A) t else 0 := rfl

attribute [local instance] Fintype.ofFinite in
/-- **The lift `F` splits `ν` pointwise:** `ν (F t) = x t` for every tuple `t`.
Only the `σ = t 0` summand of `ν(F t) = Σ_σ F(t) σ` survives.

blueprint.tex `foundations:dim-shift` (Prop.). -/
@[simp] lemma normHom_hom_normEquivariantLift (A : Rep k G) (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (m + 1) → G)) (t : Fin (m + 1) → G) :
    (normHom A).hom ((normEquivariantLift A m x : (Fin (m + 1) → G) → ind A) t)
      = (x : (Fin (m + 1) → G) → A) t := by
  rw [normHom_hom_apply]
  simp only [normEquivariantLift_apply]
  rw [Finset.sum_ite_eq' Finset.univ (t 0) (fun _ => (x : (Fin (m + 1) → G) → A) t)]
  simp

omit [DecidableEq G] in
/-- **Injectivity of the self-duality coinvariants map** (blueprint.tex
`foundations:tate-def`, Def. 1.11).  `dualityCoinvMap` is the inner factor of
`reduce` between the two `LinearEquiv`s and the (injective) image of the diagonal
isomorphism; since `reduce` is injective and the outer equivalences are injective,
`dualityCoinvMap` is injective. -/
lemma dualityCoinvMap_injective (A : Rep k G) (n : ℕ) :
    Function.Injective (dualityCoinvMap A n) := by
  classical
  -- `reduce A n ∘ ofMulActionValueEquiv.symm.symm = (LEquiv ∘ F) ∘ dualityCoinvMap`,
  -- i.e. `(LEquiv ∘ F) ∘ dualityCoinvMap = reduce A n ∘ ofMulActionValueEquiv`.
  have hcomp :
      (fun c => Rep.coinvariantsTensorFreeLEquiv A (Fin n → G)
          ((((coinvariantsTensor k G).obj A).map (Rep.diagonalSuccIsoFree k G n).hom).hom
            (dualityCoinvMap A n c)))
        = fun c => reduce A n (Rep.ofMulActionValueEquiv A (Fin (n + 1) → G) c) := by
    funext c
    rw [reduce]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
  have hinj : Function.Injective
      (fun c => Rep.coinvariantsTensorFreeLEquiv A (Fin n → G)
          ((((coinvariantsTensor k G).obj A).map (Rep.diagonalSuccIsoFree k G n).hom).hom
            (dualityCoinvMap A n c))) := by
    rw [hcomp]
    exact (reduce_injective A n).comp (Rep.ofMulActionValueEquiv A (Fin (n + 1) → G)).injective
  -- Injectivity of `g ∘ dualityCoinvMap` forces `dualityCoinvMap` injective.
  intro a b hab
  exact hinj (by simp only [hab])

/-- **Value-function description of a negative-degree cochain of the glued complete
complex.**  A homogeneous cochain of `completeStandardComplex k G` in degree
`-1-n` (`= X_{-(n+1)}`) is `k`-linearly its equivariant value function, obtained by
transporting through the negative bookkeeping iso `isoNeg` and then applying the
dual-complex value-function equivalence.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
noncomputable def completeNegValueEquiv (A : Rep k G) (n : ℕ) :
    ((completeStandardComplex k G).X (-1 - (n : ℤ)) ⟶ A) ≃ₗ[k]
      Rep.EquivariantValueFun A (Fin (n + 1) → G) :=
  (Linear.homCongr k (completeStandardComplex.isoNeg k G n) (Iso.refl A)) ≪≫ₗ
    dualStandardComplexValueEquiv A n

/-- **(a) reduce compatibility with `isoNeg`/`X_negSucc`.**  A cochain
`f : (dualStandardComplex k G).X n ⟶ A` on the negative half, transported up to a
cochain on the glued complete complex in degree `-1-n` via `isoNeg`, has the same
value function (hence the same `reduce`) as `f` viewed directly through the
degreewise identification `dualStandardComplexValueEquiv`.  Concretely,
`completeNegValueEquiv` post-composed with `isoNeg.hom` recovers the plain
value-function equivalence. -/
lemma completeNegValueEquiv_isoNeg_hom (A : Rep k G) (n : ℕ)
    (f : (dualStandardComplex k G).X n ⟶ A) :
    completeNegValueEquiv A n ((completeStandardComplex.isoNeg k G n).hom ≫ f)
      = dualStandardComplexValueEquiv A n f := by
  simp only [completeNegValueEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.refl_hom, Category.comp_id, Iso.inv_hom_id_assoc]

/-- **reduce of a complete-complex negative cochain equals reduce after `isoNeg`.**
Combining `completeNegValueEquiv_isoNeg_hom` with `reduce`: reducing the value
function of the transported complete-complex cochain agrees with reducing the value
function of the original negative-half cochain `f`. -/
lemma reduce_completeNegValueEquiv_isoNeg_hom (A : Rep k G) (n : ℕ)
    (f : (dualStandardComplex k G).X n ⟶ A) :
    reduce A n (completeNegValueEquiv A n ((completeStandardComplex.isoNeg k G n).hom ≫ f))
      = reduce A n (dualStandardComplexValueEquiv A n f) := by
  rw [completeNegValueEquiv_isoNeg_hom]

/-! ### Deliverable 2: cocycle ↔ cycle translation

The `k`-linear `reduce` map identifies the negative half of the Tate cochain
complex with Mathlib's inhomogeneous chains complex.  Under this identification the
*complete-resolution cocycle condition* on a value function `x` (that the
associated cochain is annihilated by the incoming dual differential) is equivalent
to the *inhomogeneous cycle condition* on `reduce x`, and hence `reduce x` defines a
class in `groupHomology.cycles A n`. -/

open groupHomology

/-- **Degree-bookkeeping bridge.**  The incoming index of the cochain
`ComplexShape.up ℕ` (used by `IsCompleteResolutionCocycle`, `prev n = n - 1`) and
the outgoing index of the chain `ComplexShape.down ℕ` (used by the inhomogeneous
chain differential target, `next n = n - 1`) coincide.  This lets the glue lemma
`reduce_d_eq_zero_iff` bridge the two statements without a `prev`/`next` defeq
mismatch on finsupp target indices. -/
lemma up_prev_eq_down_next (n : ℕ) :
    (ComplexShape.up ℕ).prev n = (ComplexShape.down ℕ).next n := by
  cases n with
  | zero => simp [ComplexShape.up, ComplexShape.down, ComplexShape.prev, ComplexShape.next]
  | succ m =>
    rw [ComplexShape.prev_eq' (ComplexShape.up ℕ)
        (show (ComplexShape.up ℕ).Rel m (m + 1) from rfl),
      ComplexShape.next_eq' (ComplexShape.down ℕ)
        (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)]

/-- **Complete-resolution cocycle condition** (blueprint.tex `foundations:tate-def`,
Def. 1.11).  The value function `x` (the value-function description of a
negative-degree `-(n+1)` complete-resolution cochain, i.e. an element of
`Hom_G(X_{-(n+1)}, A)` via `dualStandardComplexValueEquiv`) is a *cocycle* of the
Tate cochain complex iff the associated morphism
`f = (dualStandardComplexValueEquiv A n).symm x : (dualStandardComplex k G).X n ⟶ A`
is annihilated by precomposition with the incoming dual differential
`(dualStandardComplex k G).d (prev n) n` (equivalently, via
`completeStandardComplex.d_negSucc` and `isoNeg`, the negative differential of the
glued complete complex).  Here `(ComplexShape.up ℕ).prev n = n - 1`.

This is precisely the transpose of the inhomogeneous chain differential
`(inhomogeneousChains A).d n (n-1)` under the `reduce` identification, which is what
`reduce_d_eq_zero_iff` records. -/
def IsCompleteResolutionCocycle (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) : Prop :=
  (dualStandardComplex k G).d ((ComplexShape.up ℕ).prev n) n ≫
      (dualStandardComplexValueEquiv A n).symm x = 0

/-- **Unfolding lemma for `IsCompleteResolutionCocycle`.**  Consumers rewrite with this
instead of unfolding the predicate by `change`/type ascription. -/
theorem isCompleteResolutionCocycle_iff (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    IsCompleteResolutionCocycle A n x ↔
      (dualStandardComplex k G).d ((ComplexShape.up ℕ).prev n) n ≫
        (dualStandardComplexValueEquiv A n).symm x = 0 := by
  rw [IsCompleteResolutionCocycle]

omit [DecidableEq G] in
open scoped Classical in
omit [Finite G] in
/-- **Naturality helper for `reduce_chainMap`: transport of a duality basis tensor
through `diagonalSuccIsoFree` and `coinvariantsTensorFreeLEquiv`.**

The image of a duality basis tensor
`coinvariantsTensorMk A (diagonal k G (n+1)) a (MonoidAlgebra.single τ 1)` (a class in the tensor
coinvariants `(A ⊗ k[G^{n+1}])_G`) under the functorial transport
`((coinvariantsTensor k G).obj A).map (diagonalSuccIsoFree k G n).hom` followed by
the free-coinvariants identification `coinvariantsTensorFreeLEquiv A (Fin n → G)`
is the explicit finsupp basis element
`MonoidAlgebra.single (fun i => (τ i.castSucc)⁻¹ * τ i.succ) (A.ρ (τ 0)⁻¹ a)`.

This is the termwise bridge invoked by `reduce_chainMap`: it computes
`reduce`'s transport of one duality summand `⟦ a ⊗ e_τ ⟧` into the inhomogeneous
chains model, reproducing the `A.ρ (g 0)⁻¹ • MonoidAlgebra.single (contract/reindex) …` shape of
`groupHomology.inhomogeneousChains.d_single`.  The reindexing
`fun i => (τ i.castSucc)⁻¹ * τ i.succ` is exactly the one produced by
`Rep.diagonalSuccIsoFree` on a basis tuple (see
`Action.diagonalSuccIsoTensorTrivial_hom_hom_apply`).

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma coinvariantsTensorFreeLEquiv_map_diagonalSuccIsoFree_coinvariantsTensorMk
    (A : Rep k G) (n : ℕ) (a : A) (τ : Fin (n + 1) → G) :
    Rep.coinvariantsTensorFreeLEquiv A (Fin n → G)
        ((((coinvariantsTensor k G).obj A).map (Rep.diagonalSuccIsoFree k G n).hom).hom
          (coinvariantsTensorMk A (diagonal k G (n + 1)) a (MonoidAlgebra.single τ 1)))
      = Finsupp.single (fun i => (τ i.castSucc)⁻¹ * τ i.succ) (A.ρ (τ 0)⁻¹ a) := by
  -- Step 1: the functorial transport `((coinvariantsTensor k G).obj A).map φ` pushes the
  -- right tensor factor through `φ.hom`, sending the basis tensor `⟦ a ⊗ e_τ ⟧` to
  -- `⟦ a ⊗ φ.hom (e_τ) ⟧`.
  have hmap :
      (((coinvariantsTensor k G).obj A).map (Rep.diagonalSuccIsoFree k G n).hom).hom
          (coinvariantsTensorMk A (diagonal k G (n + 1)) a (MonoidAlgebra.single τ (1 : k)))
        = coinvariantsTensorMk A (free k G (Fin n → G)) a
            ((Rep.diagonalSuccIsoFree k G n).hom.hom (MonoidAlgebra.single τ (1 : k))) := rfl
  -- Step 2: compute `φ.hom (MonoidAlgebra.single τ 1)` on the basis tuple.
  rw [hmap, diagonalSuccIsoFree_hom_hom_single]
  -- Step 3: apply the free-coinvariants identification on a `MonoidAlgebra.single _
  -- (MonoidAlgebra.single _ _)` tensor.
  rw [coinvariantsTensorFreeLEquiv_coinvariantsTensorMk_single, one_smul]

attribute [local instance] Fintype.ofFinite in
/-- **`reduce` agrees with the degreewise Tate-duality equivalence.**  Composing
`reduce` with the value-function identification `dualStandardComplexValueEquiv`
recovers exactly the negative-bridge Tate duality map `dualHomChainsXEquiv`
(`CFT/Foundations/CompleteResolutionTateBridge.lean`).  Both compute the same
finitely-supported chain: the `y`-coefficient is `f`'s value on the section basis
tuple `MonoidAlgebra.single (Fin.partialProd y) 1` (via `diagonalHomEquiv_apply` on one side and
the permutation-module value function on the other).  This lets `reduce_chainMap`
reuse the already-proved chain-map naturality `dualHomChainsXIso_symm_comm`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma reduce_dualStandardComplexValueEquiv (A : Rep k G) (n : ℕ)
    (f : (dualStandardComplex k G).X n ⟶ A) :
    reduce A n (dualStandardComplexValueEquiv A n f) = dualHomChainsXEquiv A n f := by
  classical
  rw [reduce_apply_single_sum]
  refine Finsupp.ext (fun y0 => ?_)
  have hL : (∑ y : Fin n → G,
        Finsupp.single y ((dualStandardComplexValueEquiv A n f : (Fin (n + 1) → G) → A)
          (Fin.partialProd y))) y0
      = (dualStandardComplexValueEquiv A n f : (Fin (n + 1) → G) → A)
          (Fin.partialProd y0) := by
    simp [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']
  rw [hL, dualStandardComplexValueEquiv, LinearEquiv.trans_apply,
    Rep.ofMulActionValueEquiv_apply_coe, dualHomChainsXEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,
    Finsupp.linearEquivFunOnFinite_symm_apply, diagonalHomEquiv_apply]

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **Forward chain-map naturality of the Tate duality equivalence.**  The
inhomogeneous chain differential applied to `dualHomChainsXEquiv A (j+1) g` agrees
with `dualHomChainsXEquiv A j` of the transpose (dual) differential precomposed
into `g`.  This is the forward form of `dualHomChainsXIso_symm_comm`
(`CFT/Foundations/CompleteResolutionTateBridge.lean`), obtained by applying the
degreewise `LinearEquiv`s to that iso-level identity.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma inhomogeneousChains_d_dualHomChainsXEquiv (A : Rep k G) (j : ℕ)
    (g : (dualStandardComplex k G).X (j + 1) ⟶ A) :
    (inhomogeneousChains A).d (j + 1) j (dualHomChainsXEquiv A (j + 1) g)
      = dualHomChainsXEquiv A j ((dualStandardComplex k G).d j (j + 1) ≫ g) := by
  have E := dualHomChainsXIso_symm_comm A j
  -- Postcompose with the forward iso `Q.hom` to eliminate the inverse on the target
  -- side; the resulting composite avoids `inhomogeneousChains.d` as a *first* factor,
  -- so it splits cleanly through `ModuleCat.hom_comp`.
  have E2 : ((dualHomChainsXIso A (j + 1)).symm.hom ≫
        (dualStandardComplexHomComplex A).d (j + 1) j) ≫ (dualHomChainsXIso A j).hom
      = (inhomogeneousChains A).d (j + 1) j := by
    rw [← Iso.eq_comp_inv, ← Iso.symm_hom]
    exact E
  have hE := congrArg ModuleCat.Hom.hom E2
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hE
  have hpt := LinearMap.congr_fun hE (dualHomChainsXEquiv A (j + 1) g)
  simp only [LinearMap.comp_apply] at hpt
  rw [dualHomChainsXIso_symm_hom_apply, LinearEquiv.symm_apply_apply] at hpt
  exact hpt.symm

/-- **reduce is a chain map: it intertwines the dual (complete-resolution) cochain
differential with Mathlib's inhomogeneous chain differential** (blueprint.tex
`foundations:tate-def`, Def. 1.11).  Via `reduce_dualStandardComplexValueEquiv` this
reduces to the forward naturality `inhomogeneousChains_d_dualHomChainsXEquiv`. -/
lemma reduce_chainMap (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    (inhomogeneousChains A).d n ((ComplexShape.down ℕ).next n) (reduce A n x)
      = reduce A ((ComplexShape.down ℕ).next n)
          (dualStandardComplexValueEquiv A ((ComplexShape.down ℕ).next n)
            ((dualStandardComplex k G).d ((ComplexShape.down ℕ).next n) n ≫
              (dualStandardComplexValueEquiv A n).symm x)) := by
  rcases n with _ | j
  · -- `n = 0`: both differentials vanish (no incoming index in either shape).
    rw [(inhomogeneousChains A).shape 0 ((ComplexShape.down ℕ).next 0)
        (by simp [ComplexShape.down_Rel]),
      (dualStandardComplex k G).shape ((ComplexShape.down ℕ).next 0) 0
        (by simp [ComplexShape.up_Rel])]
    simp
  · -- `n = j+1`, `(down).next (j+1) = j`.
    have hnext : (ComplexShape.down ℕ).next (j + 1) = j :=
      ComplexShape.next_eq' (ComplexShape.down ℕ) rfl
    rw [hnext]
    set f := (dualStandardComplexValueEquiv A (j + 1)).symm x with hf
    have hx : x = dualStandardComplexValueEquiv A (j + 1) f := by
      rw [hf, LinearEquiv.apply_symm_apply]
    rw [hx, reduce_dualStandardComplexValueEquiv, reduce_dualStandardComplexValueEquiv]
    exact inhomogeneousChains_d_dualHomChainsXEquiv A j f

/-- **Translation lemma: cocycle condition ↔ inhomogeneous cycle condition**
(blueprint.tex `foundations:tate-def`, Def. 1.11).  The complete-resolution
cocycle condition on the value function `x` is equivalent to the vanishing of the
inhomogeneous chain differential on `reduce x`:
`(inhomogeneousChains A).d n ((ComplexShape.down ℕ).next n) (reduce x) = 0`.

Both conditions express that the class of `x` is a cycle/cocycle; the equivalence
is the statement that the `k`-linear iso `reduce` intertwines the dual
(complete-resolution) differential with the inhomogeneous chain differential.  The
proof is deferred: it unfolds `reduce` through `reduce_apply`, transports the dual
differential across the `diagonalSuccIsoFree` / `coinvariantsTensorFreeLEquiv`
identifications, and matches it with `inhomogeneousChains.d_eq`. -/
lemma reduce_d_eq_zero_iff (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    (inhomogeneousChains A).d n ((ComplexShape.down ℕ).next n) (reduce A n x) = 0
      ↔ IsCompleteResolutionCocycle A n x := by
  -- The chain-map identity rewrites the LHS as `reduce ∘ valueEquiv` applied to the
  -- incoming dual differential; both `reduce` and `dualStandardComplexValueEquiv`
  -- are injective and send `0 ↦ 0`, and `up.prev n = down.next n` matches indices.
  rw [reduce_chainMap, IsCompleteResolutionCocycle, up_prev_eq_down_next]
  constructor
  · intro h
    have h1 : dualStandardComplexValueEquiv A ((ComplexShape.down ℕ).next n)
        ((dualStandardComplex k G).d ((ComplexShape.down ℕ).next n) n ≫
          (dualStandardComplexValueEquiv A n).symm x) = 0 :=
      reduce_injective A _ (h.trans (map_zero (reduce A _)).symm)
    exact (dualStandardComplexValueEquiv A _).injective
      (h1.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero, map_zero]

attribute [local instance] Fintype.ofFinite in
/-- **Explicit `insertNth` alternating-face form of the complete-resolution cocycle
condition** (blueprint.tex `foundations:tate-def`, Def. 1.11).  The abstract cocycle
condition `IsCompleteResolutionCocycle A n x` (annihilation of the value function `x`
by the incoming dual differential `d (prev n) n`) unfolds, via the explicit coface
formula `dualStandardComplex_xIso_conj_d` for the transpose differential, to the
concrete combinatorial identity that the alternating `insertNth` sum of the value
function vanishes:

  `∑ p, ∑ h, (-1)^p • x (Fin.insertNth p h c) = 0`  for every `c : Fin n → G`.

This is the general-`j` replacement for the MonoidAlgebra.single norm-kernel identity
`∑ τ · x = 0` (`groupCohomology.sum_rho_eq_zero_of_normCoinvariants_eq_zero`, the `j = 1`
case) and is consumed by `tateNegCupCochain_isCocycle`.

The hypothesis `[NeZero n]` is genuinely required: for `n = 0` the incoming
differential `d ((up ℕ).prev 0) 0 = d 0 0` vanishes by the cochain-complex shape,
so `IsCompleteResolutionCocycle A 0 x` is vacuously true, while the claimed sum
`∑ h, x (fun _ => h) = ∑ h, A.ρ h (x 1)` (the norm applied to `x 1`) is not `0` in
general.  Tate degree `-1` (`n = 0`) is handled separately through the norm-kernel
identity, and every consumer here (`tateNegCupCochain_isCocycle`, Tate degree
`≤ -2`) carries the same `[NeZero n]`. -/
theorem IsCompleteResolutionCocycle.insertNth_sum (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : IsCompleteResolutionCocycle A n x) (c : Fin n → G) :
    (∑ p : Fin (n + 1), ∑ h : G,
        (-1 : k) ^ (p : ℕ) • (x : (Fin (n + 1) → G) → A) (Fin.insertNth p h c)) = 0 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  -- the `Rep`-morphism `g₀ : k[G^{m+2}] ⟶ A` recovered from `x` (value `x s` on
  -- `MonoidAlgebra.single s 1`)
  set g₀ := (Rep.ofMulActionValueEquiv A (Fin (m + 1 + 1) → G)).symm x with hg₀
  -- the cochain morphism `(valueEquiv).symm x` factors as `xIso.hom ≫ g₀`
  have hf : (dualStandardComplexValueEquiv A (m + 1)).symm x
      = (dualStandardComplex_xIso k G (m + 1)).hom ≫ g₀ := by
    rw [dualStandardComplexValueEquiv, LinearEquiv.symm_trans_apply,
      Linear.homCongr_symm_apply]
    simp [hg₀]
  -- normalise the incoming index `prev (m+1) = m` and substitute the factorisation
  have hprev : (ComplexShape.up ℕ).prev (m + 1) = m :=
    ComplexShape.prev_eq' (ComplexShape.up ℕ) rfl
  rw [IsCompleteResolutionCocycle, hprev, hf] at hx
  -- rewrite each value `x s` back through `g₀`
  have hval : ∀ s : Fin (m + 1 + 1) → G, (x : (Fin (m + 1 + 1) → G) → A) s
      = g₀.hom (MonoidAlgebra.single s (1 : k)) := fun s => by
    rw [hg₀, Rep.ofMulActionValueEquiv_symm_hom_single]
  simp_rw [hval]
  -- pull the finite sum and the signs inside the `k`-linear map `g₀.hom`
  rw [show (∑ p : Fin (m + 1 + 1), ∑ h : G,
        (-1 : k) ^ (p : ℕ) • g₀.hom (MonoidAlgebra.single (Fin.insertNth p h c) (1 : k)))
      = g₀.hom (∑ p : Fin (m + 1 + 1), ∑ h : G,
          MonoidAlgebra.single (Fin.insertNth p h c) ((-1 : k) ^ (p : ℕ))) from ?_]
  · -- the inner sum is exactly the conjugated transpose differential on `MonoidAlgebra.single c 1`
    rw [← dualStandardComplex_xIso_conj_d m c]
    -- fold `g₀` into the composite and use the cocycle relation
    have hz : ((((dualStandardComplex_xIso k G m).inv ≫
          (dualStandardComplex k G).d m (m + 1) ≫
            (dualStandardComplex_xIso k G (m + 1)).hom) ≫ g₀).hom)
          (MonoidAlgebra.single c (1 : k)) = 0 := by
      simp only [Category.assoc, hx, Limits.comp_zero, Rep.zero_hom]
      rfl
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] using hz
  · rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← map_smul]
    simp []

attribute [local instance] Fintype.ofFinite in
/-- **The dual complete-resolution differential `d*` applied to the lift `F`.**
Starting from a cocycle value function `x` at negative degree `-((n+1)+1)` and its
equivariant lift `F = normEquivariantLift A (n+1) x` through the norm map
`ν = normHom A`, this is the value function `y = d* F` at degree `-(n+1)`, written
in the explicit alternating-`insertNth` form matching
`IsCompleteResolutionCocycle.insertNth_sum`:

  `y(c) = ∑ p ∑ h (-1)^p • F(Fin.insertNth p h c)`,  for `c : Fin (n+1) → G`.

Equivariance of `y` is inherited from `F` by reindexing each inner `G`-sum by
`h ↦ g * h` and using `Fin.insertNth p (g*b) (g • c) = g • Fin.insertNth p b c`.

blueprint.tex `foundations:dim-shift` (Prop.); `cup:tate-explicit` Prop. 2.14,
case `p ≤ -2`.  Used by `profinite-cup-1-1-1-1-3-2-2-2` (seam-shift). -/
noncomputable def dualDiffLift (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((n + 1) + 1) → G)) :
    Rep.EquivariantValueFun (ind A) (Fin (n + 1) → G) := by
  refine ⟨fun c => ∑ p : Fin ((n + 1) + 1), ∑ h : G,
      (-1 : k) ^ (p : ℕ) •
        (normEquivariantLift A (n + 1) x : (Fin ((n + 1) + 1) → G) → ind A)
          (Fin.insertNth p h c), ?_⟩
  intro g c
  -- key commutation of the diagonal `G`-action with `Fin.insertNth`
  have hins : ∀ (p : Fin ((n + 1) + 1)) (b : G),
      Fin.insertNth p (g * b) (g • c) = g • Fin.insertNth p b c := by
    intro p b
    funext i
    by_cases hi : i = p
    · subst hi; simp [Pi.smul_apply, smul_eq_mul]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [Pi.smul_apply, smul_eq_mul]
  simp only
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft g) (fun h : G =>
      (-1 : k) ^ (p : ℕ) •
        (normEquivariantLift A (n + 1) x : (Fin ((n + 1) + 1) → G) → ind A)
          (Fin.insertNth p h (g • c)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, Equiv.coe_mulLeft, hins p b,
    (normEquivariantLift A (n + 1) x).2 g (Fin.insertNth p b c)]

attribute [local instance] Fintype.ofFinite in
@[simp] lemma dualDiffLift_apply (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((n + 1) + 1) → G)) (c : Fin (n + 1) → G) :
    (dualDiffLift A n x : (Fin (n + 1) → G) → ind A) c
      = ∑ p : Fin ((n + 1) + 1), ∑ h : G,
          (-1 : k) ^ (p : ℕ) •
            (normEquivariantLift A (n + 1) x : (Fin ((n + 1) + 1) → G) → ind A)
              (Fin.insertNth p h c) := rfl

/-- **`y = d* F` lands in `ker ν`:** `ν(y c) = 0` for every `c`.  Because
`ν ∘ F = x` (`normHom_hom_normEquivariantLift`), the norm of `y(c)` is the
alternating `insertNth` sum of `x`, which vanishes by the cocycle condition
(`IsCompleteResolutionCocycle.insertNth_sum` at level `n+1`): `ν(d*F) = d*(ν∘F) =
d* x = 0`.

blueprint.tex `foundations:dim-shift` (Prop.). -/
lemma normHom_hom_dualDiffLift (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin ((n + 1) + 1) → G))
    (hx : IsCompleteResolutionCocycle A (n + 1) x) (c : Fin (n + 1) → G) :
    (normHom A).hom ((dualDiffLift A n x : (Fin (n + 1) → G) → ind A) c) = 0 := by
  rw [dualDiffLift_apply, map_sum]
  simp_rw [map_sum, map_smul, normHom_hom_normEquivariantLift]
  exact IsCompleteResolutionCocycle.insertNth_sum A (n + 1) x hx c

/-- The `Rep`-morphism `Y = (ofMulActionValueEquiv (ind A) _).symm y` associated to
`y = d* F` composes to `0` with `ν = normHom A`, i.e. `Y ≫ ν = 0`.  This is the
morphism-level form of `normHom_hom_dualDiffLift`; it is the hypothesis of the
`kernel.lift` factoring `Y` through `shiftDown A = kernel ν`. -/
lemma dualDiffLift_hom_comp_normHom (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin ((n + 1) + 1) → G))
    (hx : IsCompleteResolutionCocycle A (n + 1) x) :
    (Rep.ofMulActionValueEquiv (ind A) (Fin (n + 1) → G)).symm (dualDiffLift A n x)
        ≫ normHom A = 0 := by
  refine (Rep.ofMulActionValueEquiv A (Fin (n + 1) → G)).injective ?_
  rw [map_zero]
  apply Subtype.ext
  funext c
  have hlhs : (((Rep.ofMulActionValueEquiv (ind A) (Fin (n + 1) → G)).symm
        (dualDiffLift A n x) ≫ normHom A).hom (MonoidAlgebra.single c (1 : k)))
      = (normHom A).hom (((Rep.ofMulActionValueEquiv (ind A) (Fin (n + 1) → G)).symm
          (dualDiffLift A n x)).hom (MonoidAlgebra.single c (1 : k))) := by
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [Rep.ofMulActionValueEquiv_apply_coe, Submodule.coe_zero, Pi.zero_apply, hlhs,
    Rep.ofMulActionValueEquiv_symm_hom_single, normHom_hom_dualDiffLift A n x hx]

/-- **The seam-shifted value function `x' = d* F` on `shiftDown A = ker ν`.**
Packaging step of the Tate dimension-shift chase: since each `y(c) = (d*F)(c)`
lands in `ker ν = shiftDown A` (`normHom_hom_dualDiffLift`), the associated
`Rep`-morphism `Y = (ofMulActionValueEquiv (ind A) _).symm y` factors through the
kernel `shiftDown A = kernel (normHom A)` via `kernel.lift`; its equivariant value
function is `x'`.  Equivariance of `x'` is automatic from the universal property
(no separate diagonal-naturality argument needed), and
`kernel.ι (normHom A) ∘ x' = y` (`kernel_ι_dualDiffShiftLift`).

blueprint.tex `foundations:dim-shift` (Prop.); `cup:tate-explicit` Prop. 2.14,
case `p ≤ -2`.  Consumed by `profinite-cup-1-1-1-1-3-2-2-2` (and its cocycle
child `-3`). -/
noncomputable def dualDiffShiftLift (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin ((n + 1) + 1) → G))
    (hx : IsCompleteResolutionCocycle A (n + 1) x) :
    Rep.EquivariantValueFun (shiftDown A) (Fin (n + 1) → G) :=
  Rep.ofMulActionValueEquiv (shiftDown A) (Fin (n + 1) → G)
    (Limits.kernel.lift (normHom A)
      ((Rep.ofMulActionValueEquiv (ind A) (Fin (n + 1) → G)).symm (dualDiffLift A n x))
      (dualDiffLift_hom_comp_normHom A n x hx))

/-- **`x'` reconstructs `y` under the kernel inclusion:**
`(kernel.ι ν).hom (x'(c)) = y(c)`.  Follows from `kernel.lift_ι` and the
characterisation of the value function of a `Rep`-morphism out of a permutation
module.  This is the interface used by the cocycle child `-3` to lift the
`d*∘d* = 0` identity from `ind A` down to `shiftDown A`.

blueprint.tex `foundations:dim-shift` (Prop.). -/
lemma kernel_ι_dualDiffShiftLift (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin ((n + 1) + 1) → G))
    (hx : IsCompleteResolutionCocycle A (n + 1) x) (c : Fin (n + 1) → G) :
    (Limits.kernel.ι (normHom A)).hom
        ((dualDiffShiftLift A n x hx : (Fin (n + 1) → G) → shiftDown A) c)
      = (dualDiffLift A n x : (Fin (n + 1) → G) → ind A) c := by
  have key := Limits.kernel.lift_ι (normHom A)
      ((Rep.ofMulActionValueEquiv (ind A) (Fin (n + 1) → G)).symm (dualDiffLift A n x))
      (dualDiffLift_hom_comp_normHom A n x hx)
  have hcomp := congrArg (fun f : _ ⟶ ind A => f.hom (MonoidAlgebra.single c (1 : k))) key
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hcomp
  rw [Rep.ofMulActionValueEquiv_symm_hom_single] at hcomp
  exact hcomp

attribute [local instance] Fintype.ofFinite in
/-- **Explicit value-level cocycle relation for `n = 1`** (blueprint.tex
`foundations:tate-def`, Def. 1.11).  Specialising the alternating-`insertNth` form
`IsCompleteResolutionCocycle.insertNth_sum` to `n = 1`, the complete-resolution
cocycle condition on a pair-value function `x : (Fin 2 → G) → A` unfolds to the
explicit face relation on pair-tuples: for every `b : G`,

  `∑ a, x ![a, b] = ∑ a, x ![b, a]`.

This is the `n = 1` (Tate degree `i = -2`) analogue of the norm-kernel identity
`groupCohomology.sum_rho_eq_zero_of_normCoinvariants_eq_zero` (the `j = 0` case).  It is
the value-level transpose of the standard-resolution differential `X₋₁ → X₋₂`,
read off the `insertNth`-alternating machinery (positions `p = 0, 1` in `Fin 2`
insert the summation variable in the first / second slot, with signs `+, -`).
Consumed by `tateNegTwoQ1CupElement_mem_kerNorm` (`cup-13-5-1-2`) to make the
double sum `∑_{g,a} φ(x ![g,a] ⊗ B.ρ a (y (a⁻¹ g)))` telescope to `0`. -/
theorem IsCompleteResolutionCocycle.one_value_relation (A : Rep k G)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : IsCompleteResolutionCocycle A 1 x) (b : G) :
    (∑ a : G, (x : (Fin 2 → G) → A) ![a, b])
      = ∑ a : G, (x : (Fin 2 → G) → A) ![b, a] := by
  classical
  have H := IsCompleteResolutionCocycle.insertNth_sum A 1 x hx (fun _ => b)
  -- position `0` inserts in the first slot (`![h, b]`), position `1` in the second
  -- (`![b, h]`); the signs are `(-1)^0 = 1` and `(-1)^1 = -1`.
  have e0 : ∀ h : G, Fin.insertNth (0 : Fin 2) h (fun _ => b) = ![h, b] := by
    intro h; funext i; fin_cases i <;> simp
  have e1 : ∀ h : G, Fin.insertNth (1 : Fin 2) h (fun _ => b) = ![b, h] := by
    intro h
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.insertNth_last']
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; simp
    · simp [Fin.eq_zero j]
  rw [Fin.sum_univ_two] at H
  simp only [e0, e1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_smul] at H
  -- `H : (∑ h, x ![h, b]) + (∑ h, - x ![b, h]) = 0`
  rw [Finset.sum_neg_distrib, add_neg_eq_zero] at H
  exact H

/-- **`reduce x` lands in `groupHomology.cycles A n`** (blueprint.tex
`foundations:tate-def`, Def. 1.11).  Given the complete-resolution cocycle
condition on `x`, the inhomogeneous chain `reduce x` is a cycle, packaged through
the `cyclesMk` API for `(inhomogeneousChains A)`.  This is the object consumed by
the homology-iso builder `profinite-cup-1-1-1-1-1-1-1-3`. -/
@[implicit_reducible]
noncomputable def reduceCycle (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : IsCompleteResolutionCocycle A n x) :
    groupHomology.cycles A n :=
  groupHomology.cyclesMk n ((ComplexShape.down ℕ).next n) rfl (reduce A n x)
    ((reduce_d_eq_zero_iff A n x).mpr hx)

/-- The underlying chain of `reduceCycle` is `reduce x` (via the `iCycles`
factorization). -/
lemma iCycles_reduceCycle (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : IsCompleteResolutionCocycle A n x) :
    groupHomology.iCycles A n (reduceCycle A n x hx) = reduce A n x :=
  groupHomology.iCycles_mk rfl (reduce A n x) ((reduce_d_eq_zero_iff A n x).mpr hx)

/-! ### Deliverable 3, point 3: the negative-degree Tate class-builder

The concrete map consumed by the negative-degree (`i ≤ -2`) Tate class builder
`profinite-cup-1-1-1-1-1-1-2`: it turns a complete-resolution cochain value
function `x : (Fin (n+1) → G) → A` (`n ≥ 1`, i.e. Tate degree `i = -(n+1) =
Int.negSucc n ≤ -2`) satisfying the complete-resolution cocycle condition into a
class in `tateCohomology A (Int.negSucc n)`.

The class is built model-independently: `reduceCycle` packages `reduce x` as a
cycle of Mathlib's inhomogeneous chains model, `groupHomology.π` takes its
homology class in `groupHomology A n = Hₙ(G, A)`, and the resolution-independence
iso `tateCohomologyIsoGroupHomology` (`Ĥ⁻ⁿ⁻¹(G, A) ≅ Hₙ(G, A)`, wrapping
Mathlib's `TateCohomology.isoGroupHomology`) transports it back to Tate
cohomology. -/

attribute [local instance] Fintype.ofFinite in
/-- **Negative-degree Tate class-builder** (blueprint.tex `foundations:tate-def`,
Def. 1.11).  Sends a complete-resolution cochain value function `x` (`n ≥ 1`)
satisfying the complete-resolution cocycle condition
`IsCompleteResolutionCocycle A n x` to the represented class in
`tateCohomology A (Int.negSucc n)` (`Int.negSucc n = -(n+1) ≤ -2`).

This is the concrete interface consumed by the builder
`profinite-cup-1-1-1-1-1-1-2`, letting it work directly with basis-tuple cochain
values `x : (Fin (n+1) → G) → A`. -/
@[implicit_reducible]
noncomputable def tateNegClass (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : IsCompleteResolutionCocycle A n x) :
    _root_.tateCohomology A (Int.negSucc n) :=
  (TateCohomology.tateCohomologyIsoGroupHomology A (Int.negSucc n) n
      (by rw [Int.negSucc_eq])).inv.hom
    ((groupHomology.π A n).hom (reduceCycle A n x hx))

/-! ### Deliverable: value-function coboundary predicate and homology-boundary bridge

The cocycle side of the value-function model (`IsCompleteResolutionCocycle`,
`reduceCycle`, `tateNegClass`) is complemented here by the **coboundary** side, so
that kernel/vanishing statements at Tate degree `i = -(n+1) ≤ -2` can be phrased
faithfully against the same complete-resolution model rather than a proxy. -/

/-- **Complete-resolution coboundary condition** (blueprint.tex `foundations:tate-def`,
Def. 1.11).  The value function `x` (the value-function description of a
negative-degree `-(n+1)` complete-resolution cochain, i.e. an element of
`Hom_G(X_{-(n+1)}, A)` via `dualStandardComplexValueEquiv`) is a *coboundary* of
the Tate cochain complex iff the associated morphism
`f = (dualStandardComplexValueEquiv A n).symm x : (dualStandardComplex k G).X n ⟶ A`
is the incoming dual differential of some degree `-(n+2)` cochain, i.e. there is a
degree `-(n+2)` value function `b : Rep.EquivariantValueFun A (Fin (n+2) → G)` with
`f = (dualStandardComplex k G).d n (n+1) ≫ (dualStandardComplexValueEquiv A (n+1)).symm b`.

This is the exact mirror of `IsCompleteResolutionCocycle`, which is phrased against
the OUTgoing differential `d (prev n) n`; here we use the INcoming differential
`d n (n+1)` (whose transpose is the inhomogeneous chain boundary `d (n+1) n`). -/
def IsCompleteResolutionCoboundary (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) : Prop :=
  ∃ b : Rep.EquivariantValueFun A (Fin (n + 2) → G),
    (dualStandardComplex k G).d n (n + 1) ≫
        (dualStandardComplexValueEquiv A (n + 1)).symm b
      = (dualStandardComplexValueEquiv A n).symm x

/-- **Unfolding lemma for `IsCompleteResolutionCoboundary`.**  Consumers destructure and
build witnesses through this instead of unfolding the predicate. -/
theorem isCompleteResolutionCoboundary_iff (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    IsCompleteResolutionCoboundary A n x ↔
      ∃ b : Rep.EquivariantValueFun A (Fin (n + 2) → G),
        (dualStandardComplex k G).d n (n + 1) ≫
            (dualStandardComplexValueEquiv A (n + 1)).symm b
          = (dualStandardComplexValueEquiv A n).symm x := by
  rw [IsCompleteResolutionCoboundary]

/-- **A complete-resolution coboundary reduces to an inhomogeneous boundary**
(blueprint.tex `foundations:tate-def`, Def. 1.11).  If `x` is a
complete-resolution coboundary, witnessed by a degree `-(n+2)` value function `b`,
then `reduce A n x` is the inhomogeneous chain boundary `d (n+1) n` of
`reduce A (n+1) b`.  This is the forward half of the homology-boundary bridge and
is obtained by applying the chain-map identity `reduce_chainMap` at index `n+1`
(where `(ComplexShape.down ℕ).next (n+1) = n`) to the witness `b`. -/
lemma reduce_eq_d_of_isCompleteResolutionCoboundary (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (h : IsCompleteResolutionCoboundary A n x) :
    ∃ w : (Fin (n + 1) → G) →₀ A,
      (inhomogeneousChains A).d (n + 1) n w = reduce A n x := by
  obtain ⟨b, hb⟩ := (isCompleteResolutionCoboundary_iff A n x).1 h
  refine ⟨reduce A (n + 1) b, ?_⟩
  have hnext : (ComplexShape.down ℕ).next (n + 1) = n :=
    ComplexShape.next_eq' (ComplexShape.down ℕ) rfl
  have hcm := reduce_chainMap A (n + 1) b
  rw [hnext] at hcm
  rw [hcm, hb, LinearEquiv.apply_symm_apply]

omit [DecidableEq G] in
open scoped Classical in
attribute [local instance] Fintype.ofFinite in
/-- **Surjectivity of `reduce`** (blueprint.tex `foundations:tate-def`, Def. 1.11).
The `k`-linear duality reduction is surjective: given a chain
`w : (Fin n → G) →₀ A`, the value function `τ ↦ A.ρ (τ 0) (w (dτ))` (where
`dτ i = (τ i.castSucc)⁻¹ * τ i.succ` is the section-difference tuple) is
equivariant, and its section values `x (Fin.partialProd y) = w y` recover `w`
via the explicit formula `reduce_apply_single_sum`. -/
lemma reduce_surjective (A : Rep k G) (n : ℕ) :
    Function.Surjective (reduce A n) := by
  intro w
  refine ⟨⟨fun τ => A.ρ (τ 0) (w (fun i => (τ i.castSucc)⁻¹ * τ i.succ)),
    (mem_equivariantValueFun A _).2 ?_⟩, ?_⟩
  · -- equivariance of the extended value function
    intro g τ
    have hpt : ∀ j, (g • τ) j = g * τ j := fun j => rfl
    simp only [hpt]
    have hdiff : (fun i : Fin n => (g * τ i.castSucc)⁻¹ * (g * τ i.succ))
        = fun i : Fin n => (τ i.castSucc)⁻¹ * τ i.succ := by
      funext i; group
    rw [hdiff, map_mul, mul_apply_eq_comp]
  · -- the section values recover `w`
    rw [reduce_apply_single_sum]
    have hval : ∀ y : Fin n → G,
        A.ρ ((Fin.partialProd y) 0)
            (w (fun i => ((Fin.partialProd y) i.castSucc)⁻¹ * (Fin.partialProd y) i.succ))
          = w y := by
      intro y
      have h0 : (Fin.partialProd y) 0 = 1 := Fin.partialProd_zero y
      have hd : (fun i : Fin n => ((Fin.partialProd y) i.castSucc)⁻¹ * (Fin.partialProd y) i.succ)
          = y := funext fun i => Fin.partialProd_right_inv y i
      rw [h0, hd, map_one]
      rfl
    simp_rw [hval]
    exact Finsupp.univ_sum_single w

/-- The underlying element of `S.moduleCatToCycles x` is `S.f x`.  Mathlib's
`moduleCatToCycles` is an `abbrev` for a `LinearMap.codRestrict`; this names the
crossing so consumers rewrite instead of unfolding `LinearMap.codRestrict`. -/
lemma moduleCatToCycles_coe {R : Type*} [Ring R] (S : ShortComplex (ModuleCat R))
    (x : S.X₁) : (S.moduleCatToCycles x : S.X₂) = S.f.hom x :=
  LinearMap.codRestrict_apply _ _ x

/-- **Kernel of the homology projection on `reduceCycle` is the inhomogeneous
boundary** (blueprint.tex `foundations:tate-def`, Def. 1.11).  The homology class
of `reduceCycle A n x hx` vanishes precisely when its underlying chain
`reduce A n x` is an inhomogeneous boundary `d (n+1) n w`.  This uses the
`ModuleCat` homology description of `groupHomology.π A n = (inhomogeneousChains
A).homologyπ n`: the class vanishes iff the corresponding element of
`ker (sc n).g` lies in the range of `moduleCatToCycles`, i.e. is the image under
the boundary map `d (n+1) n = (sc n).f` of some chain. -/
lemma reduceCycle_π_eq_zero_iff_boundary (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : IsCompleteResolutionCocycle A n x) :
    (groupHomology.π A n).hom (reduceCycle A n x hx) = 0
      ↔ ∃ w : (Fin (n + 1) → G) →₀ A,
          (inhomogeneousChains A).d (n + 1) n w = reduce A n x := by
  set S := (inhomogeneousChains A).sc n with hS
  set z : S.cycles := reduceCycle A n x hx with hz
  have hmono : Function.Injective S.moduleCatHomologyIso.hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 :=
    ComplexShape.prev_eq' (ComplexShape.down ℕ) (rfl : (ComplexShape.down ℕ).Rel (n + 1) n)
  -- Transport of the boundary existential along `prev n = n+1` (the boundary map
  -- `S.f = d (prev n) n` becomes `d (n+1) n`).
  have hexiv :
      (∃ w : (inhomogeneousChains A).X ((ComplexShape.down ℕ).prev n),
          ((inhomogeneousChains A).d ((ComplexShape.down ℕ).prev n) n).hom w = reduce A n x)
        ↔ ∃ w : (Fin (n + 1) → G) →₀ A,
          (inhomogeneousChains A).d (n + 1) n w = reduce A n x := by
    rw [hprev]
  -- The underlying chain of the concrete cycle is `reduce A n x`.
  have hval : (S.moduleCatCyclesIso.hom.hom z).val = reduce A n x := by
    have h := S.moduleCatCyclesIso_hom_i_apply z
    rw [show (ConcreteCategory.hom S.iCycles) z = reduce A n x
        from iCycles_reduceCycle A n x hx] at h
    -- `i.hom c` is definitionally the `Subtype.val` of `c`.
    exact h
  -- Move through the homology iso and the mkQ description.
  change S.homologyπ.hom z = 0 ↔ _
  rw [← map_eq_zero_iff _ hmono, ShortComplex.π_moduleCatCyclesIso_hom_apply]
  -- Mathlib v4.36 (leanprover-community/mathlib4#45589) shifts the `π` spelling so the explicit
  -- `hmk` have no longer keys; rewrite the `mk ?x = 0` pattern directly (the submodule
  -- `LinearMap.range S.moduleCatToCycles` is inferred from the quotient type).
  rw [Submodule.Quotient.mk_eq_zero, ← hexiv]
  constructor
  · intro hc
    obtain ⟨w, hw⟩ := hc
    refine ⟨w, ?_⟩
    have hcod := congrArg Subtype.val hw
    rw [moduleCatToCycles_coe] at hcod
    exact hcod.trans hval
  · rintro ⟨w, hw⟩
    exact ⟨w, Subtype.ext ((moduleCatToCycles_coe S w).trans (hw.trans hval.symm))⟩

/-- **Homology-boundary bridge for the negative Tate class** (blueprint.tex
`foundations:tate-def`, Def. 1.11).  The homology class of the cycle `reduceCycle`
representing `x` vanishes in `groupHomology A n` precisely when `x` is a
complete-resolution coboundary.  Via `reduce_eq_d_of_isCompleteResolutionCoboundary`
(and its converse through the surjectivity of `reduce A (n+1)`) this is the
statement that the `groupHomology.π` kernel on cycles is the image of the
inhomogeneous boundary map, transported through the `reduce` chain identification.
Proof deferred. -/
lemma reduceCycle_π_eq_zero_iff (A : Rep k G) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : IsCompleteResolutionCocycle A n x) :
    (groupHomology.π A n).hom (reduceCycle A n x hx) = 0
      ↔ IsCompleteResolutionCoboundary A n x := by
  rw [reduceCycle_π_eq_zero_iff_boundary]
  constructor
  · rintro ⟨w, hw⟩
    -- Surjectivity of `reduce A (n+1)` writes `w = reduce A (n+1) b`.
    obtain ⟨b, rfl⟩ := reduce_surjective A (n + 1) w
    refine (isCompleteResolutionCoboundary_iff A n x).2 ⟨b, ?_⟩
    have hnext : (ComplexShape.down ℕ).next (n + 1) = n :=
      ComplexShape.next_eq' (ComplexShape.down ℕ) rfl
    have hcm := reduce_chainMap A (n + 1) b
    rw [hnext] at hcm
    rw [hcm] at hw
    -- `reduce` injective removes the outer `reduce`, then `valueEquiv` injective.
    have hinj := reduce_injective A n hw
    have := congrArg (dualStandardComplexValueEquiv A n).symm hinj
    rwa [LinearEquiv.symm_apply_apply] at this
  · intro h
    exact reduce_eq_d_of_isCompleteResolutionCoboundary A n x h

/-! ### Coefficient naturality of the negative Tate value-function model

These lemmas expose the coefficient functoriality (`Rep.mapValueFun`) needed to
phrase the per-layer kernel model of the layer inclusion on Tate cohomology at
`i ≤ -2` faithfully: transport of the cocycle/coboundary predicates under a
coefficient change `φ : A ⟶ B`, and naturality of `tateNegClass`. -/

/-- **Naturality of `dualStandardComplexValueEquiv.symm` in the coefficient.**  The
morphism recovered from a transported value function `mapValueFun φ x` is the
morphism recovered from `x` post-composed with `φ`.  Since the negative half
`dualStandardComplex k G` is coefficient-independent, this is just naturality of
`Rep.ofMulActionValueEquiv` transported through the degreewise iso
`dualStandardComplex_xIso`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma dualStandardComplexValueEquiv_symm_mapValueFun {A B : Rep k G} (φ : A ⟶ B) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    (dualStandardComplexValueEquiv B n).symm (Rep.mapValueFun φ x)
      = (dualStandardComplexValueEquiv A n).symm x ≫ φ := by
  rw [dualStandardComplexValueEquiv, dualStandardComplexValueEquiv,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply,
    Rep.ofMulActionValueEquiv_symm_mapValueFun,
    Linear.homCongr_symm_apply, Linear.homCongr_symm_apply]
  simp only [Iso.refl_inv, Category.comp_id, Category.assoc]

/-- **Coefficient transport of the complete-resolution cocycle condition**
(blueprint.tex `foundations:tate-def`, Def. 1.11).  If `x` is a
complete-resolution cocycle for `A`, then `mapValueFun φ x` is one for `B`.  The
transpose (dual-complex) differential is coefficient-independent, so precomposing
the cocycle identity `d (prev n) n ≫ (valueEquiv A n).symm x = 0` with `φ` closes
it. -/
theorem IsCompleteResolutionCocycle.map {A B : Rep k G} {n : ℕ}
    {x : Rep.EquivariantValueFun A (Fin (n + 1) → G)} (φ : A ⟶ B)
    (hx : IsCompleteResolutionCocycle A n x) :
    IsCompleteResolutionCocycle B n (Rep.mapValueFun φ x) := by
  rw [isCompleteResolutionCocycle_iff] at hx ⊢
  rw [dualStandardComplexValueEquiv_symm_mapValueFun, ← Category.assoc, hx,
    Limits.zero_comp]

/-- **Coefficient transport of the complete-resolution coboundary condition**
(blueprint.tex `foundations:tate-def`, Def. 1.11).  If `x` is a
complete-resolution coboundary for `A`, witnessed by `b`, then `mapValueFun φ x`
is one for `B`, witnessed by `mapValueFun φ b`. -/
theorem IsCompleteResolutionCoboundary.map {A B : Rep k G} {n : ℕ}
    {x : Rep.EquivariantValueFun A (Fin (n + 1) → G)} (φ : A ⟶ B)
    (hx : IsCompleteResolutionCoboundary A n x) :
    IsCompleteResolutionCoboundary B n (Rep.mapValueFun φ x) := by
  obtain ⟨b, hb⟩ := (isCompleteResolutionCoboundary_iff A n x).1 hx
  refine (isCompleteResolutionCoboundary_iff B n _).2 ⟨Rep.mapValueFun φ b, ?_⟩
  rw [dualStandardComplexValueEquiv_symm_mapValueFun,
    dualStandardComplexValueEquiv_symm_mapValueFun, ← Category.assoc, hb]

omit [DecidableEq G] in
open scoped Classical in
/-- **Coefficient naturality of `reduce`** (blueprint.tex `foundations:tate-def`,
Def. 1.11).  The duality reduction commutes with coefficient change: reducing the
transported value function `mapValueFun φ x` equals applying the coefficient map
`φ.hom` termwise (`Finsupp.mapRange`) to `reduce A n x`.  Via
`reduce_apply_single_sum` both sides are `∑_y MonoidAlgebra.single y (φ.hom (x (partialProd y)))`.
-/
lemma reduce_mapValueFun {A B : Rep k G} (φ : A ⟶ B) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G)) :
    reduce B n (Rep.mapValueFun φ x)
      = Finsupp.mapRange.linearMap φ.hom.toLinearMap (reduce A n x) := by
  rw [reduce_apply_single_sum, reduce_apply_single_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Rep.mapValueFun_coe]
  rfl

/-- **Coefficient naturality of the reduce-cycle** (blueprint.tex
`foundations:tate-def`, Def. 1.11).  The functorial cycle map
`groupHomology.cyclesMap (id) φ n` sends `reduceCycle A n x hx` to
`reduceCycle B n (mapValueFun φ x) (hx.map φ)`; both have underlying chain
`reduce B n (mapValueFun φ x)` (via `reduce_mapValueFun` and the chains-map
termwise formula), and `iCycles B n` is mono. -/
lemma cyclesMap_reduceCycle {A B : Rep k G} (φ : A ⟶ B) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : IsCompleteResolutionCocycle A n x) :
    groupHomology.cyclesMap (MonoidHom.id G) φ n (reduceCycle A n x hx)
      = reduceCycle B n (Rep.mapValueFun φ x) (hx.map φ) := by
  apply (ModuleCat.mono_iff_injective (groupHomology.iCycles B n)).1 inferInstance
  have h1 := HomologicalComplex.cyclesMap_i (groupHomology.chainsMap (MonoidHom.id G) φ) n
  have hpt := congrArg ModuleCat.Hom.hom h1
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hpt
  have hval := LinearMap.congr_fun hpt (reduceCycle A n x hx)
  simp only [LinearMap.comp_apply] at hval
  rw [hval, iCycles_reduceCycle, iCycles_reduceCycle]
  have hcm := LinearMap.congr_fun
    (groupHomology.chainsMap_id_f_hom_eq_mapRange n φ) (reduce A n x)
  rw [hcm, ← reduce_mapValueFun]

/-- **`tateNegClass` vanishes iff its representing homology class vanishes**
(blueprint.tex `foundations:tate-def`, Def. 1.11).  Since the resolution-
independence iso is an isomorphism, its inverse is injective, so
`map_eq_zero_iff` reduces the vanishing of `tateNegClass A n x hx` to the
vanishing of `groupHomology.π A n` on `reduceCycle A n x hx`. -/
lemma tateNegClass_eq_zero_iff (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : IsCompleteResolutionCocycle A n x) :
    tateNegClass A n x hx = 0
      ↔ (groupHomology.π A n).hom (reduceCycle A n x hx) = 0 := by
  rw [tateNegClass]
  exact map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance)

omit [DecidableEq G] in
attribute [local instance] Fintype.ofFinite in
/-- **Coefficient naturality of the inverse resolution-independence iso**, stated on the
wrapper `tateCohomologyIsoGroupHomology` (objects `groupHomology A n`, `tateCohomology A m`),
so consumers rewrite with it instead of crossing `(groupHomology.functor k G n).obj A`. -/
lemma tateCohomologyIsoGroupHomology_inv_comp_map {A B : Rep k G} (φ : A ⟶ B) (m : ℤ) (n : ℕ)
    (hmn : m = -(n + 1)) [NeZero n] :
    (tateCohomologyIsoGroupHomology A m n hmn).inv ≫ (_root_.tateCohomologyFunctor m).map φ
      = groupHomology.map (MonoidHom.id G) φ n ≫ (tateCohomologyIsoGroupHomology B m n hmn).inv :=
  ((TateCohomology.isoGroupHomology m n hmn).inv.naturality φ).symm

attribute [local instance] Fintype.ofFinite in
/-- **Coefficient naturality of `tateNegClass`** (blueprint.tex
`foundations:tate-def`, Def. 1.11).  The Tate class builder is natural in the
coefficient: applying the Tate cohomology functor's action on `φ : A ⟶ B` to
`tateNegClass A n x hx` yields `tateNegClass B n (mapValueFun φ x) (hx.map φ)`.

Proof route: naturality of the inverse of the resolution-independence iso
`tateCohomologyIsoGroupHomology`, naturality of `groupHomology.π` in the
coefficient (`groupHomology.π_map_apply`), and the reduce-cycle naturality
`cyclesMap_reduceCycle`. -/
theorem tateNegClass_map {A B : Rep k G} (φ : A ⟶ B) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : IsCompleteResolutionCocycle A n x) :
    (_root_.tateCohomologyFunctor (Int.negSucc n)).map φ (tateNegClass A n x hx)
      = tateNegClass B n (Rep.mapValueFun φ x) (hx.map φ) := by
  rw [tateNegClass, tateNegClass, ← ModuleCat.comp_apply,
    tateCohomologyIsoGroupHomology_inv_comp_map, ModuleCat.comp_apply,
    groupHomology.π_map_apply, cyclesMap_reduceCycle]

end TateCohomology
