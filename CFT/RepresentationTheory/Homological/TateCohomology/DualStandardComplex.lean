/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.StandardResolution

public import Mathlib.RepresentationTheory.Homological.Resolution
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Foundations: the `k`-linear (contragredient) dual half of the complete standard resolution

blueprint.tex `foundations:tate-def` (Def. 1.11).

The complete standard resolution `X_•(H)` of the trivial module glues the
*positive* half `Rep.standardComplex k H : ChainComplex (Rep k H) ℕ`
(`X_n = k[H^{n+1}]`) with a dual half across the norm seam, giving a two-sided
`ℤ`-indexed complex.  Blueprint `foundations:tate-def` (Def. 1.11) states literally
`X_n = X_{-1-n} = Z[G^{n+1}]`: the negative term is again the permutation module
`k[H^{n+1}]` of `k`-dimension `|H|^{n+1}`.  This is the classical Tate complete
resolution, whose negative half is the **`k`-linear (contragredient) dual**
`Hom_k(X_n, k)` with the contragredient action `(g · φ) = φ ∘ ρ(g⁻¹)`.  For the
permutation module `X_n`, `Hom_k(X_n, k) ≅ k[H^{n+1}]` (self-dual permutation
module), of `k`-dimension `|H|^{n+1}` — matching the blueprint.

This module constructs the **negative (dual) half** as a genuine cochain complex
of `Rep k H`.  The `k`-linear dual is the internal hom into the trivial module
`k = Rep.trivial k H k`; as a functor of the source object it is the
contravariant functor

  `Rep.kLinearDualFunctor k H := (MonoidalClosed.internalHom).flip.obj (trivial k H k)`
    `: (Rep k H)ᵒᵖ ⥤ Rep k H`,

`X ↦ (X ⟶[Rep k H] k)`.  In `Rep k H` the internal hom `(ihom A).obj B` has
underlying `k`-module `Homₖ(A.V, B.V)`; with `B = k` (dim `1`) this is exactly the
contragredient `k`-linear dual `Homₖ(A.V, k) = Module.Dual k A.V` (cf.
`Representation.dual`), of `k`-dimension `dim A`.  Applying it to
`Rep.standardComplex k H` — after passing to the opposite complex so that the
contravariant functor turns the `ChainComplex` (homological, `down ℕ`) into a
`CochainComplex` (cohomological, `up ℕ`) — yields
`dualStandardComplex k H : CochainComplex (Rep k H) ℕ`, whose term `n` is
`Hom_k(X_n, k)` (of `k`-dimension `|H|^{n+1}`) and whose differential `d n (n+1)`
is the `k`-linear transpose of `(standardComplex k H).d (n+1) n`.

## Main definitions

* `Rep.kLinearDualFunctor k H` — the contravariant `k`-linear (contragredient)
  dual functor `(Rep k H)ᵒᵖ ⥤ Rep k H`, `X ↦ Hom_k(X, k)`.
* `TateCohomology.dualStandardComplex k H : CochainComplex (Rep k H) ℕ` — the
  `k`-linear dual of `Rep.standardComplex k H`, the negative half of the complete
  standard resolution.

## TODO / follow-up tasks

* `dualStandardComplex_xIso n` — the degreewise identification of the term `n`
  with the `k`-dual of `k[H^{n+1}]`, witnessing that `X_{-1-n} ≅ k[H^{n+1}]` is a
  finitely generated free `k[H]`-module of rank `|H|^n` (equivalently
  `k`-dimension `|H|^{n+1}`).  Deferred to
  `foundations-10-1-3-1-1-1-1-1-1-1-1-1`.
* structural rewrite lemmas identifying the dual differentials with the
  transpose of `Rep.standardComplex.d`.  Deferred to
  `foundations-10-1-3-1-1-1-1-1-1-1-1-2`.
-/

@[expose] public section

open CategoryTheory MonoidalClosed

universe u v

namespace Rep

variable (k : Type u) [CommRing k] (H : Type v) [Group H]

/-- The contravariant **`k`-linear (contragredient) dual functor**
`X ↦ Hom_k(X, k)` on `Rep k H`, i.e. the internal hom into the trivial module
`k`.  On underlying `k`-modules this is `Module.Dual k X.V` with the
contragredient `H`-action (cf. `Representation.dual`).

blueprint.tex `foundations:tate-def` (Def. 1.11): the negative part of the
complete standard resolution is `X_{-1-n} = Hom_k(X_n, k) ≅ k[H^{n+1}]`, the
`k`-linear dual of the positive part. -/
@[implicit_reducible]
noncomputable def kLinearDualFunctor : (Rep k H)ᵒᵖ ⥤ Rep k H :=
  (MonoidalClosed.internalHom (C := Rep k H)).flip.obj (Rep.trivial k H k)

@[simp]
lemma kLinearDualFunctor_obj (X : (Rep k H)ᵒᵖ) :
    (kLinearDualFunctor k H).obj X = (ihom X.unop).obj (Rep.trivial k H k) := rfl

lemma kLinearDualFunctor_map {X Y : (Rep k H)ᵒᵖ} (f : X ⟶ Y) :
    (kLinearDualFunctor k H).map f = (MonoidalClosed.pre f.unop).app (Rep.trivial k H k) := rfl

/-- The contravariant `k`-linear dual functor preserves zero morphisms:
`pre 0 = 0`. -/
noncomputable instance : (kLinearDualFunctor k H).PreservesZeroMorphisms where
  map_zero X Y := by
    rw [kLinearDualFunctor_map]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_pre, show (Quiver.Hom.unop (0 : X ⟶ Y)) = 0 from rfl,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
    exact (CategoryTheory.Adjunction.homAddEquiv_symm_zero
      (ihom.adjunction (Opposite.unop Y)) _ _).symm

variable {k H}

/-- **Self-duality of a finite permutation module.**  For a finite `H`-set `S`, the
permutation representation `k[S] = Rep.ofMulAction k H S` is isomorphic to its
`k`-linear (contragredient) dual `Hom_k(k[S], k) = (ihom (ofMulAction k H S)).obj
(trivial k H k)`, via the dual-basis map `single s 1 ↦ (s-coordinate functional)`.

The underlying `k`-linear iso is `Module.Basis.toDualEquiv` for the standard
basis `Finsupp.basisSingleOne`; `H`-equivariance holds because both the
permutation action and the contragredient action permute the (dual) basis by the
`H`-action on `S` (`g · e_s = e_{g•s}` and `g · e_s^* = e_{g•s}^*`).

blueprint.tex `foundations:tate-def` (Def. 1.11): for the permutation module
`X_n = k[H^{n+1}]`, `Hom_k(X_n, k) ≅ k[H^{n+1}]` (self-dual permutation module). -/
noncomputable def ofMulActionDualIso (S : Type u) [MulAction H S] [Fintype S]
    [DecidableEq S] :
    Rep.ofMulAction k H S ≅ (ihom (Rep.ofMulAction k H S)).obj (Rep.trivial k H k) := by
  classical
  set b : Module.Basis S k (MonoidAlgebra k S) := MonoidAlgebra.basis S k with hb_def
  have hb : ∀ (g : H) (i : S), (Representation.ofMulAction k H S) g (b i) = b (g • i) := by
    intro g i
    simp [hb_def, MonoidAlgebra.basis, Representation.ofMulAction_single]
  refine Rep.mkIso (Representation.Equiv.mk b.toDualEquiv (fun g => ?_))
  refine b.ext fun i => b.ext fun j => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.toDualEquiv_apply, hb, Module.Basis.toDual_apply,
    Representation.linHom_apply, Representation.trivial_apply, eq_inv_smul_iff]

/-- The underlying `k`-linear map of the self-duality `ofMulActionDualIso` is the
standard dual-basis map `Module.Basis.toDual` for `Finsupp.basisSingleOne`. -/
@[simp]
lemma ofMulActionDualIso_hom_hom_apply (S : Type u) [MulAction H S] [Fintype S]
    [DecidableEq S] (v : MonoidAlgebra k S) :
    (ofMulActionDualIso (k := k) (H := H) S).hom.hom v
      = (MonoidAlgebra.basis S k).toDual v := rfl

end Rep

namespace TateCohomology

open Rep

variable (k : Type u) [CommRing k] (H : Type u) [Group H]

/-- The **`k`-linear (contragredient) dual of the standard resolution**, i.e. the
negative (dual) half of the complete standard resolution `X_•(H)` as a cochain
complex of `Rep k H`.

Term `n` is `Hom_k(X_n, k)` (the internal hom of `X_n = k[H^{n+1}]` into the
trivial module `k`), of `k`-dimension `|H|^{n+1}` — realizing the blueprint's
`X_{-1-n} = Z[G^{n+1}]` (self-dual permutation module) — and the differential
`d n (n+1)` is the `k`-linear transpose of `(Rep.standardComplex k H).d (n+1) n`.

It is obtained by transporting `Rep.standardComplex k H : ChainComplex (Rep k H) ℕ`
to the opposite complex (a `CochainComplex (Rep k H)ᵒᵖ ℕ`, since `(down ℕ).symm =
up ℕ`) and then applying the covariant lift of the contravariant dual functor
`Rep.kLinearDualFunctor k H`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
@[implicit_reducible]
noncomputable def dualStandardComplex : CochainComplex (Rep k H) ℕ :=
  ((kLinearDualFunctor k H).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    ((HomologicalComplex.opFunctor (Rep k H) (ComplexShape.down ℕ)).obj
      (Opposite.op (Rep.standardComplex k H)))

/-- The `n`-th term of the `k`-linear dual standard complex is
`Hom_k(X_n, k) = (ihom X_n).obj (trivial k H k)`, of `k`-dimension `|H|^{n+1}`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma dualStandardComplex_X (n : ℕ) :
    (dualStandardComplex k H).X n =
      (ihom ((Rep.standardComplex k H).X n)).obj (Rep.trivial k H k) := rfl

/-- **Structural rewrite lemma for the dual differential** (the `d_def`-analogue of
`Rep.standardComplex.d_def`): the differential `d n (n+1)` of the `k`-linear
dual standard complex is the `k`-linear transpose (`MonoidalClosed.pre`) of the
positive-part differential `(Rep.standardComplex k H).d (n+1) n`, evaluated at the
trivial module `k`.

By construction `dualStandardComplex` is `(kLinearDualFunctor).mapHomologicalComplex`
applied to the opposite complex, so `d n (n+1) = (kLinearDualFunctor).map`
applied to `((Rep.standardComplex k H).d (n+1) n).op`, which unfolds to the
transpose `pre`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
@[simp]
lemma dualStandardComplex_d (n : ℕ) :
    (dualStandardComplex k H).d n (n + 1) =
      (MonoidalClosed.pre ((Rep.standardComplex k H).d (n + 1) n)).app
        (Rep.trivial k H k) := rfl

/-- `dualStandardComplex k H` *is* `standardCochain (trivial k H k)` — the `rfl`-API unfolding
point of the two wrappers, so that the coresolution transfer below does not have to unfold
either `def` (PORT_STANDARD.md rule 2/3; added by task `port-foundations-l02-1` together with
the `implicit_reducible` tag on `dualStandardComplex`). -/
lemma dualStandardComplex_eq_standardCochain :
    dualStandardComplex k H = TateCohomology.standardCochain (Rep.trivial k H k) := rfl

/-- **The underlying `k`-module complex of the negative (dual) half is a `k`-split
coresolution of `k`.**  The complex of `k`-modules obtained by forgetting the
`H`-action from `dualStandardComplex k H` is `k`-split homotopy equivalent to `k`
concentrated in cohomological degree `0`.

This is the `k`-linear (contragredient) dual of Mathlib's positive extra-degeneracy
homotopy equivalence `Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv`, which
exhibits the positive half as a `k`-split *resolution* of `k` (`HomotopyEquiv` to
`single₀ k`, target `k`, not `0`).  Dually the negative half is a `k`-split
*coresolution* of `k`: its cohomology is `k` in degree `0`, so it is emphatically
**not** null-homotopic on its own — only the whole two-sided complete complex,
glued across the norm seam `∂₀ = ε ≫ μ`, is acyclic.

Proof by reuse: `dualStandardComplex k H` is *definitionally*
`TateCohomology.standardCochain (Rep.trivial k H k)` — both are
`(internalHom.flip.obj (trivial k H k)).mapHomologicalComplex (up ℕ)` applied to
the opposite of `Rep.standardComplex k H` (`kLinearDualFunctor k H = ihomInto
(trivial k H k)`, and `(opFunctor …).obj (op X) = X.op`).  The target
`HomologicalComplex.single … (up ℕ) 0` is `CochainComplex.single₀` by definition.
So this is exactly `TateCohomology.standardCochain_forget₂_homotopyEquiv
(Rep.trivial k H k)` — the sorry-free ModuleCat-level coresolution homotopy
equivalence built in `CFT/Foundations/StandardResolution.lean` by transporting
Mathlib's positive `forget₂ToModuleCatHomotopyEquiv` through the additive
contravariant internal-hom functor.  No re-derivation of the dual functor is
needed.

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19). -/
theorem dualStandardComplex_forget₂_homotopyEquiv :
    Nonempty (HomotopyEquiv
      (((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (dualStandardComplex k H))
      ((HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj
        ((forget₂ (Rep k H) (ModuleCat k)).obj (Rep.trivial k H k)))) :=
  dualStandardComplex_eq_standardCochain k H ▸
    ⟨TateCohomology.standardCochain_forget₂_homotopyEquiv (Rep.trivial k H k)⟩

variable [Fintype H] [DecidableEq H]

/-- **Degreewise identification of the dual standard complex** (blueprint.tex
`foundations:tate-def`, Def. 1.11).  The `n`-th term of the `k`-linear dual
standard complex is isomorphic to the permutation module `k[H^{n+1}] =
Rep.ofMulAction k H (Fin (n+1) → H)`, i.e. `X_{-1-n} ≅ k[H^{n+1}]`.

This realizes literally the blueprint identity `X_n = X_{-1-n} = Z[G^{n+1}]`: the
negative (dual) term is again the permutation module of `k`-dimension
`|H|^{n+1}`, hence a finitely generated free `k[H]`-module of rank `|H|^n`.

The iso is assembled from the contravariant dual functor applied to the standard
identification `Rep.standardComplex.xIso` (`X_n ≅ k[H^{n+1}]`) followed by the
self-duality `Rep.ofMulActionDualIso` of the finite permutation module
`k[H^{n+1}]`. -/
@[implicit_reducible]
noncomputable def dualStandardComplex_xIso (n : ℕ) :
    (dualStandardComplex k H).X n ≅ Rep.ofMulAction k H (Fin (n + 1) → H) :=
  (kLinearDualFunctor k H).mapIso (Rep.standardComplex.xIso k H n).symm.op ≪≫
    (Rep.ofMulActionDualIso (k := k) (H := H) (Fin (n + 1) → H)).symm

/-- The forward map of `dualStandardComplex_xIso` is the inverse of the self-duality
`Rep.ofMulActionDualIso`, since the dual-functor factor is the identity iso
(`Rep.standardComplex.xIso = Iso.refl`). -/
lemma dualStandardComplex_xIso_hom (n : ℕ) :
    (dualStandardComplex_xIso k H n).hom
      = (Rep.ofMulActionDualIso (k := k) (H := H) (Fin (n + 1) → H)).inv := by
  rfl

/-- The inverse map of `dualStandardComplex_xIso` is the forward self-duality
`Rep.ofMulActionDualIso`, since the dual-functor factor is the identity iso
(`Rep.standardComplex.xIso = Iso.refl`). -/
lemma dualStandardComplex_xIso_inv (n : ℕ) :
    (dualStandardComplex_xIso k H n).inv
      = (Rep.ofMulActionDualIso (k := k) (H := H) (Fin (n + 1) → H)).hom := by
  rfl

end TateCohomology
