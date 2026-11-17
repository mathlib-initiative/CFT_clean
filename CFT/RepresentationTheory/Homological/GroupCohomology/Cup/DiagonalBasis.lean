/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplex

public import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Permutation-module infrastructure for the diagonal formulas (`cup:tate`)

blueprint.tex `\label{cup:tate}` (proof, lines ~2035–2050).

The explicit degree formulas for the diagonal approximation
`φ_{p,q} : X_{p+q} ⟶ X_p ⊗ X_q` on the complete standard resolution
`X := TateCohomology.completeStandardComplex k H` (finite `H`) act on the
*basis tuples* of the permutation modules `k[H^m]` sitting in each degree.  This
file assembles the reusable substrate those formulas consume; it introduces no
`φ` formulas itself.

## Main declarations

* `groupCohomology.termEntries : ℤ → ℕ` — the number of `H`-entries in the basis tuple
  of the degree-`p` term: `p + 1` for `p ≥ 0`, and `-p` for `p < 0`.
* `groupCohomology.termIso` — the unified identification
  `X.X p ≅ Rep.ofMulAction k H (Fin (termEntries p) → H)` for **all** `p : ℤ`,
  transporting `Rep.standardComplex.xIso` (`p ≥ 0`) and
  `TateCohomology.dualStandardComplex_xIso` (`p < 0`) through the two
  degreewise identifications `completeStandardComplex.X_ofNat` / `X_negSucc`.
* `groupCohomology.ofMulActionTensorIso` — the tensor identification
  `Rep.ofMulAction k H S ⊗ Rep.ofMulAction k H T ≅ Rep.ofMulAction k H (S × T)`
  (diagonal action ↦ product action), built from Mathlib's monoidal
  `linearization` functor.
* `groupCohomology.freeHom` — the equivariant free-map builder: an `H`-equivariant
  function on the basis set `S` extends to an `H`-module hom out of
  `Rep.ofMulAction k H S`.

## Reuse

`cup:tate` is a `build` node.  Everything here is a thin transport over existing
Mathlib API (`Rep.standardComplex.xIso`, `Rep.linearization` monoidal structure,
`Finsupp.lift`) and the foundations layer
(`completeStandardComplex`, `dualStandardComplex_xIso`); nothing is redefined.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

-- Route P (p15-finite-refactor-2-4, Cup terminal acceptance sweep): `[Fintype H]`
-- is now GENERALIZED to `[Finite H]`, the flip deferred by p15-finite-refactor-2-1.
-- The diagonal-basis definitions in this file (`termIso`, `mixedDomainIso`,
-- `phiPosNeg`, …) genuinely consume the enumeration at a definition boundary and are
-- compared by `rfl` downstream (`groupCohomology.TateExplicit`). The whole downstream rfl-cone
-- is now migrated to `[Finite _]` with an ambient `Fintype.ofFinite`, so both sides of
-- every such `rfl` carry the SAME `Fintype.ofFinite`-derived enumeration and are defeq
-- by proof irrelevance — the former non-defeq Fintype diamond dissolves. The
-- `Fintype H` data still needed by the bodies is supplied by the local instance below.
-- PORT (PORT_STANDARD.md rule 1): the source file made this available with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids. Every statement
-- of this file mentions `completeStandardComplex k H`, whose `[Fintype H]` argument has to be
-- produced from the ambient `[Finite H]`, so the derived instance is declared here instead: `local`
-- (it does not leak out of this file) and unique (every statement in the file, and hence both sides
-- of every downstream `rfl`, carries the same enumeration).

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [hfinH : Finite H] [DecidableEq H]

include hfinH in
noncomputable
local instance
    fintypeOfFiniteH_RepresentationTheory_Homological_GroupCohomology_Cup_DiagonalBasis :
    Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

/-- The number of `H`-entries in the basis tuple of the degree-`p` term of the
complete standard resolution: `p + 1` for `p ≥ 0`, and `-p` for `p < 0`
(i.e. `n + 1` in degree `-1-n`).

blueprint.tex `cup:tate` (proof, degree bookkeeping, lines ~2035–2050). -/
@[implicit_reducible]
def termEntries : ℤ → ℕ
  | (n : ℕ) => n + 1
  | Int.negSucc n => n + 1

@[simp] lemma termEntries_ofNat (n : ℕ) : termEntries (n : ℤ) = n + 1 := rfl

@[simp] lemma termEntries_negSucc (n : ℕ) : termEntries (Int.negSucc n) = n + 1 := rfl

/-- **Unified term identification** `X_p ≅ k[H^{termEntries p}]` for every
`p : ℤ`.  For `p = n ≥ 0` this is `Rep.standardComplex.xIso` transported through
`completeStandardComplex.X_ofNat`; for `p = -1-n < 0` it is
`TateCohomology.dualStandardComplex_xIso` transported through
`completeStandardComplex.X_negSucc`.  Both halves land in the permutation module
`Rep.ofMulAction k H (Fin (termEntries p) → H)` with the manifest
left-multiplication `H`-action.

blueprint.tex `cup:tate` (proof, identification `X_n = X_{-1-n} = Z[G^{n+1}]`). -/
@[implicit_reducible]
noncomputable def termIso :
    ∀ p : ℤ, (X).X p ≅ Rep.ofMulAction k H (Fin (termEntries p) → H)
  | (n : ℕ) =>
      eqToIso (completeStandardComplex.X_ofNat k H n) ≪≫ Rep.standardComplex.xIso k H n
  | Int.negSucc n =>
      eqToIso (completeStandardComplex.X_negSucc k H n) ≪≫ dualStandardComplex_xIso k H n

section TensorIso

variable {H}
variable (S T : Type u) [MulAction H S] [MulAction H T]

/-- Underlying type-level identification
`Action.ofMulAction H S ⊗ Action.ofMulAction H T ≅ Action.ofMulAction H (S × T)`:
the diagonal `H`-action on the categorical (cartesian) product of the two
`H`-sets is the product `MulAction` on `S × T`. -/
@[implicit_reducible]
noncomputable def actionOfMulActionProdIso :
    Action.ofMulAction H S ⊗ Action.ofMulAction H T ≅ Action.ofMulAction H (S × T) :=
  Action.mkIso (Iso.refl _) (fun _ => rfl)

variable (H)

/-- **Tensor of permutation modules.** The monoidal tensor product of the two
permutation modules `k[S]` and `k[T]` (diagonal `H`-action) is the permutation
module `k[S × T]` of the product `H`-set.

Assembled from Mathlib's monoidal `Rep.linearization` functor: the two factors
are `linearizationOfMulActionIso`-identified with linearizations of the type-level
`H`-sets, combined by the lax-monoidal comparison `μIso`, then the type-level
product `actionOfMulActionProdIso` is linearized and identified back.

blueprint.tex `cup:tate` (proof, `X_p ⊗ X_q = Z[G^{...}]`). -/
@[implicit_reducible]
noncomputable def ofMulActionTensorIso :
    Rep.ofMulAction k H S ⊗ Rep.ofMulAction k H T ≅ Rep.ofMulAction k H (S × T) :=
  tensorIso (Rep.linearizationOfMulActionIso k H S).symm
      (Rep.linearizationOfMulActionIso k H T).symm
    ≪≫ Functor.Monoidal.μIso (Rep.linearization k H) _ _
    ≪≫ (Rep.linearization k H).mapIso (actionOfMulActionProdIso S T)
    ≪≫ Rep.linearizationOfMulActionIso k H (S × T)

end TensorIso

section FreeHom

variable {H}
variable {S : Type u} [MulAction H S] (A : Rep k H)

/-- **Equivariant free-map builder.** An `H`-equivariant function `f : S → A`
(where `A` is a `k`-linear `H`-representation) extends uniquely to an `H`-module
homomorphism `k[S] = Rep.ofMulAction k H S ⟶ A`, by `k`-linear extension over the
permutation basis (`Finsupp.lift`).  The intertwining condition is discharged
from the pointwise equivariance `hf` of `f` on basis elements.

The `φ`-formula tasks (`cup-12-1-1-2..5`) invoke this with `A` a permutation
module and `f` the manifest left-multiplication-equivariant tuple maps.

blueprint.tex `cup:tate` (proof, the degree formulas are defined on basis tuples). -/
@[implicit_reducible]
noncomputable def freeHom {A : Rep k H} (f : S → A)
    (hf : ∀ (h : H) (s : S), f (h • s) = A.ρ h (f s)) :
    Rep.ofMulAction k H S ⟶ A :=
  -- BUMP (B.1): `Rep.ofMulAction k H S` now has carrier `k[S]`; `Finsupp.lift` is
  -- precomposed with `MonoidAlgebra.coeffLinearEquiv` (as in `Rep.leftRegularHom`).
  Rep.ofHom ⟨Finsupp.lift A k S f ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap, fun h => by
    refine MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp [hf]⟩

omit [Finite H] [DecidableEq H] in
@[simp] lemma freeHom_hom_single {A : Rep k H} (f : S → A)
    (hf : ∀ (h : H) (s : S), f (h • s) = A.ρ h (f s)) (s : S) (r : k) :
    (freeHom (k := k) f hf).hom (MonoidAlgebra.single s r) = r • f s := by
  simp [freeHom]

end FreeHom

section MixedDiagonal

/-!
## Mixed diagonal families `φ_{p,-p-q}`, `φ_{-p-q,p}` (`p ≥ 0`, `q ≥ 1`)

blueprint.tex `cup:tate` (proof, first `p≥0,q≥1` block, lines ~2040–2044).

The common domain is `X_{-q}` (degree `p + (-p-q) = -q` and `(-p-q) + p = -q`),
whose basis tuples are `(σ₁,…,σ_q)` (a `Fin q`-indexed tuple, since a
negative-degree term of degree `-q` carries `q` entries).  Each family is a
finite sum over the `τ`-block `(τ₁,…,τ_p) ∈ H^p` (`Finset.univ` over `Fin p → H`,
finite because `H` is a `Fintype`):

* `φ_{p,-p-q}(σ₁,…,σ_q) = Σ_τ (σ₁,τ₁,…,τ_p) ⊗ (τ_p,…,τ₁,σ₁,…,σ_q)`;
* `φ_{-p-q,p}(σ₁,…,σ_q) = Σ_τ (σ₁,…,σ_q,τ₁,…,τ_p) ⊗ (τ_p,…,τ₁,σ_q)`.

The reversed block `(τ_p,…,τ₁)` is `t ∘ Fin.rev`.  Each family is delivered as an
`H`-module hom `X_{-q} ⟶ X_p ⊗ X_{-p-q}` (resp. `⟶ X_{-p-q} ⊗ X_p`), transported
through `termIso` and `ofMulActionTensorIso`.
-/

variable {H}

/-- `termEntries (-(q)) = q` for `q ≥ 1`: a degree `-q` term carries `q` entries. -/
lemma termEntries_neg (q : ℕ) [NeZero q] : termEntries (-(q : ℤ)) = q := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 :=
    ⟨q - 1, by have := Nat.pos_of_ne_zero (NeZero.ne q); omega⟩
  rw [show (-(((n + 1 : ℕ)) : ℤ)) = Int.negSucc n by rfl, termEntries_negSucc]

/-- `termEntries (-p-q) = p + q` for `q ≥ 1`. -/
lemma termEntries_neg_add (p q : ℕ) [NeZero q] :
    termEntries (-(p : ℤ) - (q : ℤ)) = p + q := by
  have hne : NeZero (p + q) := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne q); omega⟩
  rw [show (-(p : ℤ) - (q : ℤ)) = -(((p + q : ℕ)) : ℤ) by push_cast; ring]
  exact termEntries_neg (p + q)

variable (p q : ℕ)

/-- The last entry `σ_q` of a basis tuple `σ = (σ₁,…,σ_q)` (`q ≥ 1`). -/
@[implicit_reducible]
def sigmaLast [NeZero q] (σ : Fin q → H) : H :=
  σ ⟨q - 1, by have := Nat.pos_of_ne_zero (NeZero.ne q); omega⟩

/-- The basis-tuple function of `φ_{p,-p-q}`:
`σ ↦ Σ_τ (σ₁,τ₁,…,τ_p) ⊗ (τ_p,…,τ₁,σ₁,…,σ_q)`, valued in the permutation
module `k[(H^{p+1}) × (H^{p+q})]`.

blueprint.tex `cup:tate` (proof, `φ_{p,-p-q}` formula, line ~2041). -/
@[implicit_reducible]
noncomputable def phiPosNeg_f [NeZero q] :
    (Fin q → H) → Rep.ofMulAction k H ((Fin (p + 1) → H) × (Fin (p + q) → H)) :=
  fun σ => ∑ t : Fin p → H,
    MonoidAlgebra.single (Fin.cons (σ 0) t, Fin.append (fun j => t j.rev) σ) (1 : k)

/-- The basis-tuple function of `φ_{-p-q,p}`:
`σ ↦ Σ_τ (σ₁,…,σ_q,τ₁,…,τ_p) ⊗ (τ_p,…,τ₁,σ_q)`, valued in the permutation
module `k[(H^{p+q}) × (H^{p+1})]`.

blueprint.tex `cup:tate` (proof, `φ_{-p-q,p}` formula, line ~2043). -/
@[implicit_reducible]
noncomputable def phiNegPos_f [NeZero q] :
    (Fin q → H) → Rep.ofMulAction k H ((Fin (p + q) → H) × (Fin (p + 1) → H)) :=
  fun σ => ∑ t : Fin p → H,
    MonoidAlgebra.single
      ((fun i => Fin.append σ t (finCongr (Nat.add_comm p q) i)),
        Fin.snoc (fun j => t j.rev) (sigmaLast q σ)) (1 : k)

omit [Finite H] [DecidableEq H] in
/-- Diagonal left multiplication commutes with `Fin.cons` on `Fin _ → H`. -/
lemma smul_fin_cons {n : ℕ} (h a : H) (u : Fin n → H) :
    h • Fin.cons a u = Fin.cons (h • a) (h • u) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

omit [Finite H] [DecidableEq H] in
/-- Diagonal left multiplication commutes with `Fin.append` on `Fin _ → H`. -/
lemma smul_fin_append {m n : ℕ} (h : H) (v : Fin m → H) (w : Fin n → H) :
    h • Fin.append v w = Fin.append (h • v) (h • w) := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

omit [Finite H] [DecidableEq H] in
/-- Diagonal left multiplication commutes with `Fin.snoc` on `Fin _ → H`. -/
lemma smul_fin_snoc {n : ℕ} (h a : H) (u : Fin n → H) :
    h • Fin.snoc u a = Fin.snoc (h • u) (h • a) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

omit [DecidableEq H] in
/-- Left-multiplication equivariance of the `φ_{p,-p-q}` basis-tuple function.
The common `H`-action is the diagonal left multiplication on every entry, which
commutes with the `τ`-summation (a change of summation variable `τ ↦ h·τ`).

blueprint.tex `cup:tate` (proof; the formulas are manifestly `H`-equivariant). -/
theorem phiPosNeg_f_equivariant [NeZero q] :
    ∀ (h : H) (σ : Fin q → H),
      phiPosNeg_f k p q (h • σ)
        = (Rep.ofMulAction k H ((Fin (p + 1) → H) × (Fin (p + q) → H))).ρ h
            (phiPosNeg_f k p q σ) := by
  intro h σ
  simp only [phiPosNeg_f, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm h⁻¹) _ _ (fun t => ?_)
  simp only [MulAction.toPerm_apply, Representation.ofMulAction_single]
  congr 1
  rw [Prod.smul_mk, smul_fin_cons, smul_fin_append, Prod.mk.injEq]
  refine ⟨by simp [Pi.smul_apply], ?_⟩
  congr 1
  funext j
  simp [Pi.smul_apply]

omit [DecidableEq H] in
/-- Left-multiplication equivariance of the `φ_{-p-q,p}` basis-tuple function.

blueprint.tex `cup:tate` (proof; the formulas are manifestly `H`-equivariant). -/
theorem phiNegPos_f_equivariant [NeZero q] :
    ∀ (h : H) (σ : Fin q → H),
      phiNegPos_f k p q (h • σ)
        = (Rep.ofMulAction k H ((Fin (p + q) → H) × (Fin (p + 1) → H))).ρ h
            (phiNegPos_f k p q σ) := by
  intro h σ
  simp only [phiNegPos_f, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm h⁻¹) _ _ (fun t => ?_)
  simp only [MulAction.toPerm_apply, Representation.ofMulAction_single]
  congr 1
  rw [Prod.smul_mk, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · funext i
    simp only [Pi.smul_apply]
    rw [← Pi.smul_apply h (Fin.append σ (h⁻¹ • t)), smul_fin_append, smul_inv_smul]
  · rw [smul_fin_snoc]
    have h1 : (fun j : Fin p => t j.rev)
        = h • fun j : Fin p => (h⁻¹ • t) j.rev := by
      funext j; simp [Pi.smul_apply]
    have h2 : sigmaLast q (h • σ) = h • sigmaLast q σ := by
      simp [sigmaLast, Pi.smul_apply]
    rw [h1, h2]

variable (H)

/-- Domain identification `X_{-q} ≅ k[H^q]` for `q ≥ 1`. -/
@[implicit_reducible]
noncomputable def mixedDomainIso [NeZero q] :
    (completeStandardComplex k H).X (-(q : ℤ)) ≅ Rep.ofMulAction k H (Fin q → H) :=
  termIso k H (-(q : ℤ)) ≪≫ eqToIso (by rw [termEntries_neg q])

-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, the iso
-- composite `termIso ≪≫ eqToIso _` (the same shape as `mixedDomainIso` above; task port-cup-l09-1,
-- verdict: dashboard/definitions/groupCohomology.mixedNegIso.json).
/-- Codomain factor `X_{-p-q} ≅ k[H^{p+q}]` for `q ≥ 1`. -/
@[implicit_reducible]
noncomputable def mixedNegIso [NeZero q] :
    (completeStandardComplex k H).X (-(p : ℤ) - (q : ℤ))
      ≅ Rep.ofMulAction k H (Fin (p + q) → H) :=
  termIso k H (-(p : ℤ) - (q : ℤ)) ≪≫ eqToIso (by rw [termEntries_neg_add p q])

/-- `.inv` of `mixedNegIso`: the module reindex `eqToHom` followed by `termIso.inv` — the API
lemma consumers rewrite with instead of unfolding `mixedNegIso` (port-cup-l09-1). -/
lemma mixedNegIso_inv [NeZero q] :
    (mixedNegIso k H p q).inv
      = eqToHom (by rw [termEntries_neg_add p q]) ≫ (termIso k H (-(p : ℤ) - (q : ℤ))).inv := by
  rw [mixedNegIso, Iso.trans_inv, eqToIso.inv]

-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, literally
-- `termIso k H (p : ℤ)` renamed (task port-cup-l06-1; verdict:
-- dashboard/definitions/groupCohomology.mixedPosIso.json).
/-- Codomain factor `X_p ≅ k[H^{p+1}]` for `p ≥ 0`. -/
@[implicit_reducible]
noncomputable def mixedPosIso :
    (completeStandardComplex k H).X (p : ℤ) ≅ Rep.ofMulAction k H (Fin (p + 1) → H) :=
  termIso k H (p : ℤ)

/-- **The mixed diagonal family `φ_{p,-p-q}`** (`p ≥ 0`, `q ≥ 1`), an `H`-module
hom `X_{-q} ⟶ X_p ⊗ X_{-p-q}` given on basis tuples by
`(σ₁,…,σ_q) ↦ Σ_τ (σ₁,τ₁,…,τ_p) ⊗ (τ_p,…,τ₁,σ₁,…,σ_q)`.

blueprint.tex `cup:tate` (proof, `φ_{p,-p-q}`, line ~2041). -/
@[implicit_reducible]
noncomputable def phiPosNeg [NeZero q] :
    (completeStandardComplex k H).X (-(q : ℤ))
      ⟶ (completeStandardComplex k H).X (p : ℤ)
          ⊗ (completeStandardComplex k H).X (-(p : ℤ) - (q : ℤ)) :=
  (mixedDomainIso k H q).hom
    ≫ freeHom (k := k) (phiPosNeg_f k p q) (phiPosNeg_f_equivariant k p q)
    ≫ (ofMulActionTensorIso k H (Fin (p + 1) → H) (Fin (p + q) → H)).inv
    ≫ MonoidalCategory.tensorHom (mixedPosIso k H p).inv (mixedNegIso k H p q).inv

/-- **The mixed diagonal family `φ_{-p-q,p}`** (`p ≥ 0`, `q ≥ 1`), an `H`-module
hom `X_{-q} ⟶ X_{-p-q} ⊗ X_p` given on basis tuples by
`(σ₁,…,σ_q) ↦ Σ_τ (σ₁,…,σ_q,τ₁,…,τ_p) ⊗ (τ_p,…,τ₁,σ_q)`.

blueprint.tex `cup:tate` (proof, `φ_{-p-q,p}`, line ~2043). -/
@[implicit_reducible]
noncomputable def phiNegPos [NeZero q] :
    (completeStandardComplex k H).X (-(q : ℤ))
      ⟶ (completeStandardComplex k H).X (-(p : ℤ) - (q : ℤ))
          ⊗ (completeStandardComplex k H).X (p : ℤ) :=
  (mixedDomainIso k H q).hom
    ≫ freeHom (k := k) (phiNegPos_f k p q) (phiNegPos_f_equivariant k p q)
    ≫ (ofMulActionTensorIso k H (Fin (p + q) → H) (Fin (p + 1) → H)).inv
    ≫ MonoidalCategory.tensorHom (mixedNegIso k H p q).inv (mixedPosIso k H p).inv

end MixedDiagonal

section NegativeDiagonal

/-!
## The negative-diagonal formula `φ_{-p,-q}` (`p, q ≥ 1`)

blueprint.tex `cup:tate` (proof, the `p,q ≥ 1` line, ~2038):

  `φ_{-p,-q}(σ₁,…,σ_{p+q}) = (σ₁,…,σ_p) ⊗ (σ_{p+1},…,σ_{p+q})`,

i.e. split the `(p+q)`-entry negative-degree standard basis tuple into its first
`p` and last `q` entries (no shared entry — in negative degree the indexing
tuples carry one fewer entry than in the nonnegative range).

We parametrise `p, q ≥ 1` as `p = a + 1`, `q = b + 1` with `a b : ℕ`, so the
integers `-(a+1)`, `-(b+1)`, `-(a+b+2)` reduce definitionally to `Int.negSucc`
and `termEntries` of them reduces to `a+1`, `b+1`, `a+b+2` respectively.
-/

variable {H}

/-- The basis-tuple split underlying `φ_{-p,-q}` with `p = a+1`, `q = b+1`: send a
`(a+b+2)`-entry tuple `(σ₁,…,σ_{p+q})` to its first `p = a+1` entries paired with
its last `q = b+1` entries, `(σ₁,…,σ_p) ⊗ (σ_{p+1},…,σ_{p+q})`.

blueprint.tex `cup:tate` (proof, `p,q ≥ 1` line). -/
@[implicit_reducible]
def negSplitFun (a b : ℕ) :
    (Fin (a + b + 2) → H) → (Fin (a + 1) → H) × (Fin (b + 1) → H) :=
  fun f => (fun i => f ⟨i, by omega⟩, fun j => f ⟨a + 1 + j, by omega⟩)

omit [Finite H] [DecidableEq H] in
/-- The basis split is `H`-equivariant for the componentwise left-multiplication
action on tuples (and the product action on the target). -/
lemma negSplitFun_smul (a b : ℕ) (h : H) (f : Fin (a + b + 2) → H) :
    negSplitFun a b (h • f) = h • negSplitFun a b f := rfl

variable (H)

/-- **Negative-diagonal formula** `φ_{-p,-q} : X_{-(p+q)} ⟶ X_{-p} ⊗ X_{-q}` for
`p = a+1 ≥ 1`, `q = b+1 ≥ 1`, defined on the negative-degree standard basis
tuples by `(σ₁,…,σ_{p+q}) ↦ (σ₁,…,σ_p) ⊗ (σ_{p+1},…,σ_{p+q})` (split into the
first `p` and last `q` entries, no shared entry).

The map is assembled by transport: `termIso` identifies each degree term with a
permutation module `k[H^m]`; the equivariant `freeHom` realises the tuple split
`negSplitFun` `k`-linearly into `k[H^{a+1} × H^{b+1}]`; and `ofMulActionTensorIso`
together with `termIso` on the two factors identifies that with `X_{-p} ⊗ X_{-q}`.

blueprint.tex `cup:tate` (proof, `p,q ≥ 1` line, ~2038). -/
@[implicit_reducible]
noncomputable def φneg (a b : ℕ) :
    (X).X (-(↑(a + b + 2) : ℤ)) ⟶ (X).X (-(↑(a + 1) : ℤ)) ⊗ (X).X (-(↑(b + 1) : ℤ)) :=
  (termIso k H (-(↑(a + b + 2) : ℤ))).hom
    ≫ freeHom (k := k)
        (A := Rep.ofMulAction k H ((Fin (a + 1) → H) × (Fin (b + 1) → H)))
        (fun s => MonoidAlgebra.single (negSplitFun a b s) 1)
        (fun h s => by
          change MonoidAlgebra.single (negSplitFun a b (h • s)) 1
              = (Representation.ofMulAction k H _ h) (MonoidAlgebra.single (negSplitFun a b s) 1)
          rw [Representation.ofMulAction_single]
          rfl)
    ≫ (ofMulActionTensorIso k H (Fin (a + 1) → H) (Fin (b + 1) → H)).inv
    ≫ (tensorIso (termIso k H (-(↑(a + 1) : ℤ))) (termIso k H (-(↑(b + 1) : ℤ)))).inv

end NegativeDiagonal

section PhiNonneg

/-- **Front-⊗-back truncation on standard basis tuples** (`p, q ≥ 0`).
A basis tuple `σ = (σ₀,…,σ_{p+q})` (an element of `Fin (p+q+1) → H`) is sent to
the pair `((σ₀,…,σ_p), (σ_p,…,σ_{p+q}))`: the front `p+1` entries and the back
`q+1` entries, sharing the middle entry `σ_p`.  This is the underlying set-level,
`H`-equivariant map of the diagonal formula `φ_{p,q}`.

blueprint.tex `cup:tate` (proof, `p,q≥0` line ~2036). -/
@[implicit_reducible]
def phiNonnegBasis (p q : ℕ) :
    (Fin (p + q + 1) → H) → (Fin (p + 1) → H) × (Fin (q + 1) → H) :=
  fun σ => (fun i => σ (Fin.castLE (by omega) i),
            fun j => σ ⟨p + j.val, by have := j.isLt; omega⟩)

omit [CommRing k] [Finite H] [DecidableEq H] in
/-- The truncation map is `H`-equivariant for the diagonal left-multiplication
`H`-action on tuples (and the induced product action on the target). -/
lemma phiNonnegBasis_smul (p q : ℕ) (h : H) (σ : Fin (p + q + 1) → H) :
    phiNonnegBasis (H := H) p q (h • σ) = h • phiNonnegBasis (H := H) p q σ := by
  refine Prod.ext ?_ ?_ <;> funext i <;>
    simp only [phiNonnegBasis, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]

/-- **Diagonal formula `φ_{p,q}` for `p, q ≥ 0`** as an `H`-module homomorphism
`X_{p+q} ⟶ X_p ⊗ X_q`, obtained by transporting the equivariant basis map
`phiNonnegBasis` (built into a `freeHom`) through the term identifications
`termIso` and the tensor identification `ofMulActionTensorIso`.

On standard basis tuples this computes
`φ_{p,q}(σ₀,…,σ_{p+q}) = (σ₀,…,σ_p) ⊗ (σ_p,…,σ_{p+q})`.

blueprint.tex `cup:tate` (proof, `p,q≥0` line ~2036). -/
@[implicit_reducible]
noncomputable def phiNonneg (p q : ℕ) :
    (completeStandardComplex k H).X (↑(p + q)) ⟶
      (completeStandardComplex k H).X (p : ℤ) ⊗ (completeStandardComplex k H).X (q : ℤ) :=
  (termIso k H ↑(p + q)).hom ≫
    freeHom (k := k)
      (fun σ => (MonoidAlgebra.single (phiNonnegBasis (H := H) p q σ) (1 : k) :
        Rep.ofMulAction k H ((Fin (p + 1) → H) × (Fin (q + 1) → H))))
      (fun h σ => by
        rw [Representation.ofMulAction_single]
        exact congrArg (fun x => MonoidAlgebra.single x (1 : k))
          (phiNonnegBasis_smul (H := H) p q h σ)) ≫
    (ofMulActionTensorIso k H (Fin (p + 1) → H) (Fin (q + 1) → H)).inv ≫
    MonoidalCategory.tensorHom (termIso k H ↑p).inv (termIso k H ↑q).inv

end PhiNonneg

section DifferentialFormula

/-!
## Differential on basis tuples via `termIso` (positive standard resolution)

blueprint.tex `cup:tate` (proof, positive-degree differential formula, ~line 2036).

In non-negative degrees the differential of `X := completeStandardComplex k H`
is the classical alternating simplicial face-drop sum on the permutation-module
basis tuples.  This is the reusable substrate the Alexander–Whitney chain
identity `diagonalφ_chain_pos` (`cup-12-1-2-1-1`) consumes.
-/

variable {H}

/-- The classical simplicial face map dropping the `i`-th entry of a basis tuple:
`faceDrop i σ = fun j => σ (i.succAbove j)`.  Sends a length-`m+1` tuple to the
length-`m` tuple with the `i`-th coordinate removed (`Fin.succAbove i` skips `i`).

blueprint.tex `cup:tate` (proof, positive-degree differential formula). -/
@[implicit_reducible]
def faceDrop {m : ℕ} (i : Fin (m + 1)) (σ : Fin (m + 1) → H) : Fin m → H :=
  fun j => σ (i.succAbove j)

variable (H)

/-- On non-negative degrees `termIso` is the standard identification, transported
through `completeStandardComplex.X_ofNat`. -/
lemma termIso_ofNat (n : ℕ) :
    termIso k H (n : ℤ)
      = eqToIso (completeStandardComplex.X_ofNat k H n) ≪≫ Rep.standardComplex.xIso k H n :=
  rfl

-- PORT: the `ours` seam of this proof is gone (task port-cup-l01-1-1): with
-- `TateCohomology.completeStandardComplex` now `@[implicit_reducible]`, the load-bearing set is
-- Mathlib's `Rep.standardComplex.xIso` alone, i.e. an `upstream` seam (PORT_STANDARD.md rule 4,
-- annotated in dashboard/annotations.json); the declared marker is therefore removed (rule 6).
/-- **Positive-degree differential on basis tuples.**  Transporting the
differential `X.d (n+1) n` of the complete standard resolution through the
unified term identification `termIso`, it acts on the permutation-module basis
single `single σ 1` as the classical alternating simplicial face-drop sum
`∑ i, (-1)ⁱ • single (faceDrop i σ) 1`.

blueprint.tex `cup:tate` (proof, positive-degree differential formula, ~line 2036). -/
lemma termIso_conj_d_single (n : ℕ) (σ : Fin (n + 2) → H) :
    ((termIso k H (↑(n + 1))).inv ≫
        (completeStandardComplex k H).d (↑(n + 1)) (↑n) ≫
          (termIso k H (↑n)).hom).hom (MonoidAlgebra.single σ (1 : k))
      = ∑ i : Fin (n + 2), (Int.negOnePow (i : ℤ) : k) •
          MonoidAlgebra.single (faceDrop (H := H) i σ) (1 : k) := by
  -- Everything below the seam is definitionally the standard resolution: `termIso`
  -- is `eqToIso` (of the rfl-equality `X_ofNat`) composed with the identity
  -- `Rep.standardComplex.xIso`, and `X.d` is `standardComplex.d` (`d_ofNat`).
  have hrfl :
      ((termIso k H (↑(n + 1))).inv ≫
          (completeStandardComplex k H).d (↑(n + 1)) (↑n) ≫
            (termIso k H (↑n)).hom).hom (MonoidAlgebra.single σ (1 : k))
        = ((Rep.standardComplex k H).d (n + 1) n).hom (MonoidAlgebra.single σ (1 : k)) := by
    rw [completeStandardComplex.d_ofNat]
    rfl
  -- BUMP (A.1): `rw [d_apply]` no longer fires (`Fin (n + 2)` vs `Fin (n + 1 + 1)` in the
  -- rewrite motive at `implicit` transparency); chain the equalities as terms instead.
  refine hrfl.trans ((Rep.standardComplex.d_apply (k := k) (G := H) (n := n)
    (MonoidAlgebra.single σ (1 : k))).trans ?_)
  change Rep.standardComplex.d k H (n + 1) (MonoidAlgebra.single σ (1 : k)) = _
  rw [Rep.standardComplex.d_of]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Int.cast_negOnePow_natCast k (i : ℕ), MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rfl

end DifferentialFormula

end groupCohomology
