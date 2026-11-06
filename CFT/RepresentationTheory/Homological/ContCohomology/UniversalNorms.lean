/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- BUMP (C.1): `import Mathlib` now pulls in
-- `Mathlib.RepresentationTheory.Homological.ContCohomology.Basic`, whose root-level
-- `continuousCohomology` clashes with CFT's vendored `ContinuousCohomologyBasic` in every
-- module importing both (e.g. `ContinuousCohomology.Tate`). Import only what this file uses.
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.Exponent
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Int

/-!
# Profinite cohomology: `p`-adic cofinality and `p`-primary colimits

Scaffold for two elementary abelian-group nodes of Part 7 (blueprint
`\label{sec:profinite-cohom}`). These two lemmas are independent of the rest of
Part 7 and are the algebraic engine behind the topology / long-exact-sequence
statements:

* `ContinuousCohomology.norm_padic_cofinal` — cofinality of the norm
  filtration with the `p`-adic filtration.
  -- blueprint.tex profinite-cohom:norm-padic-cofinal (Lemma, sec:profinite-cohom)

* `ContinuousCohomology.colim_p_primary` — a filtered colimit commutes with
  the `p`-primary part.
  -- blueprint.tex profinite-cohom:colim-p-primary (Lemma, sec:profinite-cohom)

Statements only; the proofs are deferred to the proof-child tasks named in the
`sorry` annotations. Both nodes are tagged `build` in `skeleton.md`.

## Design notes

* **Inverse limit.** The blueprint's `varprojlim_λ B/B_λ` is rendered here as the
  explicit inverse limit `invLim` — the additive subgroup of the product
  `∀ l, B ⧸ B_ l` cut out by the compatibility condition along the quotient
  transition maps `QuotientAddGroup.map`. This is the limit of the inverse system
  in `AddCommGrp`; using the concrete subtype avoids building a bespoke diagram
  functor while remaining faithful.

* **`p`-primary part.** The blueprint defines, for a profinite abelian group
  `A = varprojlim A_i` (`A_i` finite), the `p`-part `A(p)` as its `p`-Sylow
  subgroup, "equivalently `A(p) = varprojlim A_i(p)`". So the `p`-part of the
  profinite limit `invLim B_` is modeled by `invLimPrimary B_ p`, the inverse
  limit `varprojlim_λ (B/B_λ)(p)` of the primary parts of the *finite*
  quotients (on a finite group `AddCommGroup.primaryComponent · p` IS the
  `p`-Sylow).

  The abstract `AddCommGroup.primaryComponent ↥(invLim B_) p` of the (infinite)
  limit — the torsion subgroup `{x | ∃ k, p ^ k • x = 0}` — is **not** the
  blueprint's `A(p)`. Counterexample (the blueprint's own `\label{...-rk}`
  setting): `B = ℤ`, `B_n = pⁿℤ = range (pⁿ • ·)`, so `invLim B_ = ℤ_p`, which is
  torsion-free, hence `AddCommGroup.primaryComponent ℤ_p p = 0`; whereas
  `varprojlim (ℤ/pⁿ)(p) = ℤ_p = B ⊗ ℤ_p`. Taking `primaryComponent` of the limit
  would make `norm_padic_cofinal` false, which is why `invLimPrimary` is used.

* **`p`-adic filtration.** `p ^ N B` is rendered as the range of the
  multiplication-by-`p ^ N` endomorphism `smulAddHom ℤ B ((p : ℤ) ^ N)`.

* **`B ⊗ ℤ_p`.** The `p`-adic completion of the finitely generated group `B` is
  `TensorProduct ℤ B ℤ_[p]` (`ℤ_[p]` = `PadicInt p`), exactly as in the blueprint
  conclusion `B ⊗ ℤ_p`.

* **`colim-p-primary` (tensor form).** The blueprint states the equivalence
  `colim_λ (M_λ ⊗ ℤ_p) ≅ (colim_λ M_λ) ⊗ ℤ_p` for a filtered system of torsion
  groups. We render `- ⊗ ℤ_p` as `ModuleCat.extendScalars (Int.castRingHom ℤ_[p])`
  and assert that the canonical comparison map `colimit.post` is an isomorphism.
  The torsion hypothesis is kept (as in the source) even though the tensor form
  holds without it, so that the statement is the `p`-primary lemma the blueprint
  proves and not a silent generalization.
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

namespace ContinuousCohomology

variable (p : ℕ) [Fact p.Prime]

/-- The explicit inverse limit `varprojlim_λ B/B_λ` of an inverse system of
finite-index quotients, as the additive subgroup of `∀ l, B ⧸ B_ l` cut out by
compatibility along the quotient transition maps `B/B_l → B/B_m` (`B_l ≤ B_m`).
-- blueprint.tex profinite-cohom:norm-padic-cofinal (the object `varprojlim B/B_λ`) -/
def invLim {B : Type*} [AddCommGroup B] {Λ : Type*} (B_ : Λ → AddSubgroup B) :
    AddSubgroup (∀ l, B ⧸ B_ l) where
  carrier := { f | ∀ l m (h : B_ l ≤ B_ m),
      QuotientAddGroup.map (B_ l) (B_ m) (AddMonoidHom.id B)
        (by rw [AddSubgroup.comap_id]; exact h) (f l) = f m }
  zero_mem' := by intro l m h; simp
  add_mem' := by
    intro a b ha hb l m h
    rw [Pi.add_apply, Pi.add_apply, map_add, ha l m h, hb l m h]
  neg_mem' := by
    intro a ha l m h
    rw [Pi.neg_apply, map_neg, ha l m h, Pi.neg_apply]

/-- The **`p`-primary part of the profinite inverse limit**, modeled — as the
blueprint requires — as `varprojlim_λ (B/B_λ)(p)`, the inverse limit of the
`p`-primary parts of the *finite* quotients, **not** as the abstract
`AddCommGroup.primaryComponent` of the (infinite) limit `invLim B_`.

Concretely it is the additive subgroup of `∀ l, ↥((B ⧸ B_ l)(p))` cut out by the
same compatibility used by `invLim`, phrased on the coercions of the primary
components: for `h : B_ l ≤ B_ m`, the quotient transition map sends
`(g l : B ⧸ B_ l)` to `(g m : B ⧸ B_ m)`.

On a *finite* quotient `B ⧸ B_ l`, `AddCommGroup.primaryComponent · p` is the
`p`-Sylow subgroup, so this faithfully encodes the blueprint's
`Ĥ(p) = varprojlim_λ (B/B_λ)(p)`. Taking `primaryComponent` of the *limit*
instead would be the wrong object (see the design note / ℤ_p counterexample).
-- blueprint.tex profinite-cohom:norm-padic-cofinal (the object `varprojlim (B/B_λ)(p)`) -/
def invLimPrimary {B : Type*} [AddCommGroup B] {Λ : Type*}
    (B_ : Λ → AddSubgroup B) (p : ℕ) :
    AddSubgroup (∀ l, ↥(AddCommGroup.primaryComponent (B ⧸ B_ l) p)) where
  carrier := { g | ∀ l m (h : B_ l ≤ B_ m),
      QuotientAddGroup.map (B_ l) (B_ m) (AddMonoidHom.id B)
        (by rw [AddSubgroup.comap_id]; exact h) (g l : B ⧸ B_ l) = (g m : B ⧸ B_ m) }
  zero_mem' := by intro l m h; simp
  add_mem' := by
    intro a b ha hb l m h
    rw [Pi.add_apply, AddSubgroup.coe_add, map_add, ha l m h, hb l m h,
      Pi.add_apply, AddSubgroup.coe_add]
  neg_mem' := by
    intro a ha l m h
    rw [Pi.neg_apply, AddSubgroup.coe_neg, map_neg, ha l m h, Pi.neg_apply,
      AddSubgroup.coe_neg]

/-- **A filtered colimit commutes with the `p`-primary part.** For a filtered
system of torsion abelian groups `M_λ`, `colim_λ (M_λ ⊗ ℤ_p) ≅ (colim_λ M_λ) ⊗ ℤ_p`
(equivalently `colim_λ (M_λ(p)) ≅ (colim_λ M_λ)(p)`, since `M ⊗ ℤ_p = M(p)` for a
torsion group `M`).

Rendered as: the canonical comparison map `colimit.post` for the functor
`- ⊗ ℤ_p = ModuleCat.extendScalars (Int.castRingHom ℤ_[p])` is an isomorphism.
Used in `profinite-cohom:tate-les` to identify `colim (Hⁱ ⊗ ℤ_p)` with `Th^i(p)`.
-- blueprint.tex profinite-cohom:colim-p-primary (Lemma, sec:profinite-cohom) -/
theorem colim_p_primary {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ ModuleCat.{0} ℤ)
    (htor : ∀ j, IsAddTorsion (F.obj j)) :
    IsIso (colimit.post F (ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))) := by
  -- `htor` is deliberately kept in the statement (see below) but unused in this proof; naming it
  -- here keeps the binder referenced without touching the statement.
  have _htor := htor
  -- `- ⊗ ℤ_p = extendScalars (ℤ → ℤ_[p])` is a left adjoint
  -- (`ModuleCat.extendRestrictScalarsAdj`), hence preserves the filtered colimit;
  -- the comparison map `colimit.post` is then the inverse of `preservesColimitIso`,
  -- so it is an isomorphism. The torsion hypothesis `htor` is only needed for the
  -- `p`-primary reformulation and goes unused in the tensor form.
  infer_instance

/-- The quotient transition map `B ⧸ X →+ B ⧸ Y` induced by an inclusion `X ≤ Y`
of subgroups (via the identity of `B`). This is the transition map cutting out
`invLim`. -/
def qm {B : Type*} [AddCommGroup B] {X Y : AddSubgroup B} (h : X ≤ Y) :
    B ⧸ X →+ B ⧸ Y :=
  QuotientAddGroup.map X Y (AddMonoidHom.id B) (by rw [AddSubgroup.comap_id]; exact h)

-- `qm h` is the transparent wrapper `QuotientAddGroup.map X Y (AddMonoidHom.id B) _`; tagging it
-- lets `qm_qm`, `finite_quotient_kerPrimary`, … typecheck without a defeq seam (PORT_STANDARD §2).
attribute [implicit_reducible] qm

/-- Composition of transition maps is a transition map (proof-irrelevantly). -/
theorem qm_qm {B : Type*} [AddCommGroup B] {X Y Z : AddSubgroup B}
    (h₁ : X ≤ Y) (h₂ : Y ≤ Z) (x : B ⧸ X) :
    qm h₂ (qm h₁ x) = qm (h₁.trans h₂) x := by
  induction x using QuotientAddGroup.induction_on with
  | _ a => simp [qm, QuotientAddGroup.map_mk]

/-- The transition map `qm` acts as the identity on classes: `qm h [b] = [b]`
(it is induced by `AddMonoidHom.id B`). -/
@[simp]
theorem qm_mk {B : Type*} [AddCommGroup B] {X Y : AddSubgroup B} (h : X ≤ Y) (b : B) :
    qm h (QuotientAddGroup.mk b) = (QuotientAddGroup.mk b : B ⧸ Y) := by
  simp [qm, QuotientAddGroup.map_mk]

/-- Membership in `invLim` phrased through `qm`: `f` lies in the inverse limit iff
its components are compatible along every inclusion. This is definitional. -/
theorem mem_invLim_iff {B : Type*} [AddCommGroup B] {Λ : Type*}
    (B_ : Λ → AddSubgroup B) (f : ∀ l, B ⧸ B_ l) :
    f ∈ invLim B_ ↔ ∀ l m (h : B_ l ≤ B_ m), qm h (f l) = f m :=
  Iff.rfl

/-- Membership in `invLimPrimary` phrased through `qm`: a family of `p`-primary classes lies in
the `p`-primary inverse limit iff its components are compatible along every inclusion. This is
definitional; it is the API consumers use instead of unfolding `invLimPrimary`. (Downstream,
`TateProfiniteSeamZeroDeltaBridgeCompat` states the same fact as `mem_invLimPrimary_iff`, with `qm`
unfolded to `QuotientAddGroup.map`.) -/
theorem mem_invLimPrimary_iff_qm {B : Type*} [AddCommGroup B] {Λ : Type*}
    (B_ : Λ → AddSubgroup B) (p : ℕ) (g : ∀ l, ↥(AddCommGroup.primaryComponent (B ⧸ B_ l) p)) :
    g ∈ invLimPrimary B_ p ↔ ∀ l m (h : B_ l ≤ B_ m), qm h (g l : B ⧸ B_ l) = (g m : B ⧸ B_ m) :=
  Iff.rfl

/-- The comparison homomorphism `invLim D_ →+ invLim C_` built from a choice
`κ` of cofinality witnesses `D_ (κ k) ≤ C_ k`. Well-definedness of the target
compatibility uses downward directedness of the `D_` system. -/
def invLimHom {B : Type*} [AddCommGroup B] {K L : Type*}
    (C_ : K → AddSubgroup B) (D_ : L → AddSubgroup B)
    (κ : K → L) (hκ : ∀ k, D_ (κ k) ≤ C_ k)
    (hdirD : ∀ l m, ∃ n, D_ n ≤ D_ l ∧ D_ n ≤ D_ m) :
    ↥(invLim D_) →+ ↥(invLim C_) :=
  let gHom : (∀ l, B ⧸ D_ l) →+ (∀ k, B ⧸ C_ k) :=
    AddMonoidHom.pi fun k => (qm (hκ k)).comp (Pi.evalAddMonoidHom (fun l => B ⧸ D_ l) (κ k))
  (gHom.comp (invLim D_).subtype).codRestrict (invLim C_) <| by
    rintro ⟨f, hf⟩ k k' (h : C_ k ≤ C_ k')
    rw [mem_invLim_iff] at hf
    -- LHS `qm h (g k)` collapses to `qm (_ : D_ (κ k) ≤ C_ k') (f (κ k))`.
    have lhs : qm h ((qm (hκ k)) (f (κ k))) = qm ((hκ k).trans h) (f (κ k)) :=
      qm_qm (hκ k) h (f (κ k))
    -- Use directedness to find a common refinement `n` below both `κ k`, `κ k'`.
    obtain ⟨n, hn, hn'⟩ := hdirD (κ k) (κ k')
    have e1 : f (κ k) = qm hn (f n) := (hf n (κ k) hn).symm
    have e2 : f (κ k') = qm hn' (f n) := (hf n (κ k') hn').symm
    change qm h ((qm (hκ k)) (f (κ k))) = (qm (hκ k')) (f (κ k'))
    rw [lhs, e1, e2, qm_qm, qm_qm]

@[simp]
private theorem invLimHom_apply_coe {B : Type*} [AddCommGroup B] {K L : Type*}
    (C_ : K → AddSubgroup B) (D_ : L → AddSubgroup B)
    (κ : K → L) (hκ : ∀ k, D_ (κ k) ≤ C_ k)
    (hdirD : ∀ l m, ∃ n, D_ n ≤ D_ l ∧ D_ n ≤ D_ m)
    (x : ↥(invLim D_)) (k : K) :
    (invLimHom C_ D_ κ hκ hdirD x : ∀ k, B ⧸ C_ k) k = qm (hκ k) ((x : ∀ l, B ⧸ D_ l) (κ k)) :=
  rfl

/-- **Mutually cofinal inverse systems have isomorphic limits.** Let `B` be an
abelian group and let `C_ : K → AddSubgroup B`, `D_ : L → AddSubgroup B` be two
downward-directed families of (finite-index) subgroups, each cofinal in the
other. Then their inverse limits `invLim C_` and `invLim D_` are canonically
isomorphic.

This is the purely limit-theoretic engine behind
`profinite-cohom:norm-padic-cofinal`: it lets one replace the norm filtration by
any mutually cofinal filtration (e.g. the `p`-adic one) without changing the
inverse limit.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (Lemma, sec:profinite-cohom;
-- "mutually cofinal ⇒ isomorphic inverse limits" step) -/
noncomputable def invLimEquivOfCofinal {B : Type*} [AddCommGroup B] {K L : Type*}
    (C_ : K → AddSubgroup B) (D_ : L → AddSubgroup B)
    (hdirC : ∀ k k', ∃ n, C_ n ≤ C_ k ∧ C_ n ≤ C_ k')
    (hdirD : ∀ l l', ∃ n, D_ n ≤ D_ l ∧ D_ n ≤ D_ l')
    (hCD : ∀ k, ∃ l, D_ l ≤ C_ k) (hDC : ∀ l, ∃ k, C_ k ≤ D_ l) :
    ↥(invLim C_) ≃+ ↥(invLim D_) :=
  -- Choose cofinality witnesses in both directions, but expose them at term level
  -- (via `Exists.choose`) rather than by the `choose` tactic, so that the forward
  -- map is definitionally `invLimHom D_ C_ lam hlam hdirC` and its components are
  -- computable (see `invLimEquivOfCofinal_apply_coe`).
  let κ : K → L := fun k => (hCD k).choose            -- `D_ (κ k) ≤ C_ k`
  let hκ : ∀ k, D_ (κ k) ≤ C_ k := fun k => (hCD k).choose_spec
  let lam : L → K := fun l => (hDC l).choose           -- `C_ (lam l) ≤ D_ l`
  let hlam : ∀ l, C_ (lam l) ≤ D_ l := fun l => (hDC l).choose_spec
  { toFun := fun x => invLimHom D_ C_ lam hlam hdirC x
    invFun := fun x => invLimHom C_ D_ κ hκ hdirD x
    left_inv := by
      -- left inverse: `κ ∘ lam` round trip is identity by compatibility in `invLim C_`.
      rintro ⟨f, hf⟩
      apply Subtype.ext; funext k
      rw [invLimHom_apply_coe, invLimHom_apply_coe, qm_qm]
      exact (mem_invLim_iff C_ f).1 hf (lam (κ k)) k ((hlam (κ k)).trans (hκ k))
    right_inv := by
      -- right inverse: symmetric round trip in `invLim D_`.
      rintro ⟨g, hg⟩
      apply Subtype.ext; funext l
      rw [invLimHom_apply_coe, invLimHom_apply_coe, qm_qm]
      exact (mem_invLim_iff D_ g).1 hg (κ (lam l)) l ((hκ (lam l)).trans (hlam l))
    map_add' := by intro x y; exact map_add _ x y }

-- `invLimEquivOfCofinal` bundles the already-defined maps `invLimHom D_ C_ lam hlam hdirC` /
-- `invLimHom C_ D_ κ hκ hdirD` into an `AddEquiv` (the remaining fields are proofs); tagging it
-- keeps its
-- component lemma `invLimEquivOfCofinal_apply_coe` seam-free (PORT_STANDARD §2).
attribute [implicit_reducible] invLimEquivOfCofinal

/-- **Choice-independent characterization of the cofinality iso's components.**
The forward map of `invLimEquivOfCofinal` sends a compatible family `x` to the
family whose `l`-th component is `qm h (x k)` for *any* cofinality witness
`k : K` with `C_ k ≤ D_ l` — not just the internally chosen one. Independence of
the witness follows from downward directedness of the `C_` system: two witnesses
agree after passing to a common refinement. This is the key lemma that makes the
cofinality iso natural under base change.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (choice-independence of the cofinality iso) -/
theorem invLimEquivOfCofinal_apply_coe {B : Type*} [AddCommGroup B] {K L : Type*}
    (C_ : K → AddSubgroup B) (D_ : L → AddSubgroup B)
    (hdirC : ∀ k k', ∃ n, C_ n ≤ C_ k ∧ C_ n ≤ C_ k')
    (hdirD : ∀ l l', ∃ n, D_ n ≤ D_ l ∧ D_ n ≤ D_ l')
    (hCD : ∀ k, ∃ l, D_ l ≤ C_ k) (hDC : ∀ l, ∃ k, C_ k ≤ D_ l)
    (x : ↥(invLim C_)) (l : L) (k : K) (h : C_ k ≤ D_ l) :
    ((invLimEquivOfCofinal C_ D_ hdirC hdirD hCD hDC x : ∀ l, B ⧸ D_ l) l)
      = qm h ((x : ∀ k, B ⧸ C_ k) k) := by
  -- The forward map is `invLimHom D_ C_ lam hlam hdirC` with `lam`/`hlam` the
  -- internally chosen witnesses, so its `l`-th component is `qm (hlam l) (x (lam l))`.
  have hval : ((invLimEquivOfCofinal C_ D_ hdirC hdirD hCD hDC x : ∀ l, B ⧸ D_ l) l)
      = qm ((hDC l).choose_spec) ((x : ∀ k, B ⧸ C_ k) ((hDC l).choose)) :=
    invLimHom_apply_coe D_ C_ (fun l => (hDC l).choose)
      (fun l => (hDC l).choose_spec) hdirC x l
  rw [hval]
  -- Reconcile the chosen witness `(hDC l).choose` with the arbitrary `k` via a
  -- common refinement `m` below both in the `C_` system.
  obtain ⟨m, hm1, hm2⟩ := hdirC (hDC l).choose k
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective ((x : ∀ k, B ⧸ C_ k) m)
  have hx1 : (x : ∀ k, B ⧸ C_ k) (hDC l).choose = QuotientAddGroup.mk b := by
    have hc := (mem_invLim_iff C_ x.1).1 x.2 m (hDC l).choose hm1
    rw [← hb, qm_mk] at hc; exact hc.symm
  have hxk : (x : ∀ k, B ⧸ C_ k) k = QuotientAddGroup.mk b := by
    have hc := (mem_invLim_iff C_ x.1).1 x.2 m k hm2
    rw [← hb, qm_mk] at hc; exact hc.symm
  rw [hx1, hxk, qm_mk, qm_mk]

/-- Nonempty corollary of the canonical `invLimEquivOfCofinal`, kept as a drop-in
for existing consumers. -/
theorem invLim_equiv_of_cofinal {B : Type*} [AddCommGroup B] {K L : Type*}
    (C_ : K → AddSubgroup B) (D_ : L → AddSubgroup B)
    (hdirC : ∀ k k', ∃ n, C_ n ≤ C_ k ∧ C_ n ≤ C_ k')
    (hdirD : ∀ l l', ∃ n, D_ n ≤ D_ l ∧ D_ n ≤ D_ l')
    (hCD : ∀ k, ∃ l, D_ l ≤ C_ k) (hDC : ∀ l, ∃ k, C_ k ≤ D_ l) :
    Nonempty (↥(invLim C_) ≃+ ↥(invLim D_)) :=
  ⟨invLimEquivOfCofinal C_ D_ hdirC hdirD hCD hDC⟩

/-! ### `p`-adic bridge: `ℤ_[p] ≃+* AdicCompletion (span {p}) ℤ`

Mathlib has no declaration relating `PadicInt` to `AdicCompletion` (there is no
`PadicInt` occurrence under `Mathlib/RingTheory/AdicCompletion/`). This section
builds that bridge from scratch, identifying the `p`-adic integers with the
`(p)`-adic completion of `ℤ`. It is consumed by `tensorPadic_equiv_invLim_padic`
(via `profinite-cohom-2-1-1-1-3`).

The engine is that both sides are the inverse limit of `ℤ ⧸ pⁿ`:

* `ℤ ⧸ (span {p})ⁿ ≃+* ZMod (pⁿ)` (`quotSpanPowEquivZMod`), so the two towers of
  finite quotients agree ring-by-ring;
* every ring hom out of `ZMod k` or out of `ℤ ⧸ J` is unique
  (`RingHom.ext_zmod` / `RingHom.ext_int`), so all comparison squares commute
  automatically;
* the `PadicInt`/`AdicCompletion` universal properties
  (`AdicCompletion.liftRingHom`, `PadicInt.lift`, `PadicInt.ext_of_toZModPow`)
  turn the compatible families into ring homs and give bijectivity.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (bridge `ℤ_p ≅ varprojlim ℤ/pⁿℤ`) -/

/-- Ring isomorphism `ℤ ⧸ (span {p})ⁿ ≃+* ZMod (pⁿ)`, built from
`Int.quotientSpanNatEquivZMod` after rewriting `(span {p})ⁿ = span {pⁿ}`. -/
noncomputable def quotSpanPowEquivZMod (n : ℕ) :
    (ℤ ⧸ (Ideal.span {(p : ℤ)}) ^ n) ≃+* ZMod (p ^ n) :=
  (Ideal.quotEquivOfEq
      (show (Ideal.span {(p : ℤ)}) ^ n = Ideal.span {((p ^ n : ℕ) : ℤ)} by
        have h : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ n := by push_cast; ring
        rw [Ideal.span_singleton_pow, h])).trans
    (Int.quotientSpanNatEquivZMod (p ^ n))

/-- Any two ring homs out of a quotient of `ℤ` agree (`ℤ` is initial and the
quotient map is surjective). -/
private theorem ringHom_ext_intQuot {J : Ideal ℤ} {S : Type*} [NonAssocSemiring S]
    (g₁ g₂ : (ℤ ⧸ J) →+* S) : g₁ = g₂ := by
  have h : g₁.comp (Ideal.Quotient.mk J) = g₂.comp (Ideal.Quotient.mk J) :=
    RingHom.ext_int _ _
  refine RingHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa using congr($h a)

/-- The `n`-th component `ℤ_[p] →+* ℤ ⧸ (span {p})ⁿ` of the bridge: reduce mod
`pⁿ` and transport along `quotSpanPowEquivZMod`. -/
@[implicit_reducible]
noncomputable def padicToQuot (n : ℕ) :
    ℤ_[p] →+* (ℤ ⧸ (Ideal.span {(p : ℤ)}) ^ n) :=
  ((quotSpanPowEquivZMod p n).symm : ZMod (p ^ n) →+* _).comp (PadicInt.toZModPow n)

/-- The maps `padicToQuot` are compatible with the transition maps `factorPow`,
so they assemble (via `AdicCompletion.liftRingHom`) into a single ring hom. -/
theorem padicToQuot_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {(p : ℤ)}) hle).comp (padicToQuot p n)
      = padicToQuot p m := by
  have hq : (Ideal.Quotient.factorPow (Ideal.span {(p : ℤ)}) hle).comp
        ((quotSpanPowEquivZMod p n).symm : ZMod (p ^ n) →+* _)
      = ((quotSpanPowEquivZMod p m).symm : ZMod (p ^ m) →+* _).comp
          (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))) :=
    RingHom.ext_zmod _ _
  calc
    (Ideal.Quotient.factorPow (Ideal.span {(p : ℤ)}) hle).comp (padicToQuot p n)
        = ((Ideal.Quotient.factorPow (Ideal.span {(p : ℤ)}) hle).comp
            ((quotSpanPowEquivZMod p n).symm : ZMod (p ^ n) →+* _)).comp
              (PadicInt.toZModPow n) := by
          rw [padicToQuot, ← RingHom.comp_assoc]
    _ = (((quotSpanPowEquivZMod p m).symm : ZMod (p ^ m) →+* _).comp
            (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)))).comp
              (PadicInt.toZModPow n) := by rw [hq]
    _ = ((quotSpanPowEquivZMod p m).symm : ZMod (p ^ m) →+* _).comp
          ((ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))).comp
            (PadicInt.toZModPow n)) := by rw [RingHom.comp_assoc]
    _ = ((quotSpanPowEquivZMod p m).symm : ZMod (p ^ m) →+* _).comp
          (PadicInt.toZModPow m) := by rw [PadicInt.zmod_cast_comp_toZModPow m n hle]
    _ = padicToQuot p m := rfl

omit [Fact p.Prime] in
/-- `evalₐ` is compatible with the ring transition maps `factorPow` of the
`(p)`-adic completion of `ℤ`. -/
private theorem evalₐ_factorPow_padic {m n : ℕ} (hle : m ≤ n)
    (z : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) :
    Ideal.Quotient.factorPow (Ideal.span {(p : ℤ)}) hle
        (AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n z)
      = AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) m z := by
  induction z using AdicCompletion.induction_on with
  | h a =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hcauchy := a.property hle
    rw [SModEq.sub_mem] at hcauchy
    have hset : ((Ideal.span {(p : ℤ)}) ^ m • ⊤ : Submodule ℤ ℤ)
        = (Ideal.span {(p : ℤ)}) ^ m := by rw [smul_eq_mul, Ideal.mul_top]
    rw [hset] at hcauchy
    simpa [neg_sub] using neg_mem hcauchy

/-- The `n`-th projection `AdicCompletion (span {p}) ℤ →+* ZMod (pⁿ)`, used to
build the inverse of the bridge via `PadicInt.lift`. -/
@[implicit_reducible]
noncomputable def adicEvalZMod (n : ℕ) :
    AdicCompletion (Ideal.span {(p : ℤ)}) ℤ →+* ZMod (p ^ n) :=
  ((quotSpanPowEquivZMod p n) : (ℤ ⧸ (Ideal.span {(p : ℤ)}) ^ n) →+* ZMod (p ^ n)).comp
    (AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n).toRingHom

omit [Fact p.Prime] in
private theorem adicEvalZMod_compat (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp (adicEvalZMod p k2)
      = adicEvalZMod p k1 := by
  ext w
  have hcast := ringHom_ext_intQuot
    ((ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp
      ((quotSpanPowEquivZMod p k2) : (ℤ ⧸ (Ideal.span {(p : ℤ)}) ^ k2) →+* ZMod (p ^ k2)))
    (((quotSpanPowEquivZMod p k1) : (ℤ ⧸ (Ideal.span {(p : ℤ)}) ^ k1) →+* ZMod (p ^ k1)).comp
      (Ideal.Quotient.factorPow (Ideal.span {(p : ℤ)}) hk))
  have h1 := congr($hcast (AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) k2 w))
  have h2 := evalₐ_factorPow_padic p hk w
  simp only [adicEvalZMod, RingHom.comp_apply, RingHom.coe_coe,
    AlgHom.toRingHom_eq_coe] at h1 h2 ⊢
  rw [h1, h2]

/-- **The `p`-adic bridge.** `ℤ_[p] ≃+* AdicCompletion (span {p}) ℤ`: the
`p`-adic integers are the `(p)`-adic completion of `ℤ`. -/
noncomputable def padicIntEquivAdicCompletion :
    ℤ_[p] ≃+* AdicCompletion (Ideal.span {(p : ℤ)}) ℤ :=
  RingEquiv.ofBijective
    (AdicCompletion.liftRingHom (Ideal.span {(p : ℤ)}) (padicToQuot p)
      (fun hle => padicToQuot_compat p hle)) <| by
    constructor
    · -- injectivity: determined by all `toZModPow`
      intro x y hxy
      rw [← PadicInt.ext_of_toZModPow]
      intro n
      have hx : AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n
          (AdicCompletion.liftRingHom (Ideal.span {(p : ℤ)}) (padicToQuot p)
            (fun hle => padicToQuot_compat p hle) x) = padicToQuot p n x :=
        AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
      have hy : AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n
          (AdicCompletion.liftRingHom (Ideal.span {(p : ℤ)}) (padicToQuot p)
            (fun hle => padicToQuot_compat p hle) y) = padicToQuot p n y :=
        AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
      have hfn : padicToQuot p n x = padicToQuot p n y := by rw [← hx, ← hy, hxy]
      have := congr(((quotSpanPowEquivZMod p n) : (ℤ ⧸ _) →+* ZMod (p ^ n)) $hfn)
      simpa [padicToQuot] using this
    · -- surjectivity: build a `p`-adic integer via `PadicInt.lift`
      intro z
      refine ⟨PadicInt.lift (f := adicEvalZMod p) (adicEvalZMod_compat p) z, ?_⟩
      apply AdicCompletion.ext_evalₐ
      intro n
      have hval : PadicInt.toZModPow n
          (PadicInt.lift (f := adicEvalZMod p) (adicEvalZMod_compat p) z) = adicEvalZMod p n z :=
        congr($(PadicInt.lift_spec (adicEvalZMod_compat p) n) z)
      have hev : AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) n
          (AdicCompletion.liftRingHom (Ideal.span {(p : ℤ)}) (padicToQuot p)
            (fun hle => padicToQuot_compat p hle)
            (PadicInt.lift (f := adicEvalZMod p) (adicEvalZMod_compat p) z))
          = padicToQuot p n (PadicInt.lift (f := adicEvalZMod p) (adicEvalZMod_compat p) z) :=
        AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
      rw [hev, padicToQuot, RingHom.comp_apply, RingHom.coe_coe, hval, adicEvalZMod]
      simp

/-- The additive-equivalence version of `padicIntEquivAdicCompletion`, which is
what the assembling task `profinite-cohom-2-1-1-1-3` consumes. -/
noncomputable def padicIntAddEquivAdicCompletion :
    ℤ_[p] ≃+ AdicCompletion (Ideal.span {(p : ℤ)}) ℤ :=
  (padicIntEquivAdicCompletion p).toAddEquiv

/-- `qm` along an inclusion of a subgroup with itself is the identity. -/
theorem qm_self {B : Type*} [AddCommGroup B] {X : AddSubgroup B}
    (h : X ≤ X) (x : B ⧸ X) : qm h x = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ a => simp [qm]

/-- `qm_qm` restated at the `Submodule`-quotient spelling of its argument: an element of
`B ⧸ N` for `N : Submodule ℤ B` (e.g. an `AdicCompletion` component) fed to a `qm` out of
`B ⧸ N.toAddSubgroup`. Mathlib defines the two quotients to agree, but not reducibly, so
`rw [qm_qm]` cannot instantiate its `B ⧸ X`-typed argument with such an element. -/
theorem qm_qm_submodule {B : Type*} [AddCommGroup B] {N : Submodule ℤ B}
    {Y Z : AddSubgroup B} (h₁ : N.toAddSubgroup ≤ Y) (h₂ : Y ≤ Z) (x : B ⧸ N) :
    qm h₂ (qm h₁ x) = qm (h₁.trans h₂) x := by
  induction x using Submodule.Quotient.induction_on with
  | _ a => rfl

/-- `qm_self` restated at the `Submodule`-quotient spelling of its argument (see
`qm_qm_submodule`). -/
theorem qm_self_submodule {B : Type*} [AddCommGroup B] {N : Submodule ℤ B}
    (h : N.toAddSubgroup ≤ N.toAddSubgroup) (x : B ⧸ N) : qm h x = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ a => rfl

open scoped Pointwise in
/-- **The `(p)`-adic completion of `B` is the file's concrete inverse limit.** For
any abelian group `B` and prime `p`, Mathlib's `AdicCompletion (span {p}) B` (the
compatible family of quotients `B ⧸ (span {p})^n • ⊤`) is canonically isomorphic,
as an additive group, to the file's `invLim` of the `p`-adic filtration
`n ↦ range (p^n • ·)`.

Both sides are inverse limits of the *same* quotient system: the key identity is
`((span {(p:ℤ)})^n • ⊤).toAddSubgroup = range (smulAddHom ℤ B (p^n))` (reconciling
`(span {p})^n = span {p^n}` and `span {c} • ⊤ = c • ⊤`), after which the two ambient
products and the two transition maps (`AdicCompletion.transitionMap` vs the
identity-induced `qm`) agree. The identification is filtration-wise and does not
need `Module.Finite ℤ B`.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (RHS `varprojlim_n B/pⁿB`;
-- bridge `AdicCompletion (p) B ≃ varprojlim_n B/pⁿB`) -/
-- Length (90 lines, PORT_STANDARD rule 6): necessary. The three questions: (1) yes — an `AddEquiv`
-- between two inverse limits has to supply forward/backward maps, both compatibility proofs and
-- both round trips, and each of the five obligations is a two-line `funext`/`Subtype.ext`;
-- (2) the general lemma is already extracted: the filtration-wise identification `heq` and the
-- transition-map square `sq`/`sq'` are proved once and reused by all five fields, and no earlier
-- construction is wrong (the `P`/`Q` mismatch is Mathlib's `Submodule`-vs-`AddSubgroup` spelling);
-- (3) the strategy (identify filtrations, then transport componentwise) is the direct one and is
-- not circular.
noncomputable def adicCompletionEquivInvLim {B : Type*} [AddCommGroup B]
    (p : ℕ) [Fact p.Prime] :
    AdicCompletion (Ideal.span {(p : ℤ)}) B ≃+
      ↥(invLim (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)))) := by
  classical
  -- The two filtrations, on the two sides.
  set P : ℕ → Submodule ℤ B := fun n => Ideal.span {(p : ℤ)} ^ n • ⊤ with hP
  set Q : ℕ → AddSubgroup B :=
    fun n => AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)) with hQ
  -- Underlying additive subgroups agree filtration-wise.
  have heq : ∀ n, (P n).toAddSubgroup = Q n := by
    intro n
    refine AddSubgroup.ext fun x => ?_
    simp only [hP, hQ]
    rw [Submodule.mem_toAddSubgroup, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
      AddMonoidHom.mem_range]
    simp only [Submodule.mem_top, true_and, smulAddHom_apply]
  -- `P` (hence `Q`) is antitone.
  have hPle : ∀ {a b : ℕ}, a ≤ b → P b ≤ P a := by
    intro a b hab
    rw [hP]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hab)
  have hQle : ∀ {a b : ℕ}, a ≤ b → Q b ≤ Q a := by
    intro a b hab
    rw [← heq a, ← heq b]
    exact (Submodule.toAddSubgroup_le _ _).mpr (hPle hab)
  -- Forward commuting square: `qm ∘ transitionMap = qm ∘ qm` (all identity-induced).
  have sq : ∀ {a b : ℕ} (hab : a ≤ b) (z : B ⧸ P b),
      qm (le_of_eq (heq a)) (AdicCompletion.transitionMap (Ideal.span {(p : ℤ)}) B hab z)
        = qm (hQle hab) (qm (le_of_eq (heq b)) z) := by
    intro a b hab z
    induction z using Submodule.Quotient.induction_on with
    | _ w => rfl
  -- Backward commuting square.
  have sq' : ∀ {a b : ℕ} (hab : a ≤ b) (z : B ⧸ Q b),
      AdicCompletion.transitionMap (Ideal.span {(p : ℤ)}) B hab (qm (ge_of_eq (heq b)) z)
        = qm (ge_of_eq (heq a)) (qm (hQle hab) z) := by
    intro a b hab z
    induction z using QuotientAddGroup.induction_on with
    | _ w => rfl
  refine
    { toFun := fun x => ⟨fun n => qm (le_of_eq (heq n)) (x.val n), ?_⟩
      invFun := fun y => ⟨fun n => qm (ge_of_eq (heq n)) (y.val n), ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · -- forward image lies in `invLim Q`.
    rw [mem_invLim_iff]
    intro l m h
    set k := max l m with hk
    have hlk : l ≤ k := le_max_left l m
    have hmk : m ≤ k := le_max_right l m
    have el : x.val l = AdicCompletion.transitionMap (Ideal.span {(p : ℤ)}) B hlk (x.val k) :=
      (x.2 hlk).symm
    have em : x.val m = AdicCompletion.transitionMap (Ideal.span {(p : ℤ)}) B hmk (x.val k) :=
      (x.2 hmk).symm
    -- The component `x.val k` lives in the `Submodule` quotient `B ⧸ P k`, not in
    -- `B ⧸ (P k).toAddSubgroup`, so fuse with the restated `qm_qm_submodule` (`rw [qm_qm]`
    -- cannot instantiate its argument: "Did not find an occurrence of the pattern").
    rw [el, em, sq hlk, sq hmk, qm_qm_submodule, qm_qm_submodule, qm_qm_submodule]
  · -- backward image lies in `AdicCompletion`.
    intro a b hab
    rw [sq' hab, (mem_invLim_iff Q _).1 y.2 b a (hQle hab)]
  · -- left inverse.
    intro x
    apply Subtype.ext; funext n
    simp only
    -- `Submodule`-quotient spelling of `x.val n`, as above.
    rw [qm_qm_submodule, qm_self_submodule]
  · -- right inverse.
    intro y
    apply Subtype.ext; funext n
    simp only
    rw [qm_qm, qm_self]
  · -- additivity.
    intro x y
    apply Subtype.ext; funext n
    simp only [AddSubgroup.coe_add, Pi.add_apply]
    exact map_add _ _ _

/-- **Prime-to-`p` multiplier of a finite abelian group.** Writing the exponent
of a finite abelian group `G` as `e = pᵃ·d` with `p ∤ d` (so `a = padicValNat p e`,
`d = e / pᵃ`), multiplication by `d` maps `G` into its `p`-primary component
(because `pᵃ·(d·x) = e·x = 0`).

This is the shared arithmetic preamble of `exists_padic_surjection` and
`exists_primaryProj`, which both start from the same Bezout decomposition of the
exponent; it is extracted so that the `padicValNat` bookkeeping is paid once. -/
private theorem exists_primary_multiplier (G : Type*) [AddCommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] :
    ∃ a d : ℕ, p ^ a * d = AddMonoid.exponent G ∧ ¬ p ∣ d ∧
      ∀ x : G, d • x ∈ AddCommGroup.primaryComponent G p := by
  set e := AddMonoid.exponent G with he_def
  have he : e ≠ 0 := AddMonoid.exponent_ne_zero_of_finite
  -- Mathlib v4.36 unified `padicValNat` into `multiplicity` (the `padicValNat*` family is
  -- deprecated, its lemmas now explicit-arg); use `multiplicity p e` for the p-adic valuation.
  set a := multiplicity p e with ha_def
  set d := e / p ^ a with hd_def
  have hpa : p ^ a ∣ e := pow_multiplicity_dvd p e
  have hd : p ^ a * d = e := Nat.mul_div_cancel' hpa
  have hpd : ¬ p ∣ d := by
    rintro ⟨c, hc⟩
    have hdvd : p ^ (a + 1) ∣ e := ⟨c, by rw [← hd, hc, pow_succ]; ring⟩
    exact pow_succ_multiplicity_not_dvd he hdvd
  refine ⟨a, d, hd, hpd, fun x => ?_⟩
  rw [AddCommGroup.mem_primaryComponent]
  exact ⟨a, by rw [← mul_smul, hd]; exact AddMonoid.exponent_nsmul_eq_zero x⟩

/-- **`p`-localization surjection** (blueprint proof step (2)). For a subgroup
`B_λ` of finite index in an abelian group `B` there is a natural number `a` and a
surjection `B/pᵃB ↠ (B/B_λ)(p)` onto the `p`-primary component of the finite
quotient `B/B_λ`. Here `B/pᵃB` is the file's `p`-adic-filtration quotient
`B ⧸ range (pᵃ • ·)`.

Construction: let `Q := B/B_λ` (finite) with exponent `e`, and write `e = pᵃ·d`
with `p ∤ d` (`a = padicValNat p e`). Multiplication by `d` maps `Q` into its
`p`-primary component `P` (since `pᵃ·(d·q) = e·q = 0`), giving `B ↠ Q →+ P`. This
composite kills `pᵃB` (as `pᵃ·(d·(pᵃ·b)) = e·(pᵃ·b) = 0`, using `e·(-) = 0`), so
it factors through `B/pᵃB`; and it is onto `P` because multiplication by `d`,
being prime to `p`, is invertible on every `p`-power-torsion element.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (Lemma, sec:profinite-cohom;
-- proof step (2): natural surjection `B/pᵃB ↠ (B/B_λ)(p)`) -/
-- Length (49 nonblank lines, 39 of them tactic lines; PORT_STANDARD rule 6): necessary.
-- (1) yes — the witness is an explicit Bezout
-- computation (`e = p^a * d`, `u * d ≡ 1 mod p^a`) and every step is arithmetic bookkeeping over
-- `padicValNat`; (2) yes, and it is now extracted: the exponent decomposition `p^a * d = e`,
-- `p ∤ d`, `d • x ∈ (G)(p)` shared verbatim with the neighbouring `exists_primaryProj` (~18 lines)
-- is the private `exists_primary_multiplier` above, invoked by both; what is left here is the
-- factorization through `B/p^aB` and the surjectivity Bezout, which are specific to this statement;
-- (3) the strategy is the standard "kill the prime-to-`p` part by a Bezout inverse" argument, not
-- circular.
theorem exists_padic_surjection {B : Type*} [AddCommGroup B]
    (B_ : AddSubgroup B) [Finite (B ⧸ B_)] :
    ∃ a : ℕ, ∃ φ : (B ⧸ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ a)))
        →+ AddCommGroup.primaryComponent (B ⧸ B_) p, Function.Surjective φ := by
  classical
  set Q := B ⧸ B_ with hQ
  set P := AddCommGroup.primaryComponent Q p with hP
  -- the shared exponent decomposition `p^a * d = exponent Q`, `p ∤ d`, `d • (-) : Q → P`
  obtain ⟨a, d, hd, hpd, hmem⟩ := exists_primary_multiplier Q p
  rw [← hP] at hmem
  -- the exponent annihilates `Q`
  have hexp : ∀ q : Q, AddMonoid.exponent Q • q = 0 :=
    fun q => AddMonoid.exponent_nsmul_eq_zero q
  -- the map `Q →+ P`, `q ↦ d • q`
  let ψ : Q →+ P := AddMonoidHom.codRestrict ((smulAddHom ℕ Q) d) P hmem
  -- the quotient projection `B →+ Q` and the composite `B →+ P`
  let mk : B →+ Q := QuotientAddGroup.mk' B_
  let Φ : B →+ P := ψ.comp mk
  have key : ∀ z : B, (Φ z : Q) = d • mk z := fun z => rfl
  -- `↑(d·(pᵃ·-)) = e·-` in `ℤ`-scalars
  have hcast : (d : ℤ) * (p : ℤ) ^ a = (AddMonoid.exponent Q : ℤ) := by
    rw [← hd]; push_cast; ring
  -- `Φ` kills the `p`-adic filtration subgroup `range (pᵃ • ·)`
  have hkill : AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ a)) ≤ Φ.ker := by
    rintro _ ⟨b0, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    rw [key, smulAddHom_apply, map_zsmul, ← natCast_zsmul (n := d), smul_smul, hcast,
      natCast_zsmul, hexp]
    rfl
  refine ⟨a, QuotientAddGroup.lift _ Φ hkill, ?_⟩
  -- surjectivity
  rintro ⟨y, hy⟩
  obtain ⟨k, hyk⟩ := (AddCommGroup.mem_primaryComponent).1 hy
  have hcop : Nat.Coprime d (p ^ k) :=
    (((Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hpd).symm).pow_right k
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨b1, hb1⟩ := QuotientAddGroup.mk'_surjective B_ y
  refine ⟨((u • b1 : B) : B ⧸ _), ?_⟩
  rw [QuotientAddGroup.lift_mk]
  apply Subtype.ext
  rw [key, map_zsmul]
  -- `change`, not the source's `show`: the step is not goal-preserving up to syntactic
  -- readability (it unfolds the `lift`/`codRestrict` layer), and `linter.style.show` errors on a
  -- `show` that changes the goal (checked: "this tactic invocation changed the goal").
  change d • u • mk b1 = y
  rw [(show mk b1 = y from hb1), ← natCast_zsmul (n := d) (u • y), smul_smul]
  have h1 : (d : ℤ) * u = 1 - v * ((p ^ k : ℕ) : ℤ) := by linear_combination huv
  rw [h1, sub_smul, one_smul, mul_smul, natCast_zsmul, hyk, smul_zero, sub_zero]


/-- **Existence of the `p`-primary projection** for a finite abelian group.
There is an additive retraction `π : G →+ (G)(p)` onto the `p`-primary component
whose kernel (the prime-to-`p` part) is `p`-divisible: for every `n`, every
kernel element lies in `pⁿ·G`. This packages deliverables (1)–(3) of the
finite-abelian helper so that the three exposed declarations below all refer to
the *same* map.

Construction (blueprint proof step (2), primary decomposition): with
`e = exponent G`, `a = padicValNat p e`, `d = e / pᵃ` (so `pᵃ·d = e`, `p ∤ d`),
multiplication by `d` maps `G` into `(G)(p)` (because `pᵃ·(d·x) = e·x = 0`), and
on `(G)(p)` (annihilated by `pᵃ`) `d` is invertible mod `pᵃ`; choosing a Bézout
inverse `u·d ≡ 1 (mod pᵃ)` gives the retraction `x ↦ u·(d·x)`. Kernel
`p`-divisibility follows because every kernel element has additive order prime to
`p` (an order-`p` element of the kernel would also lie in `(G)(p)`, hence be
fixed by the retraction, hence be `0`), so `pⁿ` is invertible on the kernel. -/
-- Length (78 nonblank lines, 69 of them tactic lines; PORT_STANDARD rule 6): necessary, and this
-- is the file's one genuine piece of
-- mathematics. (1) yes — it builds a retraction onto the `p`-primary component of a finite abelian
-- group together with two properties (retraction, kernel `p`-divisibility); (2) extraction has
-- already happened in the right direction: this private existence statement is what the public
-- `primaryProj` and its API (`primaryProj_retraction`, `primaryProj_ker_le`, `primaryProj_natural`)
-- are defined from, so the length is paid once, and the exponent decomposition it shares with
-- `exists_padic_surjection` is the private `exists_primary_multiplier`; the natural further
-- extraction (a Mathlib
-- `AddCommGroup.primaryComponent` retraction for finite groups) is an upstream contribution;
-- (3) the strategy (exponent `e = p^a * d`, Bezout inverse of `d` mod `p^a`) is the textbook one.
theorem exists_primaryProj (G : Type*) [AddCommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] :
    ∃ π : G →+ ↥(AddCommGroup.primaryComponent G p),
      (∀ x : ↥(AddCommGroup.primaryComponent G p), π (x : G) = x) ∧
      (∀ n : ℕ, π.ker ≤ AddMonoidHom.range ((smulAddHom ℤ G) ((p : ℤ) ^ n))) := by
  classical
  set P := AddCommGroup.primaryComponent G p with hP
  -- the shared exponent decomposition `p^a * d = exponent G`, `p ∤ d`, `d • (-) : G → P`
  obtain ⟨a, d, hd, hpd, hmem⟩ := exists_primary_multiplier G p
  rw [← hP] at hmem
  -- `pᵃ` annihilates `P` (the exponent of the `p`-primary part divides `pᵃ`)
  have hann : ∀ x : G, x ∈ P → p ^ a • x = 0 := by
    intro x hx
    obtain ⟨n, hn⟩ := (AddCommGroup.mem_primaryComponent_iff_addOrderOf).1 hx
    have hdvd : addOrderOf x ∣ AddMonoid.exponent G := AddMonoid.addOrder_dvd_exponent x
    rw [hn, ← hd] at hdvd
    have hcop : Nat.Coprime (p ^ n) d :=
      (((Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hpd)).pow_left n
    have hpn : p ^ n ∣ p ^ a := hcop.dvd_of_dvd_mul_right hdvd
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).1 (by rw [hn]; exact hpn)
  -- the map `ψ : G →+ P`, `x ↦ d • x`
  let ψ : G →+ ↥P := AddMonoidHom.codRestrict ((smulAddHom ℕ G) d) P hmem
  have hψ : ∀ x : G, (ψ x : G) = d • x := fun _ => rfl
  -- a Bézout inverse of `d` modulo `pᵃ`: `u·d + v·pᵃ = 1`
  have hcop_dpa : Nat.Coprime d (p ^ a) :=
    (((Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hpd).symm).pow_right a
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop_dpa
  -- the retraction `π = (· ↦ u • ·) ∘ ψ : G →+ P`
  let π : G →+ ↥P := ((smulAddHom ℤ ↥P) u).comp ψ
  have key : ∀ z : G, (π z : G) = u • (d • z) := by
    intro z
    change P.subtype (u • ψ z) = u • (d • z)
    rw [map_zsmul]
    change u • (d • z) = u • (d • z)
    rfl
  -- deliverable (2): `π` is a retraction onto `P`
  have hret : ∀ x : ↥P, π (x : G) = x := by
    intro x
    apply Subtype.ext
    rw [key, ← natCast_zsmul (n := d), smul_smul]
    have h1 : u * (d : ℤ) = 1 - v * ((p ^ a : ℕ) : ℤ) := by push_cast at huv ⊢; linarith
    rw [h1, sub_smul, one_smul, mul_smul, natCast_zsmul, hann (x : G) x.2, smul_zero, sub_zero]
  refine ⟨π, hret, ?_⟩
  -- deliverable (3): the kernel (prime-to-`p` part) is `p`-divisible
  intro n k hk
  rw [AddMonoidHom.mem_ker] at hk
  -- every kernel element has additive order prime to `p`
  have hcopr : ¬ p ∣ addOrderOf k := by
    intro hpdvd
    set o := addOrderOf k with ho
    have hopos : 0 < o := addOrderOf_pos k
    set y := (o / p) • k with hy
    have hpy : p • y = 0 := by
      rw [hy, smul_smul, Nat.mul_div_cancel' hpdvd]
      exact addOrderOf_nsmul_eq_zero k
    have hyP : y ∈ P := by
      rw [hP, AddCommGroup.mem_primaryComponent]
      exact ⟨1, by rw [pow_one]; exact hpy⟩
    have hpiy : π y = 0 := by rw [hy, map_nsmul, hk, smul_zero]
    have hy0 : y = 0 := by
      have hx := hret ⟨y, hyP⟩
      rw [hpiy] at hx
      exact (Subtype.ext_iff.1 hx.symm).trans rfl
    have hdvd2 : o ∣ o / p := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by rw [← hy]; exact hy0)
    have hpp : p.Prime := Fact.out
    have hpos2 : 0 < o / p := Nat.div_pos (Nat.le_of_dvd hopos hpdvd) hpp.pos
    exact absurd (Nat.le_of_dvd hpos2 hdvd2) (not_le.2 (Nat.div_lt_self hopos hpp.one_lt))
  -- so `pⁿ` is invertible modulo `addOrderOf k`, giving a `pⁿ`-th root of `k`
  have hcop2 : Nat.Coprime (p ^ n) (addOrderOf k) :=
    (((Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hcopr).pow_left n)
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 hcop2
  refine ⟨s • k, ?_⟩
  change (p : ℤ) ^ n • (s • k) = k
  rw [smul_smul]
  have h1 : (p : ℤ) ^ n * s = 1 - t * ((addOrderOf k : ℕ) : ℤ) := by
    push_cast at hst ⊢; linarith
  rw [h1, sub_smul, one_smul, mul_smul, natCast_zsmul, addOrderOf_nsmul_eq_zero,
    smul_zero, sub_zero]

/-- **`p`-primary projection of a finite abelian group** (blueprint proof step
(2), primary decomposition). The additive retraction `G ↠ (G)(p)` onto the
`p`-primary component of a finite abelian group `G`. See `exists_primaryProj` for
the construction; the retraction and kernel-`p`-divisibility properties are
`primaryProj_retraction` and `primaryProj_ker_le`.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (proof step (2)) -/
noncomputable def primaryProj (G : Type*) [AddCommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] : G →+ ↥(AddCommGroup.primaryComponent G p) :=
  (exists_primaryProj G p).choose

/-- `primaryProj` is a retraction onto the `p`-primary component: it restricts to
the identity on `(G)(p)` (hence is surjective).
-- blueprint.tex profinite-cohom:norm-padic-cofinal (proof step (2)) -/
theorem primaryProj_retraction (G : Type*) [AddCommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] (x : ↥(AddCommGroup.primaryComponent G p)) :
    primaryProj G p (x : G) = x :=
  (exists_primaryProj G p).choose_spec.1 x

/-- The kernel of `primaryProj` (the prime-to-`p` part of `G`) is `p`-divisible:
for every `n`, every kernel element lies in `pⁿ·G` (multiplication by `p` is
surjective on the prime-to-`p` part).
-- blueprint.tex profinite-cohom:norm-padic-cofinal (proof step (2)) -/
theorem primaryProj_ker_le (G : Type*) [AddCommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (primaryProj G p).ker ≤ AddMonoidHom.range ((smulAddHom ℤ G) ((p : ℤ) ^ n)) :=
  (exists_primaryProj G p).choose_spec.2 n

/-- **Uniform `p`-power annihilator of a finite `p`-primary component.** The
`p`-primary component of a finite abelian group `G` is annihilated by a single
`p`-power: taking `N = (exponent ↥(G)(p)).factorization p`, every element of
`(G)(p)` is killed by `p ^ N` (the order of such an element is a `p`-power
dividing the exponent, hence divides `p ^ N`).

Used by `primaryProj_natural` to make the prime-to-`p` part of `G` land in
`p ^ N · G`, where the retraction of `H` kills it. -/
private theorem exists_primaryComponent_annihilator (G : Type*) [AddCommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] :
    ∃ N : ℕ, ∀ w : G, w ∈ AddCommGroup.primaryComponent G p → (p : ℕ) ^ N • w = 0 := by
  have hpp : p.Prime := Fact.out
  set e := AddMonoid.exponent ↥(AddCommGroup.primaryComponent G p) with he
  refine ⟨e.factorization p, ?_⟩
  intro w hw
  obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent_iff_addOrderOf).1 hw
  -- order of the corresponding subtype element divides the exponent
  have hord : addOrderOf (⟨w, hw⟩ : ↥(AddCommGroup.primaryComponent G p)) = p ^ k := by
    rw [AddSubgroup.addOrderOf_mk]; exact hk
  have hdvd_e : addOrderOf (⟨w, hw⟩ : ↥(AddCommGroup.primaryComponent G p)) ∣ e :=
    AddMonoid.addOrder_dvd_exponent _
  rw [hord] at hdvd_e
  have hle : k ≤ e.factorization p :=
    (Nat.Prime.pow_dvd_iff_le_factorization hpp AddMonoid.exponent_ne_zero_of_finite).1 hdvd_e
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (by rw [hk]; exact pow_dvd_pow p hle)


/-- **`p`-adic completion of a f.g. group as an inverse limit.** For a finitely
generated abelian group `B` and prime `p`, the `p`-adic completion `B ⊗ ℤ_p` is
the inverse limit `varprojlim_n B/pⁿB` of the finite quotients by the `p`-adic
filtration `n ↦ range (p^n • ·)`. This is the right-hand identification used in
the blueprint node `profinite-cohom:norm-padic-cofinal`.

Proof strategy (deferred to `profinite-cohom-2-1-1-1-3`): `ℤ_[p] = varprojlim ℤ/pⁿℤ`
via Mathlib's `PadicInt` universal property, and tensoring the f.g. group `B`
with the inverse limit of the finite quotients `ℤ/pⁿℤ` commutes past the limit
(`B ⊗ ℤ/pⁿℤ = B/pⁿB`), giving `B ⊗ ℤ_p = varprojlim_n B/pⁿB`.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (RHS `varprojlim_n B/pⁿB`) -/
-- Universe note: `B` lives in `Type` (universe 0) rather than `Type*` because the
-- Mathlib bridge `AdicCompletion.ofTensorProductEquivOfFiniteNoetherian` is stated
-- with `R` and `M` in the *same* universe (`AsTensorProduct.lean`, section `Noetherian`,
-- `variable {R : Type u} (M : Type u)`); with `R = ℤ : Type 0` this forces `B : Type 0`.
-- This is harmless for the blueprint: the object of interest is a finitely generated
-- abelian group, which is always isomorphic to one in `Type 0`.
noncomputable def tensorPadic_equiv_invLim_padic {B : Type} [AddCommGroup B]
    [Module.Finite ℤ B] :
    TensorProduct ℤ B ℤ_[p] ≃+
      ↥(invLim (fun n : ℕ =>
        AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)))) :=
  -- Compose the four bridges:
  -- (1) `B ⊗ ℤ_[p] ≃ ℤ_[p] ⊗ B` (`TensorProduct.comm`);
  -- (2) `ℤ_[p] ⊗ B ≃ AdicCompletion (span p) ℤ ⊗ B` (p-adic bridge, task -1);
  -- (3) `AdicCompletion (span p) ℤ ⊗[ℤ] B ≃ AdicCompletion (span p) B`
  --     (Mathlib `ofTensorProductEquivOfFiniteNoetherian`, `Module.Finite ℤ B`, ℤ Noetherian);
  -- (4) `AdicCompletion (span p) B ≃ invLim (p-adic filtration)` (task -2).
  (TensorProduct.comm ℤ B ℤ_[p]).toAddEquiv.trans <|
    (TensorProduct.congr (padicIntAddEquivAdicCompletion p).toIntLinearEquiv
        (LinearEquiv.refl ℤ B)).toAddEquiv.trans <|
      (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian
          (Ideal.span {(p : ℤ)}) B).toAddEquiv.trans
        (adicCompletionEquivInvLim p)

-- `tensorPadic_equiv_invLim_padic` is a `.trans` chain of four named equivalences (no new data);
-- tagging it keeps the naturality lemmas below seam-free (PORT_STANDARD §2).
attribute [implicit_reducible] tensorPadic_equiv_invLim_padic

/-- **Functoriality of `invLim` under a base isomorphism.** If an additive
equivalence `φ : C ≃+ B` carries a filtration `D_` on `C` to a filtration `B_`
on `B` (`(D_ n).map φ = B_ n`), then the two subgroup-quotient inverse limits are
isomorphic. This is used purely to transport `tensorPadic_equiv_invLim_padic`
between universes (via `Shrink`). -/
noncomputable def invLim_congr {C B : Type*} [AddCommGroup C] [AddCommGroup B]
    {Λ : Type*} {D_ : Λ → AddSubgroup C} {B_ : Λ → AddSubgroup B} (φ : C ≃+ B)
    (hmap : ∀ n, (D_ n).map (φ : C →+ B) = B_ n) :
    ↥(invLim D_) ≃+ ↥(invLim B_) := by
  classical
  -- Per-component quotient isomorphisms `C ⧸ D_ n ≃+ B ⧸ B_ n`.
  let e : ∀ n, C ⧸ D_ n ≃+ B ⧸ B_ n := fun n =>
    QuotientAddGroup.congr (D_ n) (B_ n) φ (hmap n)
  -- Order transfer: `φ` is an equiv, so it reflects the filtration ordering.
  have hle : ∀ {l m}, D_ l ≤ D_ m ↔ B_ l ≤ B_ m := by
    intro l m
    rw [← hmap l, ← hmap m]
    exact (AddSubgroup.map_le_map_iff_of_injective (f := (φ : C →+ B)) φ.injective).symm
  -- `qm` commutes with the component isomorphisms.
  have hcomm : ∀ {l m} (hD : D_ l ≤ D_ m) (hB : B_ l ≤ B_ m) (x : C ⧸ D_ l),
      qm hB (e l x) = e m (qm hD x) := by
    intro l m hD hB x
    induction x using QuotientAddGroup.induction_on with
    | _ c => rfl
  have hcomm' : ∀ {l m} (hD : D_ l ≤ D_ m) (hB : B_ l ≤ B_ m) (y : B ⧸ B_ l),
      qm hD ((e l).symm y) = (e m).symm (qm hB y) := by
    intro l m hD hB y
    apply (e m).injective
    rw [(e m).apply_symm_apply, ← hcomm hD hB, (e l).apply_symm_apply]
  refine ⟨⟨fun x => ⟨fun n => e n (x.1 n), ?_⟩,
      fun y => ⟨fun n => (e n).symm (y.1 n), ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [mem_invLim_iff]; intro l m hB
    have hD : D_ l ≤ D_ m := hle.2 hB
    rw [hcomm hD hB, (mem_invLim_iff D_ _).1 x.2 l m hD]
  · rw [mem_invLim_iff]; intro l m hD
    have hB : B_ l ≤ B_ m := hle.1 hD
    rw [hcomm' hD hB, (mem_invLim_iff B_ _).1 y.2 l m hB]
  · intro x; apply Subtype.ext; funext n; exact (e n).symm_apply_apply _
  · intro y; apply Subtype.ext; funext n; exact (e n).apply_symm_apply _
  · intro x y; apply Subtype.ext; funext n; exact map_add (e n) _ _

/-- **Universe-general `p`-adic bridge.** The same identification as
`tensorPadic_equiv_invLim_padic`, but for a finitely generated abelian group
`B : Type*` in an arbitrary universe. Since a finitely generated `ℤ`-module is
`Small.{0}`, we transport the `Type 0` statement along `Shrink.{0} B` using
`invLim_congr` and `TensorProduct.congr`.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (RHS bridge B ⊗ ℤ_p, universe transport) -/
noncomputable def tensorPadic_equiv_invLim_padic' {B : Type*} [AddCommGroup B]
    [Module.Finite ℤ B] :
    TensorProduct ℤ B ℤ_[p] ≃+
      ↥(invLim (fun n : ℕ =>
        AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)))) := by
  classical
  haveI : Small.{0} B := Module.Finite.small ℤ B
  haveI : Module.Finite ℤ (Shrink.{0} B) := Module.Finite.shrink
  let e' : Shrink.{0} B ≃ₗ[ℤ] B := Shrink.linearEquiv ℤ B
  -- `e'` carries the `p`-adic filtration on `Shrink.{0} B` to the one on `B`.
  have hmap : ∀ n : ℕ,
      (AddMonoidHom.range ((smulAddHom ℤ (Shrink.{0} B)) ((p : ℤ) ^ n))).map
          (e'.toAddEquiv : Shrink.{0} B →+ B)
        = AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)) := by
    intro n
    ext b
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, smulAddHom_apply,
      LinearEquiv.coe_toAddEquiv]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e' x, by simp [map_zsmul]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(p : ℤ) ^ n • e'.symm y, ⟨e'.symm y, rfl⟩, by simp [map_zsmul]⟩
  let eL := invLim_congr
    (D_ := fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ (Shrink.{0} B)) ((p : ℤ) ^ n)))
    (B_ := fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)))
    e'.toAddEquiv hmap
  exact ((TensorProduct.congr e'.symm (LinearEquiv.refl ℤ ℤ_[p])).toAddEquiv).trans
    ((tensorPadic_equiv_invLim_padic p (B := Shrink.{0} B)).trans eL)

/-! ### Base-change naturality of the `p`-adic bridge `B ⊗ ℤ_p ≃ varprojlim B/pⁿB`

We prove that `tensorPadic_equiv_invLim_padic'` intertwines the base change
`φ ⊗ id_{ℤ_p}` (for a `ℤ`-linear map `φ : X →ₗ[ℤ] Y` between finitely generated
abelian groups) with the componentwise map `QuotientAddGroup.map φ` on the inverse
limit of the `p`-adic filtration. This is the third factor square of the
degree-`0` `p`-adic bridge naturality (task `dual-5-1-2-2-2-2-3-1-1-1-6-4`).
-- blueprint.tex profinite-cohom:norm-padic-cofinal (naturality of the RHS bridge B ⊗ ℤ_p) -/

/-- The `p`-adic filtration layer `range (pⁿ • ·)` on an abelian group. -/
def padicRange (B : Type*) [AddCommGroup B] (n : ℕ) : AddSubgroup B :=
  AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n))

-- `padicRange B n` is the transparent wrapper `AddMonoidHom.range (smulAddHom ℤ B (p ^ n))`;
-- tagging it keeps `padicRange_le_comap` and the bridge naturality lemmas seam-free.
attribute [implicit_reducible] padicRange

omit [Fact (Nat.Prime p)] in
/-- Any additive map carries the `p`-adic filtration into the `p`-adic filtration:
`padicRange X n ≤ (padicRange Y n).comap φ` (immediate from `φ (pⁿ • x) = pⁿ • φ x`). -/
theorem padicRange_le_comap {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (φ : X →+ Y) (n : ℕ) :
    padicRange p X n ≤ (padicRange p Y n).comap φ := by
  intro a ha
  rw [AddSubgroup.mem_comap]
  obtain ⟨x, rfl⟩ := ha
  exact ⟨φ x, by simp only [smulAddHom_apply, map_zsmul]⟩

omit [Fact (Nat.Prime p)] in
open scoped Pointwise in
/-- The additive subgroup underlying the `n`-th `(p)`-adic-completion filtration
step equals the `p`-adic filtration layer `padicRange`. (Extracted from the local
`heq` inside `adicCompletionEquivInvLim`.) -/
theorem padicSubmodule_toAddSubgroup_eq {B : Type*} [AddCommGroup B] (n : ℕ) :
    ((Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ B)).toAddSubgroup = padicRange p B n := by
  refine AddSubgroup.ext fun x => ?_
  rw [padicRange, Submodule.mem_toAddSubgroup, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
    AddMonoidHom.mem_range]
  simp only [Submodule.mem_top, true_and, smulAddHom_apply]

/-- Component formula for `adicCompletionEquivInvLim`: the `n`-th component is the
transition map `qm` applied to the `n`-th adic-completion component. -/
theorem adicCompletionEquivInvLim_coe {B : Type*} [AddCommGroup B]
    (z : AdicCompletion (Ideal.span {(p : ℤ)}) B) (n : ℕ) :
    ((adicCompletionEquivInvLim p z).1 n)
      = qm (le_of_eq (padicSubmodule_toAddSubgroup_eq p n)) (z.val n) := rfl

/-- **Base-change naturality of `adicCompletionEquivInvLim`.** The component
formula plus `AdicCompletion.map_val_apply` reduce the square to a coset
computation on representatives. -/
theorem adicCompletionEquivInvLim_map_coe {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (φ : X →ₗ[ℤ] Y) (w : AdicCompletion (Ideal.span {(p : ℤ)}) X) (n : ℕ) :
    ((adicCompletionEquivInvLim p (AdicCompletion.map (Ideal.span {(p : ℤ)}) φ w)).1 n)
      = QuotientAddGroup.map (padicRange p X n) (padicRange p Y n) φ.toAddMonoidHom
          (padicRange_le_comap p φ.toAddMonoidHom n)
          ((adicCompletionEquivInvLim p w).1 n) := by
  rw [adicCompletionEquivInvLim_coe, adicCompletionEquivInvLim_coe,
    AdicCompletion.map_val_apply]
  induction w.val n using Submodule.Quotient.induction_on with
  | _ u => rfl

/-- **Naturality of the tensor–adic chain** `ofTensorProduct ∘ congr ∘ comm`
(the `Type 0` `p`-adic bridge minus the final `adicCompletionEquivInvLim` step):
it intertwines `φ ⊗ id` with `AdicCompletion.map φ`. Proof by simple-tensor
induction using `ofTensorProduct_tmul`, `map_of`, `map_smul`. -/
private theorem padicChain_naturality {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (φ : X →ₗ[ℤ] Y) (x : X ⊗[ℤ] ℤ_[p]) :
    AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)}) Y
        (TensorProduct.congr (padicIntAddEquivAdicCompletion p).toIntLinearEquiv
          (LinearEquiv.refl ℤ Y) (TensorProduct.comm ℤ Y ℤ_[p] (LinearMap.rTensor ℤ_[p] φ x)))
      = AdicCompletion.map (Ideal.span {(p : ℤ)}) φ
          (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)}) X
            (TensorProduct.congr (padicIntAddEquivAdicCompletion p).toIntLinearEquiv
              (LinearEquiv.refl ℤ X) (TensorProduct.comm ℤ X ℤ_[p] x))) := by
  induction x using TensorProduct.inductionOn with
  | tmul a z =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.comm_tmul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply,
      AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply,
      AdicCompletion.ofTensorProduct_tmul, map_smul, AdicCompletion.map_of]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- **Type-`0` base-change naturality of `tensorPadic_equiv_invLim_padic`**
(componentwise). For a `ℤ`-linear map `φ : X →ₗ[ℤ] Y` between finitely generated
abelian groups (both in `Type`), the `p`-adic bridge intertwines `φ ⊗ id_{ℤ_p}`
with the componentwise induced map `QuotientAddGroup.map φ`. -/
theorem tensorPadic_equiv_invLim_padic_naturality {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (φ : X →ₗ[ℤ] Y) (x : X ⊗[ℤ] ℤ_[p]) (n : ℕ) :
    ((tensorPadic_equiv_invLim_padic p (LinearMap.rTensor ℤ_[p] φ x)).1 n)
      = QuotientAddGroup.map (padicRange p X n) (padicRange p Y n) φ.toAddMonoidHom
          (padicRange_le_comap p φ.toAddMonoidHom n)
          ((tensorPadic_equiv_invLim_padic p x).1 n) := by
  change ((adicCompletionEquivInvLim p
      (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)}) Y
        (TensorProduct.congr (padicIntAddEquivAdicCompletion p).toIntLinearEquiv
          (LinearEquiv.refl ℤ Y)
          (TensorProduct.comm ℤ Y ℤ_[p] (LinearMap.rTensor ℤ_[p] φ x))))).1 n)
    = QuotientAddGroup.map (padicRange p X n) (padicRange p Y n) φ.toAddMonoidHom
        (padicRange_le_comap p φ.toAddMonoidHom n)
        ((adicCompletionEquivInvLim p
          (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)}) X
            (TensorProduct.congr (padicIntAddEquivAdicCompletion p).toIntLinearEquiv
              (LinearEquiv.refl ℤ X) (TensorProduct.comm ℤ X ℤ_[p] x)))).1 n)
  rw [padicChain_naturality]
  exact adicCompletionEquivInvLim_map_coe p φ _ n

/-- Component formula for `invLim_congr`: the `n`-th component is the induced
quotient equivalence `QuotientAddGroup.congr` on the `n`-th component. -/
theorem invLim_congr_coe {C B : Type*} [AddCommGroup C] [AddCommGroup B]
    {Λ : Type*} {D_ : Λ → AddSubgroup C} {B_ : Λ → AddSubgroup B} (φ : C ≃+ B)
    (hmap : ∀ n, (D_ n).map (φ : C →+ B) = B_ n)
    (x : ↥(invLim D_)) (n : Λ) :
    ((invLim_congr φ hmap x).1 n) = QuotientAddGroup.congr (D_ n) (B_ n) φ (hmap n) (x.1 n) := rfl

omit [Fact (Nat.Prime p)] in
/-- The `Shrink` transport of the `p`-adic filtration: the `Type 0` shrinking
equivalence carries `padicRange (Shrink B)` onto `padicRange B`. -/
theorem shrink_padicRange_map (B : Type*) [AddCommGroup B] [Small.{0} B] (n : ℕ) :
    (padicRange p (Shrink.{0} B) n).map (Shrink.linearEquiv ℤ B).toAddEquiv = padicRange p B n := by
  ext b
  simp only [padicRange, AddSubgroup.mem_map, AddMonoidHom.mem_range, smulAddHom_apply,
    LinearEquiv.coe_toAddEquiv]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨Shrink.linearEquiv ℤ B x, by simp [map_zsmul]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(p : ℤ) ^ n • (Shrink.linearEquiv ℤ B).symm y,
      ⟨(Shrink.linearEquiv ℤ B).symm y, rfl⟩, by simp [map_zsmul]⟩

/-- Component formula for the universe-general bridge `tensorPadic_equiv_invLim_padic'`. -/
theorem tensorPadic_equiv_invLim_padic'_coe {B : Type*} [AddCommGroup B] [Module.Finite ℤ B]
    (w : B ⊗[ℤ] ℤ_[p]) (n : ℕ) :
    haveI : Small.{0} B := Module.Finite.small ℤ B
    haveI : Module.Finite ℤ (Shrink.{0} B) := Module.Finite.shrink
    ((tensorPadic_equiv_invLim_padic' p w).1 n)
      = QuotientAddGroup.congr (padicRange p (Shrink.{0} B) n) (padicRange p B n)
          (Shrink.linearEquiv ℤ B).toAddEquiv (shrink_padicRange_map p B n)
          ((tensorPadic_equiv_invLim_padic p (B := Shrink.{0} B)
            (TensorProduct.congr (Shrink.linearEquiv ℤ B).symm
              (LinearEquiv.refl ℤ ℤ_[p]) w)).1 n) :=
  rfl

/-- Commuting the `Shrink`-transport `congr` past base change: `congr eY⁻¹ ⊗ id`
followed by `φ ⊗ id` equals the transported map `ψ ⊗ id` followed by `congr eX⁻¹`,
where `ψ = eY⁻¹ ∘ φ ∘ eX`. -/
private theorem shrink_congr_rTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Small.{0} X] [Small.{0} Y] (φ : X →ₗ[ℤ] Y) (x : X ⊗[ℤ] ℤ_[p]) :
    TensorProduct.congr (Shrink.linearEquiv ℤ Y).symm (LinearEquiv.refl ℤ ℤ_[p])
        (LinearMap.rTensor ℤ_[p] φ x)
      = LinearMap.rTensor ℤ_[p]
          ((Shrink.linearEquiv ℤ Y).symm.toLinearMap ∘ₗ φ ∘ₗ (Shrink.linearEquiv ℤ X).toLinearMap)
          (TensorProduct.congr (Shrink.linearEquiv ℤ X).symm (LinearEquiv.refl ℤ ℤ_[p]) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a z =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- `tensorPadic_equiv_invLim_padic_naturality` restated at the `Shrink` spelling in which
`tensorPadic_equiv_invLim_padic'_coe` presents it: the modules `Shrink.{0} X`, `Shrink.{0} Y`
carry Mathlib's transported `Shrink.instAddCommMonoid`/`Shrink.instModule` (in
`eY⁻¹ ∘ φ ∘ eX`, in the tensor products and in the `Module.Finite` instances), whereas the
`Type 0` lemma is stated at `AddCommGroup.toIntModule`. The two `ℤ`-module structures agree,
but not reducibly, so `rw` cannot match the `Type 0` pattern in that goal. -/
private theorem tensorPadic_equiv_invLim_padic_naturality_shrink {X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    [Small.{0} X] [Small.{0} Y] (φ : X →ₗ[ℤ] Y) (x : X ⊗[ℤ] ℤ_[p]) (n : ℕ) :
    haveI : Module.Finite ℤ (Shrink.{0} X) := Module.Finite.shrink
    haveI : Module.Finite ℤ (Shrink.{0} Y) := Module.Finite.shrink
    ((tensorPadic_equiv_invLim_padic p (B := Shrink.{0} Y) (LinearMap.rTensor ℤ_[p]
        ((Shrink.linearEquiv ℤ Y).symm.toLinearMap ∘ₗ φ ∘ₗ (Shrink.linearEquiv ℤ X).toLinearMap)
        (TensorProduct.congr (Shrink.linearEquiv ℤ X).symm (LinearEquiv.refl ℤ ℤ_[p]) x))).1 n)
      = QuotientAddGroup.map (padicRange p (Shrink.{0} X) n) (padicRange p (Shrink.{0} Y) n)
          ((Shrink.linearEquiv ℤ Y).symm.toLinearMap ∘ₗ φ ∘ₗ
            (Shrink.linearEquiv ℤ X).toLinearMap).toAddMonoidHom
          (padicRange_le_comap p _ n)
          ((tensorPadic_equiv_invLim_padic p (B := Shrink.{0} X)
            (TensorProduct.congr (Shrink.linearEquiv ℤ X).symm
              (LinearEquiv.refl ℤ ℤ_[p]) x)).1 n) := by
  have : Module.Finite ℤ (Shrink.{0} X) := Module.Finite.shrink
  have : Module.Finite ℤ (Shrink.{0} Y) := Module.Finite.shrink
  exact tensorPadic_equiv_invLim_padic_naturality p _ _ n

/-- **Base-change naturality of `tensorPadic_equiv_invLim_padic'`** (componentwise,
universe-general). For a `ℤ`-linear map `φ : X →ₗ[ℤ] Y` between finitely generated
abelian groups, the universe-general `p`-adic bridge intertwines `φ ⊗ id_{ℤ_p}` with
the componentwise induced map `QuotientAddGroup.map φ` on `varprojlim X/pⁿX`. This is
the reusable core consumed by the factor-3 square (and its packaged form). -/
-- Length (whole declaration 30 lines: a 7-line signature and a 23-line body of which 17 are
-- tactic lines; PORT_STANDARD rule 6's 40-line threshold is measured here on non-blank,
-- non-comment lines of the proof body, so this one is under it -- the comment is kept for the
-- record because the raw span including the docstring reads longer): necessary.
-- (1) yes -- the statement is universe-general, so the proof must descend to `Shrink.{0}` and
-- carry the smallness/finiteness instances plus the transported `Shrink.instModule` spelling of
-- `ψ` by hand; (2) the reusable core is already extracted upstream of here:
-- `tensorPadic_equiv_invLim_padic_naturality` (the `Type 0` naturality) and `shrink_congr_rTensor`
-- do the mathematics, and this proof is the universe transport plus one coset identity;
-- (3) the strategy is the standard shrink-transport, not circular; the `Shrink.instModule`
-- spelling is handled by `tensorPadic_equiv_invLim_padic_naturality_shrink`.
theorem tensorPadic_equiv_invLim_padic'_naturality_coe {X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (φ : X →ₗ[ℤ] Y) (x : X ⊗[ℤ] ℤ_[p]) (n : ℕ) :
    ((tensorPadic_equiv_invLim_padic' p (LinearMap.rTensor ℤ_[p] φ x)).1 n)
      = QuotientAddGroup.map (padicRange p X n) (padicRange p Y n) φ.toAddMonoidHom
          (padicRange_le_comap p φ.toAddMonoidHom n)
          ((tensorPadic_equiv_invLim_padic' p x).1 n) := by
  have : Small.{0} X := Module.Finite.small ℤ X
  have : Small.{0} Y := Module.Finite.small ℤ Y
  have : Module.Finite ℤ (Shrink.{0} X) := Module.Finite.shrink
  have : Module.Finite ℤ (Shrink.{0} Y) := Module.Finite.shrink
  -- No type ascription on `ψ`: its `Module ℤ (Shrink _)` instances must be the transported
  -- `Shrink.instModule` ones carried by `Shrink.linearEquiv`, not `AddCommGroup.toIntModule`.
  set ψ :=
    (Shrink.linearEquiv ℤ Y).symm.toLinearMap ∘ₗ φ ∘ₗ (Shrink.linearEquiv ℤ X).toLinearMap with hψ
  -- The naturality composite sits at the `Shrink.instModule` spelling (`rw` with the `Type 0`
  -- `tensorPadic_equiv_invLim_padic_naturality` fails: "Did not find an occurrence of the
  -- pattern"), so rewrite with its restatement at that spelling, before folding `ψ`.
  rw [tensorPadic_equiv_invLim_padic'_coe, tensorPadic_equiv_invLim_padic'_coe,
    shrink_congr_rTensor, tensorPadic_equiv_invLim_padic_naturality_shrink, ← hψ]
  -- Remaining: a per-component coset identity relating the two `QuotientAddGroup`
  -- transports through `ψ = eY⁻¹ ∘ φ ∘ eX`.
  generalize (tensorPadic_equiv_invLim_padic p (B := Shrink.{0} X)
    (TensorProduct.congr (Shrink.linearEquiv ℤ X).symm (LinearEquiv.refl ℤ ℤ_[p]) x)).1 n = s
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective s
  have huv : (Shrink.linearEquiv ℤ Y) (ψ u) = φ ((Shrink.linearEquiv ℤ X) u) := by
    rw [hψ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact congrArg QuotientAddGroup.mk huv

/-! ### Bridging `invLimPrimary` to a subgroup-quotient inverse limit `invLim K_`

To feed the `p`-primary inverse limit `invLimPrimary B_ p = varprojlim_λ (B/B_λ)(p)`
into the `invLim_equiv_of_cofinal` engine (which consumes a *subgroup-quotient*
inverse limit `invLim`), we realize each finite `p`-primary quotient `(B/B_λ)(p)`
as an honest quotient `B ⧸ K_λ`, where `K_λ` is the kernel of the composite
`B → B/B_λ → (B/B_λ)(p)`. The retraction naturality of `primaryProj` makes the
family `K_` downward directed and identifies the two inverse limits. -/

section KerPrimary

variable {B : Type*} [AddCommGroup B] {Λ : Type*} (B_ : Λ → AddSubgroup B)
  (p : ℕ) [Fact p.Prime]

/-- **Naturality of the `p`-primary retraction.** For finite abelian groups
`G, H` and *any* additive map `f : G →+ H`, the retraction `primaryProj · p`
commutes with `f`: `primaryProj H p (f x) = f (primaryProj G p x)` (as elements
of `H`). This is the abelian primary decomposition being functorial — `f` maps
the `p`-part into the `p`-part and the prime-to-`p` part into the prime-to-`p`
part, and the decomposition is unique.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (proof step (2), naturality) -/
-- Length (35 nonblank lines, 30 of them tactic lines, i.e. under the 40-line threshold after the
-- extraction described in (2); comment kept for the record): necessary. (1) yes — naturality is
-- proved by
-- uniqueness of the `p`-primary/prime-to-`p` splitting, which needs the uniform annihilation
-- exponent `N` and the prime-to-`p` divisibility witness to be produced first; (2) yes, and it is
-- extracted: the uniform `p`-power annihilator of the finite `p`-primary component of `H` was a
-- self-contained 15-line general fact with no dependence on `f` or `primaryProj`, and is now the
-- private `exists_primaryComponent_annihilator` stated next to `primaryProj_ker_le`; what remains
-- below is only the three-term decomposition argument, whose other input is the `primaryProj` API
-- (`primaryProj_retraction`, `primaryProj_ker_le`); (3) the strategy (uniqueness of the
-- decomposition, applied to `f x`) is the shortest available and not circular.
theorem primaryProj_natural {G H : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup H] [Finite H] (f : G →+ H) (x : G) :
    (primaryProj H p (f x) : H) = f (primaryProj G p x : G) := by
  classical
  have hpp : p.Prime := Fact.out
  -- Uniform `p`-power annihilation of the finite `p`-primary component of `H`.
  obtain ⟨N, hN⟩ := exists_primaryComponent_annihilator H p
  -- decompose `x = (primaryProj G p x) + z` with `z` in the kernel
  set y : G := (primaryProj G p x : G) with hy
  set z : G := x - y with hz
  have hzker : primaryProj G p z = 0 := by
    rw [hz, map_sub, hy, primaryProj_retraction, sub_self]
  -- claim (2): `f y` lies in the `p`-primary part of `H`, hence is fixed by `primaryProj`
  have hymem : y ∈ AddCommGroup.primaryComponent G p := hy ▸ (primaryProj G p x).2
  have hfy : f y ∈ AddCommGroup.primaryComponent H p := by
    rw [AddCommGroup.mem_primaryComponent_iff_addOrderOf] at hymem ⊢
    obtain ⟨k, hk⟩ := hymem
    have hdvd := addOrderOf_map_dvd f y
    rw [hk] at hdvd
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hpp).1 hdvd
    exact ⟨m, hm⟩
  have hclaim2 : (primaryProj H p (f y) : H) = f y := by
    have := primaryProj_retraction H p ⟨f y, hfy⟩
    simpa using congrArg (Subtype.val) this
  -- claim (3): `f z` maps to `0` under `primaryProj` (it lies in every `pⁿ·H`)
  have hclaim3 : (primaryProj H p (f z) : H) = 0 := by
    obtain ⟨w, hw⟩ := primaryProj_ker_le G p N (AddMonoidHom.mem_ker.2 hzker)
    have hwz : (p : ℤ) ^ N • w = z := hw
    have hfz : f z = (p : ℤ) ^ N • f w := by rw [← hwz, map_zsmul]
    have hsc : (p : ℤ) ^ N = ((p ^ N : ℕ) : ℤ) := by push_cast; ring
    rw [hfz, map_zsmul, AddSubgroup.coe_zsmul, hsc, natCast_zsmul]
    exact hN _ (primaryProj H p (f w)).2
  -- combine
  have key : f y + f z = f x := by rw [hz, ← map_add]; congr 1; abel
  rw [← key, map_add, AddSubgroup.coe_add, hclaim2, hclaim3, add_zero]

variable [∀ l, Finite (B ⧸ B_ l)]

/-- The `p`-primary kernel family: `K_ l = ker(B → B/B_l → (B/B_l)(p))`, the
kernel of the composite of the quotient map with the `p`-primary retraction.
Each `B ⧸ K_ l` is (isomorphic to) the finite `p`-primary quotient `(B/B_l)(p)`.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (varprojlim (B/B_λ)(p) as inverse limit) -/
noncomputable def kerPrimary (l : Λ) : AddSubgroup B :=
  ((primaryProj (B ⧸ B_ l) p).comp (QuotientAddGroup.mk' (B_ l))).ker

-- `kerPrimary l` is the transparent wrapper
-- `((primaryProj _ p).comp (QuotientAddGroup.mk' (B_ l))).ker`;
-- tagging it keeps `le_kerPrimary`, `kerPrimary_mono`, … seam-free.
attribute [implicit_reducible] kerPrimary

/-- `B_ l ≤ K_ l`: the norm subgroup is contained in the `p`-primary kernel. -/
theorem le_kerPrimary (l : Λ) : B_ l ≤ kerPrimary B_ p l := by
  intro x hx
  simp only [kerPrimary, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
    QuotientAddGroup.mk'_apply]
  rw [(QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]

/-- `K_ l` has finite index: `B ⧸ K_ l` is finite (it is a quotient of the finite
`B ⧸ B_ l`). -/
theorem finite_quotient_kerPrimary (l : Λ) : Finite (B ⧸ kerPrimary B_ p l) := by
  refine Finite.of_surjective (qm (le_kerPrimary B_ p l)) ?_
  intro y
  induction y using QuotientAddGroup.induction_on with
  | _ b => exact ⟨QuotientAddGroup.mk' (B_ l) b, by simp [qm]⟩

/-- Monotonicity of the `p`-primary kernel family along the norm filtration:
`B_ n ≤ B_ l → K_ n ≤ K_ l`. This uses naturality of `primaryProj`. -/
theorem kerPrimary_mono {n l : Λ} (h : B_ n ≤ B_ l) :
    kerPrimary B_ p n ≤ kerPrimary B_ p l := by
  intro x hx
  simp only [kerPrimary, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
    QuotientAddGroup.mk'_apply] at hx ⊢
  apply Subtype.ext
  have hmk : (QuotientAddGroup.mk x : B ⧸ B_ l)
      = qm h (QuotientAddGroup.mk x : B ⧸ B_ n) := by
    simp [qm]
  rw [hmk, primaryProj_natural, hx]
  simp

/-- Downward directedness of `K_`, inherited from that of `B_`. -/
theorem kerPrimary_directed
    (hdir : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m) (l m : Λ) :
    ∃ n, kerPrimary B_ p n ≤ kerPrimary B_ p l ∧ kerPrimary B_ p n ≤ kerPrimary B_ p m := by
  obtain ⟨n, h1, h2⟩ := hdir l m
  exact ⟨n, kerPrimary_mono B_ p h1, kerPrimary_mono B_ p h2⟩

/-- The componentwise isomorphism `B ⧸ K_ l ≃+ (B/B_l)(p)`, the first-isomorphism
theorem for the surjection `B → B/B_l → (B/B_l)(p)` whose kernel is `K_ l`. -/
noncomputable def kerPrimaryQuotEquiv (l : Λ) :
    (B ⧸ kerPrimary B_ p l) ≃+ ↥(AddCommGroup.primaryComponent (B ⧸ B_ l) p) :=
  QuotientAddGroup.quotientKerEquivOfSurjective
    ((primaryProj (B ⧸ B_ l) p).comp (QuotientAddGroup.mk' (B_ l)))
    (by
      rw [AddMonoidHom.coe_comp]
      refine Function.Surjective.comp ?_ (QuotientAddGroup.mk'_surjective (B_ l))
      intro y
      exact ⟨(y : B ⧸ B_ l), primaryProj_retraction (B ⧸ B_ l) p y⟩)

-- `kerPrimaryQuotEquiv l` is `QuotientAddGroup.quotientKerEquivOfSurjective` applied to that same
-- composite (only the surjectivity proof is new); tagging it keeps
-- `kerPrimaryQuotEquiv_natural` seam-free.
attribute [implicit_reducible] kerPrimaryQuotEquiv

/-- Compatibility of the componentwise isomorphisms with the transition maps: the
iso `kerPrimaryQuotEquiv` intertwines the `qm`-transition on the `invLim K_` side
with the `qm`-transition (on coercions) on the `invLimPrimary` side. -/
theorem kerPrimaryQuotEquiv_natural {n l : Λ} (h : B_ n ≤ B_ l)
    (w : B ⧸ kerPrimary B_ p n) :
    (kerPrimaryQuotEquiv B_ p l (qm (kerPrimary_mono B_ p h) w) : B ⧸ B_ l)
      = qm h (kerPrimaryQuotEquiv B_ p n w : B ⧸ B_ n) := by
  induction w using QuotientAddGroup.induction_on with
  | _ x =>
    have hqm : qm (kerPrimary_mono B_ p h) (QuotientAddGroup.mk x)
        = (QuotientAddGroup.mk x : B ⧸ kerPrimary B_ p l) := by
      simp [qm, QuotientAddGroup.map_mk]
    rw [hqm]
    have hl : (kerPrimaryQuotEquiv B_ p l (QuotientAddGroup.mk x) : B ⧸ B_ l)
        = (primaryProj (B ⧸ B_ l) p (QuotientAddGroup.mk x) : B ⧸ B_ l) := rfl
    have hn : (kerPrimaryQuotEquiv B_ p n (QuotientAddGroup.mk x) : B ⧸ B_ n)
        = (primaryProj (B ⧸ B_ n) p (QuotientAddGroup.mk x) : B ⧸ B_ n) := rfl
    rw [hl, hn]
    have hmk : (QuotientAddGroup.mk x : B ⧸ B_ l)
        = qm h (QuotientAddGroup.mk x : B ⧸ B_ n) := by
      simp [qm, QuotientAddGroup.map_mk]
    rw [hmk, primaryProj_natural]

/-- **`invLimPrimary B_ p ≃+ invLim K_`.** The `p`-primary inverse limit
`varprojlim_λ (B/B_λ)(p)` is realized as the subgroup-quotient inverse limit
`invLim K_` of the `p`-primary kernel family, so that `invLim_equiv_of_cofinal`
applies. Built from the componentwise isos `kerPrimaryQuotEquiv` and their
transition compatibility `kerPrimaryQuotEquiv_natural`.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (varprojlim (B/B_λ)(p) as inverse limit) -/
-- Length (58 lines, PORT_STANDARD rule 6): necessary. (1) yes — as for `adicCompletionEquivInvLim`
-- this is an `AddEquiv` of inverse limits, i.e. five field obligations; (2) the shared step is
-- already extracted as `kerPrimaryQuotEquiv_natural` (componentwise transition compatibility) and
-- is invoked in each field, so there is nothing left to hoist; (3) the strategy is componentwise
-- transport along `kerPrimaryQuotEquiv`, which is the definitionally intended route.
noncomputable def invLimPrimary_equiv_invLim_ker
    (hdir : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m) :
    ↥(invLimPrimary B_ p) ≃+ ↥(invLim (kerPrimary B_ p)) where
  toFun g := ⟨fun l => (kerPrimaryQuotEquiv B_ p l).symm (g.1 l), by
    -- Compatibility of `f a := (kerPrimaryQuotEquiv a).symm (g a)` along every
    -- `B_`-inclusion `a ≤ b`, transported from the `invLimPrimary` compatibility
    -- of `g` via `kerPrimaryQuotEquiv_natural`.
    have compat : ∀ {a b : Λ} (hab : B_ a ≤ B_ b),
        qm (kerPrimary_mono B_ p hab) ((kerPrimaryQuotEquiv B_ p a).symm (g.1 a))
          = (kerPrimaryQuotEquiv B_ p b).symm (g.1 b) := by
      intro a b hab
      apply (kerPrimaryQuotEquiv B_ p b).injective
      rw [AddEquiv.apply_symm_apply]
      apply Subtype.ext
      have hnat := kerPrimaryQuotEquiv_natural B_ p hab
        ((kerPrimaryQuotEquiv B_ p a).symm (g.1 a))
      rw [AddEquiv.apply_symm_apply] at hnat
      rw [hnat]
      exact g.2 a b hab
    intro l m h
    -- `h : kerPrimary l ≤ kerPrimary m`; factor through a common `B_`-refinement `n`.
    obtain ⟨n, hnl, hnm⟩ := hdir l m
    change qm h ((kerPrimaryQuotEquiv B_ p l).symm (g.1 l))
        = (kerPrimaryQuotEquiv B_ p m).symm (g.1 m)
    calc
      qm h ((kerPrimaryQuotEquiv B_ p l).symm (g.1 l))
          = qm h (qm (kerPrimary_mono B_ p hnl)
              ((kerPrimaryQuotEquiv B_ p n).symm (g.1 n))) := by rw [compat hnl]
      _ = qm (kerPrimary_mono B_ p hnm)
              ((kerPrimaryQuotEquiv B_ p n).symm (g.1 n)) := by rw [qm_qm]
      _ = (kerPrimaryQuotEquiv B_ p m).symm (g.1 m) := compat hnm⟩
  invFun f := ⟨fun l => kerPrimaryQuotEquiv B_ p l (f.1 l), by
    intro l m h
    -- `h : B_ l ≤ B_ m`; transport the `invLim (kerPrimary)` compatibility of `f`.
    have hf := (mem_invLim_iff (kerPrimary B_ p) _).1 f.2 l m (kerPrimary_mono B_ p h)
    have hnat := kerPrimaryQuotEquiv_natural B_ p h (f.1 l)
    rw [hf] at hnat
    exact hnat.symm⟩
  left_inv := by
    intro g
    apply Subtype.ext
    funext l
    exact (kerPrimaryQuotEquiv B_ p l).apply_symm_apply (g.1 l)
  right_inv := by
    intro f
    apply Subtype.ext
    funext l
    exact (kerPrimaryQuotEquiv B_ p l).symm_apply_apply (f.1 l)
  map_add' := by
    intro g₁ g₂
    apply Subtype.ext
    funext l
    exact map_add (kerPrimaryQuotEquiv B_ p l).symm (g₁.1 l) (g₂.1 l)

omit [Fact p.Prime] in
/-- The `p`-adic filtration `n ↦ range (pⁿ • ·)` is downward directed (it is antitone). -/
theorem smulRange_pow_directed (a b : ℕ) :
    ∃ n, AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n))
        ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ a)) ∧
      AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n))
        ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ b)) := by
  have hQle : ∀ {a b : ℕ}, a ≤ b → AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ b))
      ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ a)) := by
    intro a b hab
    rintro _ ⟨x, rfl⟩
    refine ⟨(p : ℤ) ^ (b - a) • x, ?_⟩
    simp only [smulAddHom_apply]
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hab]
  exact ⟨max a b, hQle (le_max_left a b), hQle (le_max_right a b)⟩

/-- **Cofinality A** (`profinite-cohom:norm-padic-cofinal`): every `p`-primary kernel `K_ l`
contains some layer `range (pⁿ • ·)` of the `p`-adic filtration, because the finite
`p`-primary component of `B ⧸ B_ l` is killed by a uniform power of `p`. -/
theorem smulRange_pow_le_kerPrimary (l : Λ) :
    ∃ n : ℕ, AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)) ≤ kerPrimary B_ p l := by
  obtain ⟨N, hN⟩ := exists_primaryComponent_annihilator (B ⧸ B_ l) p
  refine ⟨N, ?_⟩
  rintro _ ⟨b, rfl⟩
  rw [kerPrimary, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, smulAddHom_apply,
    map_zsmul, map_zsmul]
  apply Subtype.ext
  rw [AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero,
    show ((p : ℤ) ^ N) = (((p ^ N : ℕ) : ℤ)) by push_cast; ring, natCast_zsmul]
  exact hN _ (primaryProj (B ⧸ B_ l) p (QuotientAddGroup.mk' (B_ l) b)).2

/-- **Cofinality B** (`profinite-cohom:norm-padic-cofinal`): if `B_` is cofinal below the
`p`-adic filtration, every layer `range (p^N • ·)` contains some `p`-primary kernel `K_ l`
(the prime-to-`p` part of `B ⧸ B_ l` is `p`-divisible, `primaryProj_ker_le`). -/
theorem kerPrimary_le_smulRange_pow
    (hcof : ∀ N : ℕ, ∃ l, B_ l ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ N)))
    (N : ℕ) : ∃ l : Λ, kerPrimary B_ p l ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ N)) := by
  obtain ⟨l, hl⟩ := hcof N
  refine ⟨l, fun x hx => ?_⟩
  rw [kerPrimary, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
    QuotientAddGroup.mk'_apply] at hx
  have hker : (QuotientAddGroup.mk x : B ⧸ B_ l) ∈ (primaryProj (B ⧸ B_ l) p).ker := by
    rw [AddMonoidHom.mem_ker]; exact hx
  obtain ⟨g, hg⟩ := primaryProj_ker_le (B ⧸ B_ l) p N hker
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (B_ l) g
  rw [smulAddHom_apply, QuotientAddGroup.mk'_apply] at hg
  -- `hg : (p:ℤ)^N • mk c = mk x`, so `x - (p:ℤ)^N • c ∈ B_ l`.
  have hmemBl : x - (p : ℤ) ^ N • c ∈ B_ l := by
    rw [← QuotientAddGroup.eq_zero_iff]
    have : (QuotientAddGroup.mk' (B_ l)) (x - (p : ℤ) ^ N • c) = 0 := by
      rw [map_sub, map_zsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, hg,
        sub_self]
    simpa using this
  have h1 : (p : ℤ) ^ N • c ∈ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ N)) := ⟨c, rfl⟩
  have h2 : x - (p : ℤ) ^ N • c ∈ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ N)) :=
    hl hmemBl
  have hx' : x = (p : ℤ) ^ N • c + (x - (p : ℤ) ^ N • c) := by abel
  rw [hx']
  exact add_mem h1 h2

end KerPrimary

/-- **Cofinality of the norm filtration with the `p`-adic filtration.** Let `B`
be a finitely generated abelian group and `(B_λ)` a downward-directed family of
finite-index subgroups that is cofinal below the `p`-adic filtration (for every
`N` some `B_λ ⊆ p ^ N B`). Then the two filtrations are mutually cofinal on
`p`-primary quotients, so `Ĥ(p) = varprojlim_λ (B/B_λ)(p) ≅ B ⊗ ℤ_p`.

The `p`-primary part is modeled by `invLimPrimary B_ p` (`varprojlim (B/B_λ)(p)`),
**not** by `AddCommGroup.primaryComponent ↥(invLim B_) p`: the latter is the wrong
object (see the design note / ℤ_p counterexample).

Used to make `profinite-cohom:topology`(ii) formalization-grade.
-- blueprint.tex profinite-cohom:norm-padic-cofinal (Lemma, sec:profinite-cohom) -/
-- The four directedness/cofinality side conditions of `invLimEquivOfCofinal` are the named
-- theorems `kerPrimary_directed`, `smulRange_pow_directed`, `smulRange_pow_le_kerPrimary` and
-- `kerPrimary_le_smulRange_pow` (extracted from this body in task port-classformations-l31-2, so
-- that `normPadicCofinalEquiv_apply` can name them); what is left is the composite.
noncomputable def normPadicCofinalEquiv {B : Type*} [AddCommGroup B] [Module.Finite ℤ B]
    {Λ : Type*} (B_ : Λ → AddSubgroup B)
    (hfin : ∀ l, Finite (B ⧸ B_ l))
    (hdir : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m)
    (hcof : ∀ N : ℕ, ∃ l, B_ l ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ N))) :
    ↥(invLimPrimary B_ p) ≃+ TensorProduct ℤ B ℤ_[p] := by
  classical
  haveI : ∀ l, Finite (B ⧸ B_ l) := hfin
  -- Chain the equivalences: `invLimPrimary B_ p ≃+ invLim K_ ≃+ invLim Q`, where
  -- `Q n = range (pⁿ • ·)`; the cofinality side conditions are the theorems
  -- `smulRange_pow_le_kerPrimary` / `kerPrimary_le_smulRange_pow`. The final bridge
  -- `invLim Q ≃+ B ⊗ ℤ_[p]` is the universe-general `tensorPadic_equiv_invLim_padic'`
  -- (transported from `Type 0` via `Shrink`).
  exact (invLimPrimary_equiv_invLim_ker B_ p hdir).trans
    ((invLimEquivOfCofinal (kerPrimary B_ p)
        (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)))
        (kerPrimary_directed B_ p hdir) (smulRange_pow_directed p)
        (smulRange_pow_le_kerPrimary B_ p) (kerPrimary_le_smulRange_pow B_ p hcof)).trans
      (tensorPadic_equiv_invLim_padic' p).symm)

/-- `normPadicCofinalEquiv` applied to `x` is the composite of its three factors
`invLimPrimary_equiv_invLim_ker`, `invLimEquivOfCofinal` and
`(tensorPadic_equiv_invLim_padic' p).symm`. All directedness/cofinality witnesses on the
right are free hypotheses (`Prop`s, so any proofs agree with the ones the `def` uses): consumers
rewrite with this lemma and unify them against whatever witnesses their own factor squares carry,
instead of unfolding the definition. -/
theorem normPadicCofinalEquiv_apply {B : Type*} [AddCommGroup B] [Module.Finite ℤ B]
    {Λ : Type*} (B_ : Λ → AddSubgroup B)
    (hfin : ∀ l, Finite (B ⧸ B_ l))
    (hdir : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m)
    (hcof : ∀ N : ℕ, ∃ l, B_ l ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ N)))
    [∀ l, Finite (B ⧸ B_ l)] (hdir' : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m)
    (hdirK : ∀ l m, ∃ n, kerPrimary B_ p n ≤ kerPrimary B_ p l ∧
      kerPrimary B_ p n ≤ kerPrimary B_ p m)
    (hdirQ : ∀ a b : ℕ, ∃ n, AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n))
        ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ a)) ∧
      AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n))
        ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ b)))
    (hCD : ∀ l, ∃ n : ℕ, AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)) ≤ kerPrimary B_ p l)
    (hDC : ∀ N : ℕ, ∃ l, kerPrimary B_ p l ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ N)))
    (x : ↥(invLimPrimary B_ p)) :
    normPadicCofinalEquiv p B_ hfin hdir hcof x
      = (tensorPadic_equiv_invLim_padic' p).symm
          (invLimEquivOfCofinal (kerPrimary B_ p)
            (fun n : ℕ => AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ n)))
            hdirK hdirQ hCD hDC (invLimPrimary_equiv_invLim_ker B_ p hdir' x)) :=
  rfl

/-- Nonempty corollary of the canonical `normPadicCofinalEquiv`, kept as a drop-in
for existing consumers. -/
theorem norm_padic_cofinal {B : Type*} [AddCommGroup B] [Module.Finite ℤ B]
    {Λ : Type*} (B_ : Λ → AddSubgroup B)
    (hfin : ∀ l, Finite (B ⧸ B_ l))
    (hdir : ∀ l m, ∃ n, B_ n ≤ B_ l ∧ B_ n ≤ B_ m)
    (hcof : ∀ N : ℕ, ∃ l, B_ l ≤ AddMonoidHom.range ((smulAddHom ℤ B) ((p : ℤ) ^ N))) :
    Nonempty (↥(invLimPrimary B_ p) ≃+ TensorProduct ℤ B ℤ_[p]) :=
  ⟨normPadicCofinalEquiv (p := p) B_ hfin hdir hcof⟩

end ContinuousCohomology
