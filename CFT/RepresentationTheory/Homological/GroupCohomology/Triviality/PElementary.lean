/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Triviality: the `p`-elementary induced criterion

This module states blueprint `\label{triviality:p-elementary}` (skeleton
"Part 4"):

> **Proposition (Triviality criterion for elementary `p`-modules).**
> Let `G` be a finite `p`-group and let `A` be a `p`-primary `G`-module with
> `p·A = 0`. If `Ĥ^q(G, A) = 0` for a single `q ∈ ℤ`, then `A` is an induced
> `G`-module; in particular `A` is cohomologically trivial.

## Statement conventions

* `G` is a finite group and `IsPGroup p G` records that it is a `p`-group.
* The `G`-module `A` is an integral representation `A : Rep ℤ G`, matching the
  blueprint's "`G`-module" (an abelian group with `G`-action). The hypothesis
  `p·A = 0` is `hpA : ∀ a : A.V, (p : ℤ) • a = 0`. Note that `p·A = 0` already
  *implies* `A` is `p`-primary (every element is killed by `p`, hence has
  `p`-power order), so we do not carry a separate `p`-primary hypothesis: doing
  so would only weaken the statement. The docstring records the blueprint's
  phrasing for the reader.
* `Ĥ^q(G, A)` is `tateCohomology A q`; "`= 0` for a single `q`"
  is `∃ q : ℤ, IsZero (tateCohomology A q)`.
* "induced" is `TateCohomology.IsInduced` (`foundations-4`).

## Reuse (see `skeleton.md`)

The proof (deferred to `triviality-3-1`) uses:

* induced modules and their acyclicity, `TateCohomology.IsInduced` /
  `TateCohomology.isZero_tateCohomology_ind` and the `Hom`/`ihom` clauses
  `isInduced_ihom_ind_right` (`foundations-4`, `foundations:ind-acyclic`);
* dimension shifting `TateCohomology.tateShiftUpIso` / `tateShiftDownIso`
  (`foundations-6`, `foundations:dim-shift`) to reduce to `q = 1`;
* the `p`-group nilpotence lemma `foundations:p-nilpotent` (`foundations-13-2`,
  a `p`-primary `G`-module over a finite `p`-group with vanishing `G`-fixed
  points is zero);
* the Tate long exact sequence (`foundations-3` / `foundations-5`,
  `foundations:les`).

The nilpotence lemma `foundations:p-nilpotent` is not yet available as a Lean
declaration (`foundations-13-2` is still open), so the proof cannot be closed in
this run; the statement is scaffolded here and the proof is deferred to
`triviality-3-1`, which depends on `foundations-13-2`.
-/

@[expose] public section

open CategoryTheory Limits

namespace groupCohomology

variable {G : Type} [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/Deflation.lean`).
noncomputable local instance instFintypeOfFinitePElementary (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α


-- The `q = 1` core case `isInduced_of_isPGroup_of_pSMul_eq_zero_one` and the
-- general single-degree criterion `isInduced_of_isPGroup_of_pSMul_eq_zero` are
-- stated and proved at the *end* of this file (section `TrivialityCriterion`),
-- after the embedding `j : A ⟶ V` (`exists_injective_hom_into_induced`,
-- `ConstructJ`) and the `p`-nilpotence hammer they consume have been built.
-- blueprint.tex triviality:p-elementary (Prop. 4.x)

/-!
## `Rep ℤ G` ↔ `PNilpotent` interface glue

The blueprint proof of `triviality:p-elementary` applies the `p`-group
nilpotence lemma `foundations:p-nilpotent`
(`TateCohomology.PNilpotent.subsingleton_fixedPoints_iff`) to submodules and
quotients of a `p·A = 0` representation.  That lemma is phrased for an abelian
group carrying a `DistribMulAction G`, whereas here the modules live in the
category `Rep ℤ G` as objects `M` with underlying module `M.V` and action
`M.ρ`.  The lemmas below package the translation once so that both the kernel
(step 3) and cokernel (step 4) vanishing arguments can reuse it.

Every submodule / quotient `G`-module arising in the proof is again an object
of `Rep ℤ G` (kernels and cokernels are computed in that abelian category), so
it suffices to state the glue for an arbitrary `M : Rep ℤ G`.
-/

section PNilpotentGlue

open TateCohomology.PNilpotent


/-- The `G`-action on the underlying additive group `M.V` of a representation
`M : Rep ℤ G`, given by `g • a = M.ρ g a`.  This is the shape
`TateCohomology.PNilpotent` expects (a `DistribMulAction G` on an
`AddCommGroup`).

It is deliberately *not* registered as an ambient instance: doing so interacts
badly with the `ℤ`-module diamond on `↥M.V` (between the representation's module
`M.hV2` and `AddCommGroup.toIntModule`).  Callers introduce it locally with
`letI` exactly where the `MulAction` API is needed.
-- blueprint.tex triviality:p-elementary / foundations:p-nilpotent -/
@[reducible] def repDistribMulAction (M : Rep ℤ G) : DistribMulAction G M.V where
  smul g a := M.ρ g a
  one_smul a := by change M.ρ 1 a = a; rw [map_one]; rfl
  mul_smul g h a := by
    change M.ρ (g * h) a = M.ρ g (M.ρ h a)
    rw [map_mul]; rfl
  smul_zero g := by change M.ρ g 0 = 0; rw [map_zero]
  smul_add g x y := by change M.ρ g (x + y) = M.ρ g x + M.ρ g y; rw [map_add]

omit [Finite G] in
/-- For the `G`-action `g • a = M.ρ g a` (`repDistribMulAction`), the
`MulAction`-fixed points of `M.V` agree membership-wise with the
representation-theoretic invariants `M.ρ.invariants` (`Aᴳ`).  This records the
identification used to feed the `Rep`-theoretic invariants into `PNilpotent`.

The two `letI`s pin, respectively, the `G`-action and the representation's own
`ℤ`-module `M.hV2` (defeating the `AddCommGroup.toIntModule` diamond).
-- blueprint.tex triviality:p-elementary / foundations:p-nilpotent -/
theorem mem_fixedPoints_iff_mem_invariants (M : Rep ℤ G) (a : M.V) :
    letI := M.hV2
    letI := repDistribMulAction M
    a ∈ MulAction.fixedPoints G M.V ↔ a ∈ M.ρ.invariants := by
  let := M.hV2
  let := repDistribMulAction M
  rw [Representation.mem_invariants, MulAction.mem_fixedPoints]
  rfl

omit [Finite G] in
/-- A representation `M : Rep ℤ G` with `p·M = 0` is `p`-primary on its
underlying group (every element is killed by `p = p^1`).
-- blueprint.tex triviality:p-elementary / foundations:p-nilpotent -/
theorem isPPrimary_of_pSMul_eq_zero {p : ℕ} (M : Rep ℤ G)
    (hpM : ∀ a : M.V, (p : ℤ) • a = 0) : IsPPrimary p M.V := by
  intro a
  refine ⟨1, ?_⟩
  rw [pow_one, ← natCast_zsmul]
  exact hpM a

omit [Finite G] in
/-- The `G`-invariants `Mᴳ` (`M.ρ.invariants`) of a representation are
subsingleton iff its `MulAction`-fixed points (for `repDistribMulAction`) are,
via `mem_fixedPoints_iff_mem_invariants`.  This lets a caller translate a
`Rep`-theoretic invariants-vanishing hypothesis into the `MulAction` form
consumed by `PNilpotent`.
-- blueprint.tex triviality:p-elementary / foundations:p-nilpotent -/
theorem subsingleton_invariants_iff_fixedPoints (M : Rep ℤ G) :
    letI := M.hV2
    letI := repDistribMulAction M
    Subsingleton M.ρ.invariants ↔ Subsingleton (MulAction.fixedPoints G M.V) := by
  let := M.hV2
  let := repDistribMulAction M
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx : (x.1 : M.V) ∈ M.ρ.invariants :=
      (mem_fixedPoints_iff_mem_invariants M x.1).mp x.2
    have hy : (y.1 : M.V) ∈ M.ρ.invariants :=
      (mem_fixedPoints_iff_mem_invariants M y.1).mp y.2
    have := Subsingleton.elim (⟨x.1, hx⟩ : M.ρ.invariants) ⟨y.1, hy⟩
    exact Subtype.ext (congrArg Subtype.val this)
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx : (x.1 : M.V) ∈ MulAction.fixedPoints G M.V :=
      (mem_fixedPoints_iff_mem_invariants M x.1).mpr x.2
    have hy : (y.1 : M.V) ∈ MulAction.fixedPoints G M.V :=
      (mem_fixedPoints_iff_mem_invariants M y.1).mpr y.2
    have := Subsingleton.elim
      (⟨x.1, hx⟩ : MulAction.fixedPoints G M.V) ⟨y.1, hy⟩
    exact Subtype.ext (congrArg Subtype.val this)

/-- **The `p`-nilpotence hammer.**  A `G`-module `M : Rep ℤ G` with `p·M = 0`
over a finite `p`-group `G` whose `G`-invariants `Mᴳ` (`M.ρ.invariants`) vanish
is itself zero.

This is the reusable corollary of `foundations:p-nilpotent` used by
`triviality-3-1-4` for both the kernel (`ker j = 0`) and cokernel
(`coker j = 0`) vanishing steps.  It combines `repDistribMulAction`,
`isPPrimary_of_pSMul_eq_zero`, `subsingleton_invariants_iff_fixedPoints` and
`TateCohomology.PNilpotent.subsingleton_fixedPoints_iff`.
-- blueprint.tex triviality:p-elementary / foundations:p-nilpotent -/
theorem subsingleton_of_isPGroup_of_pSMul_of_subsingleton_invariants
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (M : Rep ℤ G)
    (hpM : ∀ a : M.V, (p : ℤ) • a = 0)
    (hinv : letI := M.hV2; Subsingleton M.ρ.invariants) : Subsingleton M.V := by
  let := M.hV2
  let := repDistribMulAction M
  have hprim : IsPPrimary p M.V := isPPrimary_of_pSMul_eq_zero M hpM
  have hfix : Subsingleton (MulAction.fixedPoints G M.V) :=
    (subsingleton_invariants_iff_fixedPoints M).mp hinv
  exact (subsingleton_fixedPoints_iff hG hprim).mp hfix

end PNilpotentGlue

/-!
## Step 2 setup: the free `𝔽_p[G]`-module `V ⊇ A^G`

Blueprint `triviality:p-elementary`, Step 2 (construction).  For a finite
`p`-group `G` and `A : Rep ℤ G` with `p·A = 0` we build the free
`𝔽_p[G]`-module

  `V = ⊕_{i ∈ basis of A^G} 𝔽_p[G]`,

an induced module into which `A` will be embedded (the embedding `j : A ⟶ V` is
`triviality-3-1-3-2`; the distinguished invariants iso `A^G ≅ V^G` is
`triviality-3-1-3-1-3`).

The direct sum is the categorical coproduct `∐` in `Rep ℤ G`, indexed by an
`𝔽_p = ZMod p`-basis of the invariants `A^G = A.ρ.invariants` (an `𝔽_p`-vector
space since `p·A = 0`).  The stability of `IsInduced` under arbitrary-index
coproducts for finite `G` is `TateCohomology.isInduced_of_coprod`
(`triviality-3-1-3-1-4`).

**Universe note.**  `TateCohomology.isInduced_of_coprod` is stated with the
ring, group and index type in a single universe `u` (`{k G : Type u}`,
`{ι : Type u}`).  With `k = ℤ : Type 0` and `G : Type 0` this forces the index
type — and hence `A.V` — into `Type 0`.  We therefore state the construction for
`A : Rep.{0} ℤ G`, which is faithful: every honest `p`-primary abelian
`G`-module (possibly infinite) lives in `Type 0`.
-/

section ConstructV

open TateCohomology

variable (p : ℕ) [Fact p.Prime]

/-- The regular `𝔽_p[G]`-module `𝔽_p[G]` realised as a `Rep ℤ G`: the module
induced from the trivial `𝔽_p = ZMod p` representation.  For finite `G` the
induced module `ind (trivial 𝔽_p) = (G → 𝔽_p)` is exactly the group algebra
`𝔽_p[G]` as a `G`-module.  Do NOT redefine `ind`. -/
-- blueprint.tex triviality:p-elementary (Step 2, the regular 𝔽_p[G]-module)
-- `@[reducible]` so that `regularFpG p` unfolds to `ind (trivial 𝔽_p)` at
-- `instances` transparency, keeping the `AddCommGroup`/module structures on
-- `(regularFpG p).ρ.invariants` defeq to the `ind`-side ones used by `genFpG`.
@[reducible] noncomputable def regularFpG : Rep ℤ G :=
  TateCohomology.ind (Rep.trivial ℤ G (ZMod p))

omit [Finite G] in
/-- The regular `𝔽_p[G]`-module is induced (it is an `ind`). -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma isInduced_regularFpG : TateCohomology.IsInduced (regularFpG (G := G) p) :=
  TateCohomology.isInduced_ind _

variable (A : Rep.{0} ℤ G)

/-- The `𝔽_p = ZMod p`-module structure on the `G`-invariants `A^G`
(`A.ρ.invariants`) coming from `p·A = 0`.  Since every element of `A.V` is killed
by `p`, so is every element of the submodule `A^G`, and
`AddCommGroup.zmodModule` upgrades the abelian group `A^G` to a `ZMod p`-module.

This is deliberately a plain `def` (not an instance): registering it as an
ambient instance would clash with the ambient `ℤ`-module structure on `↥A.V`
(the `ℤ`-module diamond).  Callers introduce it with `letI` exactly where the
`𝔽_p`-vector-space API is needed, always via *this* term so the instances are
syntactically equal.  Recorded for reuse by `triviality-3-1-3-1-3`. -/
-- blueprint.tex triviality:p-elementary (Step 2, A^G is an 𝔽_p-vector space)
@[reducible] noncomputable def invZmodModule (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    letI := A.hV2
    Module (ZMod p) A.ρ.invariants :=
  letI := A.hV2
  AddCommGroup.zmodModule (n := p) fun x => by
    apply Subtype.ext
    have hc : ((p • x : A.ρ.invariants) : A.V) = p • (x : A.V) := by simp
    rw [ZeroMemClass.coe_zero, hc, ← natCast_zsmul]
    exact hpA _

/-- The index type of the chosen `𝔽_p`-basis of `A^G`.  Since `𝔽_p = ZMod p` is
a field, `A^G` is a vector space and `Basis.ofVectorSpace` provides a basis;
`invIndex` is its index type.  Recorded for reuse by `triviality-3-1-3-1-3`. -/
-- blueprint.tex triviality:p-elementary (Step 2, choose an 𝔽_p-basis of A^G)
noncomputable def invIndex (hpA : ∀ a : A.V, (p : ℤ) • a = 0) : Type :=
  letI := A.hV2
  letI := invZmodModule p A hpA
  Module.Basis.ofVectorSpaceIndex (ZMod p) A.ρ.invariants

/-- The chosen `𝔽_p`-basis of the invariants `A^G`, indexed by `invIndex`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
noncomputable def invBasis (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    letI := A.hV2
    letI := invZmodModule p A hpA
    Module.Basis (invIndex p A hpA) (ZMod p) A.ρ.invariants :=
  letI := A.hV2
  letI := invZmodModule p A hpA
  Module.Basis.ofVectorSpace (ZMod p) A.ρ.invariants

/-- **The free `𝔽_p[G]`-module `V = ⊕_{basis A^G} 𝔽_p[G]`**
(`\label{triviality:p-elementary}`, Step 2).

The categorical coproduct in `Rep ℤ G` of one copy of the regular module
`𝔽_p[G]` for each element of the chosen `𝔽_p`-basis of `A^G`.  This is the free
`𝔽_p[G]`-module of rank `dim_{𝔽_p} A^G`, into which `A` embeds in Step 2. -/
-- blueprint.tex triviality:p-elementary (Step 2, V = ⊕ 𝔽_p[G])
noncomputable def V (hpA : ∀ a : A.V, (p : ℤ) • a = 0) : Rep ℤ G :=
  ∐ fun _ : invIndex p A hpA => regularFpG (G := G) p

-- Transparent wrapper: `V` is literally the coproduct `∐ (fun _ => regularFpG p)` of known objects,
-- so consumers may unfold it at `.implicit` transparency (PORT_STANDARD.md rule 3).
attribute [implicit_reducible] V

/-- `V` is an induced `G`-module: it is a coproduct of copies of the induced
regular module `𝔽_p[G]`, and `IsInduced` is stable under arbitrary-index
coproducts for finite `G` (`TateCohomology.isInduced_of_coprod`). -/
-- blueprint.tex triviality:p-elementary (Step 2, V is induced)
lemma isInduced_V (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    TateCohomology.IsInduced (V p A hpA) := by
  unfold V
  exact TateCohomology.isInduced_of_coprod fun _ => isInduced_regularFpG p

omit [Finite G] in
/-- The trivial `𝔽_p = ZMod p` representation is killed by `p`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma pSMul_trivial_zmod :
    ∀ a : (Rep.trivial ℤ G (ZMod p)).V, (p : ℤ) • a = 0 := by
  intro a
  show (p : ℤ) • a = 0
  rw [zsmul_eq_mul]
  simp [Int.cast_natCast]

omit [Finite G] [Fact (Nat.Prime p)] in
/-- The `ℤ`-scalar `p` annihilates the identity endomorphism of any `Rep ℤ G`
killed by `p`; the categorical form of `hM`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma pSMul_id_zero {M : Rep ℤ G} (hM : ∀ x : M.V, (p : ℤ) • x = 0) :
    (p : ℤ) • 𝟙 M = 0 := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  show ((p : ℤ) • 𝟙 M).hom x = (0 : M ⟶ M).hom x
  simp only [Rep.zsmul_hom, Rep.hom_id, Rep.zero_hom,
    Representation.IntertwiningMap.coe_zsmul, Representation.IntertwiningMap.id_apply,
    Pi.smul_apply, Representation.IntertwiningMap.coe_zero, Pi.zero_apply]
  exact hM x

omit [Finite G] in
/-- `V = ⊕ 𝔽_p[G]` is killed by `p`: each summand `𝔽_p[G]` is, and the
coproduct injections are jointly epi, so `p·𝟙_V = 0` and hence `p·x = 0` for
every `x`. -/
-- blueprint.tex triviality:p-elementary (Step 2, V is 𝔽_p-elementary)
lemma pSMul_V (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    ∀ x : (V p A hpA).V, (p : ℤ) • x = 0 := by
  have hz : (p : ℤ) • 𝟙 (regularFpG (G := G) p) = 0 :=
    pSMul_id_zero p (TateCohomology.pSMul_ind p (pSMul_trivial_zmod p))
  have hid : (p : ℤ) • 𝟙 (V p A hpA) = 0 := by
    change (p : ℤ) • 𝟙 (∐ fun _ : invIndex p A hpA => regularFpG (G := G) p) = 0
    apply Limits.Sigma.hom_ext
    intro i
    rw [Linear.comp_smul, Category.comp_id, Limits.comp_zero,
      ← Category.id_comp (Limits.Sigma.ι
        (fun _ : invIndex p A hpA => regularFpG (G := G) p) i),
      ← Linear.smul_comp, hz, Limits.zero_comp]
  intro x
  have h := congrArg
    (fun f : V p A hpA ⟶ V p A hpA => (Rep.Hom.hom f) x) hid
  simp only [Rep.zsmul_hom, Rep.hom_id,
    Representation.IntertwiningMap.coe_zsmul,
    Representation.IntertwiningMap.id_apply, Pi.smul_apply,
    Rep.zero_hom, Representation.IntertwiningMap.coe_zero, Pi.zero_apply] at h
  exact h

/-- The distinguished **norm** invariant of the regular module
`𝔽_p[G] = ind (trivial 𝔽_p)`: the image under `indNormLift` of the coinvariants
class of `Pi.single 1 1`.  By `indNormLift_mk`/`norm_ind_apply` its underlying
vector is the all-ones function on `G`, and it is `G`-invariant because it lies
in the image of `ρ.norm`.  This is the blueprint's distinguished generator of
the `G`-fixed points `𝔽_p[G]^G` — NOT `Pi.single 1 1`, which is not invariant. -/
-- blueprint.tex triviality:p-elementary (Step 2, norm generator of 𝔽_p[G])
noncomputable def genFpG : (regularFpG (G := G) p).ρ.invariants :=
  letI := Classical.decEq G
  TateCohomology.indNormLift (Rep.trivial ℤ G (ZMod p))
    (Representation.Coinvariants.mk
      (TateCohomology.ind (Rep.trivial ℤ G (ZMod p))).ρ
      (Pi.single (1 : G) (1 : ZMod p)))

-- Transparent wrapper: an application of the known maps `indNormLift` / `Coinvariants.mk` to
-- `Pi.single 1 1`.
attribute [implicit_reducible] genFpG

/-- The distinguished norm invariant of the `i`-th summand `𝔽_p[G]` of
`V = ⊕ 𝔽_p[G]`, pushed into `V^G` through the invariants of the `i`-th
coproduct injection. -/
-- blueprint.tex triviality:p-elementary (Step 2, distinguished generators of V^G)
noncomputable def genV (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (i : invIndex p A hpA) :
    letI := (V p A hpA).hV2
    (V p A hpA).ρ.invariants :=
  ((Rep.invariantsFunctor ℤ G).map
      (Limits.Sigma.ι (fun _ : invIndex p A hpA => regularFpG (G := G) p) i)).hom
    (genFpG p)

-- Transparent wrapper: the image of `genFpG` under the invariants functor applied to a known
-- coproduct injection.
attribute [implicit_reducible] genV

/-- **The distinguished invariants map `dist : A^G → V^G`**
(`\label{triviality:p-elementary}`, Step 2 setup).

The `ℤ`-linear (indeed `𝔽_p`-linear) map on invariants sending each chosen
`𝔽_p`-basis generator `invBasis … i` of `A^G` to the distinguished norm
generator `genV i` of the `i`-th `𝔽_p[G]` summand of `V^G`.  Built by
`Basis.constr` over `𝔽_p = ZMod p` and then restricted to `ℤ`-scalars (a
`ZMod p`-linear map of `ZMod p`-modules is automatically `ℤ`-linear via
`LinearMap.restrictScalars`).  `IsIso dist` is proved in `triviality-3-1-3-1-3-2`. -/
-- blueprint.tex triviality:p-elementary (Step 2, A^G ↪ V^G on generators)
noncomputable def dist (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    (Rep.invariantsFunctor ℤ G).obj A ⟶
      (Rep.invariantsFunctor ℤ G).obj (V p A hpA) :=
  letI := A.hV2
  letI := (V p A hpA).hV2
  letI := invZmodModule p A hpA
  letI := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
  -- `g` is the `𝔽_p`-linear map from `Basis.constr`; it is built *before* the
  -- `ℤ`-module `letI`s so its `ZMod p`-linear coercion is unambiguous.
  let g : A.ρ.invariants →ₗ[ZMod p] (V p A hpA).ρ.invariants :=
    (invBasis p A hpA).constr (ZMod p) (fun i => genV p A hpA i)
  -- Force the ambient `ℤ`-module (`Submodule.module` from `A.hV2`) so it matches
  -- the `ModuleCat` objects `(invariantsFunctor ℤ G).obj _`; a `ZMod p`-linear
  -- map of `ZMod p`-modules is automatically `ℤ`-linear (`map_intCast_smul`).
  letI : Module ℤ A.ρ.invariants := A.ρ.invariants.module
  letI : Module ℤ (V p A hpA).ρ.invariants := (V p A hpA).ρ.invariants.module
  ModuleCat.ofHom
    { toFun := g.toFun
      map_add' := g.map_add'
      map_smul' := fun (n : ℤ) x => by
        simpa using map_intCast_smul g.toAddMonoidHom ℤ ℤ n x }

-- Transparent wrapper: `ModuleCat.ofHom` of the `𝔽_p`-linear map `(invBasis …).constr … genV`
-- repackaged as a `ℤ`-linear map (only the module structure is relabelled, the function is
-- `Basis.constr`'s); `dist_invBasis` is its API lemma.
attribute [implicit_reducible] dist

/-- On the chosen `𝔽_p`-basis of `A^G`, `dist` sends `invBasis … i` to the
distinguished norm generator `genV i` of `V^G`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
@[simp] lemma dist_invBasis (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (i : invIndex p A hpA) :
    (dist p A hpA).hom (invBasis p A hpA i) = genV p A hpA i := by
  let := A.hV2
  let := (V p A hpA).hV2
  let := invZmodModule p A hpA
  let := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
  simp only [dist, ModuleCat.hom_ofHom]
  exact (invBasis p A hpA).constr_basis (ZMod p) (fun i => genV p A hpA i) i

omit [Finite G] in
/-- The regular module `𝔽_p[G] = ind (trivial 𝔽_p)` is killed by `p`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma pSMul_regularFpG :
    ∀ x : (regularFpG (G := G) p).V, (p : ℤ) • x = 0 :=
  TateCohomology.pSMul_ind p (pSMul_trivial_zmod p)

/-- The `𝔽_p = ZMod p`-module structure on the invariants `𝔽_p[G]^G` of the
regular module, coming from `p · 𝔽_p[G] = 0`. -/
-- blueprint.tex triviality:p-elementary (Step 2, 𝔽_p[G]^G is an 𝔽_p-vector space)
@[reducible] noncomputable def invZmodModuleRegularFpG :
    letI := (regularFpG (G := G) p).hV2
    Module (ZMod p) (regularFpG (G := G) p).ρ.invariants :=
  invZmodModule p (regularFpG (G := G) p) (pSMul_regularFpG p)

/-!
### Underlying-module direct-sum decomposition of a coproduct in `Rep k G`

The categorical coproduct `∐ M` in `Rep k G` is transported from
`Action (ModuleCat k) G`, and the forgetful functor `forget₂ (Rep k G)
(ModuleCat k)` preserves colimits (`Rep`'s
`PreservesColimitsOfSize (forget₂ …)`), so the underlying `k`-module of `∐ M`
is the `DirectSum` of the underlying modules of the summands. We record this as
a reusable `k`-linear equivalence `repCoprodVEquiv`, together with its behaviour
on coproduct injections (`repCoprodVEquiv_ι`, `repCoprodVEquiv_symm_lof`) and its
compatibility with the componentwise `G`-action (`repCoprodVEquiv_comm`).

These are stated for a *variable* base ring `k` on purpose: the concrete
specialisation `forget₂ (Rep ℤ G) (ModuleCat ℤ)` fails to elaborate because the
`ConcreteCategory (Rep ℤ G)` `FunLike` instance is `ℤ`-module diamond-ambiguous,
whereas the variable-`k` form elaborates cleanly and specialises to `k = ℤ`
below (`vDirectSumEquiv`).
-/

section RepCoprodUnderlying

open CategoryTheory Limits

variable {k : Type} [CommRing k] {H : Type} [Group H]
variable {ι : Type} [DecidableEq ι] (M : ι → Rep k H)

/-- The `ModuleCat`-level isomorphism between the underlying module of the
coproduct `∐ M` in `Rep k H` and the `DirectSum` of the underlying modules of
the summands, obtained from colimit-preservation of `forget₂ (Rep k H)
(ModuleCat k)` and `ModuleCat.coprodIsoDirectSum`. -/
noncomputable def repCoprodModuleIso :
    (forget₂ (Rep k H) (ModuleCat k)).obj (∐ M) ≅
      ModuleCat.of k (DirectSum ι (fun i => (M i).V)) :=
  PreservesCoproduct.iso (forget₂ (Rep k H) (ModuleCat k)) M ≪≫
    ModuleCat.coprodIsoDirectSum (fun i => (forget₂ (Rep k H) (ModuleCat k)).obj (M i))

-- Transparent wrapper: a composite of two known isomorphisms (`PreservesCoproduct.iso`,
-- `ModuleCat.coprodIsoDirectSum`), i.e. an iso relabel.
attribute [implicit_reducible] repCoprodModuleIso

/-- **Underlying module of a coproduct in `Rep k H` is the direct sum.** A
`k`-linear equivalence `(∐ M).V ≃ₗ[k] ⨁ i, (M i).V`, stated against the `Rep`
module instances (`.hV2`), not `AddCommGroup.toIntModule`. -/
-- blueprint.tex triviality:p-elementary (Step 2, ∐ underlying = ⊕)
noncomputable def repCoprodVEquiv :
    (∐ M).V ≃ₗ[k] DirectSum ι (fun i => (M i).V) :=
  (repCoprodModuleIso M).toLinearEquiv

-- Transparent wrapper: `(repCoprodModuleIso M).toLinearEquiv`, an iso relabel.
attribute [implicit_reducible] repCoprodVEquiv

/-- `repCoprodVEquiv` sends the `i`-th coproduct injection of `m` to the `i`-th
standard `DirectSum` insertion `lof i m`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma repCoprodVEquiv_ι (i : ι) (m : (M i).V) :
    repCoprodVEquiv M ((Sigma.ι M i).hom m)
      = DirectSum.lof k ι (fun i => (M i).V) i m := by
  -- The category-level composite `forget₂.map (Sigma.ι M i) ≫ iso.hom = ofHom (lof i)`.
  have hP : (forget₂ (Rep k H) (ModuleCat k)).map (Sigma.ι M i) ≫
      (PreservesCoproduct.iso (forget₂ (Rep k H) (ModuleCat k)) M).hom
        = Sigma.ι (fun i => (forget₂ (Rep k H) (ModuleCat k)).obj (M i)) i := by
    rw [← ι_comp_sigmaComparison, ← PreservesCoproduct.inv_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hcomp : (forget₂ (Rep k H) (ModuleCat k)).map (Sigma.ι M i) ≫
      (repCoprodModuleIso M).hom
        = ModuleCat.ofHom (DirectSum.lof k ι (fun i => (M i).V) i) := by
    unfold repCoprodModuleIso
    rw [Iso.trans_hom, ← Category.assoc, hP]
    exact ModuleCat.ι_coprodIsoDirectSum_hom _ i
  -- Apply the composite to `m`.
  have happ := congrArg (fun f : _ ⟶ _ => (ModuleCat.Hom.hom f) m) hcomp
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    Rep.forget₂_moduleCat_map] at happ
  change (repCoprodModuleIso M).toLinearEquiv ((Sigma.ι M i).hom m) = _
  rw [CategoryTheory.Iso.toLinearEquiv_apply]
  exact happ

/-- Inverse form of `repCoprodVEquiv_ι`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma repCoprodVEquiv_symm_lof (i : ι) (m : (M i).V) :
    (repCoprodVEquiv M).symm (DirectSum.lof k ι (fun i => (M i).V) i m)
      = (Sigma.ι M i).hom m := by
  rw [LinearEquiv.symm_apply_eq, repCoprodVEquiv_ι]

/-- The equivalence intertwines `(∐ M).ρ g` with the componentwise action
`DirectSum.lmap (fun i => (M i).ρ g)`. -/
-- blueprint.tex triviality:p-elementary (Step 2, G acts componentwise)
lemma repCoprodVEquiv_comm (g : H) (v : (∐ M).V) :
    repCoprodVEquiv M ((∐ M).ρ g v)
      = DirectSum.lmap (fun i => (M i).ρ g) (repCoprodVEquiv M v) := by
  -- Reduce to the direct-sum generators via the inverse equivalence.
  suffices h : (repCoprodVEquiv M).toLinearMap ∘ₗ (Rep.ρ (∐ M) g) ∘ₗ
      (repCoprodVEquiv M).symm.toLinearMap
        = DirectSum.lmap (fun i => (M i).ρ g) by
    have := LinearMap.congr_fun h (repCoprodVEquiv M v)
    simpa using this
  refine DirectSum.linearMap_ext _ fun i => ?_
  ext m
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearEquiv.coe_coe]
  rw [← DirectSum.lof_eq_of k, repCoprodVEquiv_symm_lof,
    ← Rep.hom_comm_apply (Sigma.ι M i) g m, repCoprodVEquiv_ι, DirectSum.lmap_lof]

end RepCoprodUnderlying

/-- **Underlying-module direct-sum decomposition of `V = ∐_i 𝔽_p[G]`.** The
specialisation of `repCoprodVEquiv` to the coproduct defining `V p A hpA`. It is
a `ℤ`-linear equivalence stated against the `Rep` `ℤ`-module instances
(`(V p A hpA).hV2`, `(regularFpG p).hV2`), so it composes with `(V p A hpA).ρ g`
without a module diamond. -/
-- blueprint.tex triviality:p-elementary (Step 2, underlying V = ⊕_i 𝔽_p[G])
noncomputable def vDirectSumEquiv (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    letI := (V p A hpA).hV2
    letI := (regularFpG (G := G) p).hV2
    (V p A hpA).V ≃ₗ[ℤ]
      DirectSum (invIndex p A hpA) (fun _ => (regularFpG (G := G) p).V) :=
  letI := Classical.decEq (invIndex p A hpA)
  repCoprodVEquiv (fun _ : invIndex p A hpA => regularFpG (G := G) p)

omit [Finite G] in
/-- `vDirectSumEquiv` sends the `i`-th coproduct injection of `m` to `lof i m`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma vDirectSumEquiv_ι (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (i : invIndex p A hpA) (m : (regularFpG (G := G) p).V) :
    letI := (V p A hpA).hV2
    letI := (regularFpG (G := G) p).hV2
    letI := Classical.decEq (invIndex p A hpA)
    vDirectSumEquiv p A hpA
        ((Sigma.ι (fun _ : invIndex p A hpA => regularFpG (G := G) p) i).hom m)
      = DirectSum.lof ℤ (invIndex p A hpA)
          (fun _ => (regularFpG (G := G) p).V) i m := by
  let := Classical.decEq (invIndex p A hpA)
  exact repCoprodVEquiv_ι (fun _ : invIndex p A hpA => regularFpG (G := G) p) i m

omit [Finite G] in
/-- Inverse form of `vDirectSumEquiv_ι`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma vDirectSumEquiv_symm_lof (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (i : invIndex p A hpA) (m : (regularFpG (G := G) p).V) :
    letI := (V p A hpA).hV2
    letI := (regularFpG (G := G) p).hV2
    letI := Classical.decEq (invIndex p A hpA)
    (vDirectSumEquiv p A hpA).symm
        (DirectSum.lof ℤ (invIndex p A hpA)
          (fun _ => (regularFpG (G := G) p).V) i m)
      = (Sigma.ι (fun _ : invIndex p A hpA => regularFpG (G := G) p) i).hom m := by
  let := Classical.decEq (invIndex p A hpA)
  exact repCoprodVEquiv_symm_lof (fun _ : invIndex p A hpA => regularFpG (G := G) p) i m

omit [Finite G] in
/-- `G` acts componentwise across `vDirectSumEquiv`. -/
-- blueprint.tex triviality:p-elementary (Step 2, G acts componentwise on V = ⊕)
lemma vDirectSumEquiv_comm (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (g : G) (v : (V p A hpA).V) :
    letI := (V p A hpA).hV2
    letI := (regularFpG (G := G) p).hV2
    letI := Classical.decEq (invIndex p A hpA)
    vDirectSumEquiv p A hpA ((V p A hpA).ρ g v)
      = DirectSum.lmap (fun _ => (regularFpG (G := G) p).ρ g)
          (vDirectSumEquiv p A hpA v) := by
  let := Classical.decEq (invIndex p A hpA)
  exact repCoprodVEquiv_comm (fun _ : invIndex p A hpA => regularFpG (G := G) p) g v

/-- Componentwise inclusion `⨁_i 𝔽_p[G]^G ↪ ⨁_i 𝔽_p[G]` of the summand
invariants into the summand modules. -/
-- blueprint.tex triviality:p-elementary (Step 2)
noncomputable def invCoprodIncl (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    letI := (regularFpG (G := G) p).hV2
    DirectSum (invIndex p A hpA) (fun _ => (regularFpG (G := G) p).ρ.invariants) →ₗ[ℤ]
      DirectSum (invIndex p A hpA) (fun _ => (regularFpG (G := G) p).V) :=
  letI := (regularFpG (G := G) p).hV2
  DirectSum.lmap (fun _ => (regularFpG (G := G) p).ρ.invariants.subtype)

omit [Finite G] in
private lemma invCoprodIncl_apply (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (x : DirectSum (invIndex p A hpA) (fun _ => (regularFpG (G := G) p).ρ.invariants))
    (i : invIndex p A hpA) :
    (invCoprodIncl p A hpA x) i = ((x i : (regularFpG (G := G) p).ρ.invariants) :
      (regularFpG (G := G) p).V) := rfl

omit [Finite G] in
private lemma invCoprodIncl_of (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (i : invIndex p A hpA) (x : (regularFpG (G := G) p).ρ.invariants) :
    letI := Classical.decEq (invIndex p A hpA)
    invCoprodIncl p A hpA
        (DirectSum.of (fun _ => (regularFpG (G := G) p).ρ.invariants) i x)
      = DirectSum.of (fun _ => (regularFpG (G := G) p).V) i
          (x : (regularFpG (G := G) p).V) := by
  classical
  refine DFinsupp.ext fun j => ?_
  rw [invCoprodIncl_apply]
  by_cases h : j = i
  · subst h
    rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h,
      ZeroMemClass.coe_zero]

omit [Finite G] in
lemma invCoprodIncl_injective (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    Function.Injective (invCoprodIncl p A hpA) := by
  let := (regularFpG (G := G) p).hV2
  exact (DirectSum.lmap_injective _).2 fun _ => Submodule.injective_subtype _

omit [Finite G] in
private lemma mem_range_invCoprodIncl (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (y : DirectSum (invIndex p A hpA) (fun _ => (regularFpG (G := G) p).V)) :
    y ∈ LinearMap.range (invCoprodIncl p A hpA) ↔
      ∀ i, y i ∈ (regularFpG (G := G) p).ρ.invariants := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [invCoprodIncl_apply]
    exact (x i).2
  · intro hy
    refine ⟨DFinsupp.mk y.support (fun i => ⟨y i.1, hy i.1⟩), ?_⟩
    refine DFinsupp.ext fun j => ?_
    rw [invCoprodIncl_apply]
    by_cases hj : j ∈ y.support
    · rw [DFinsupp.mk_apply, dite_eq_left hj]
    · rw [DFinsupp.mk_apply, dite_eq_right hj, ZeroMemClass.coe_zero,
        (DFinsupp.notMem_support_iff).1 hj]

omit [Finite G] in
/-- Under `vDirectSumEquiv`, the image of `V^G` is exactly the direct sum of the
summand invariants (`= range invCoprodIncl`): an element of `⨁ 𝔽_p[G]` is fixed
iff each of its components is. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma vCoprod_hrange (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    letI := (V p A hpA).hV2
    letI := (regularFpG (G := G) p).hV2
    Submodule.map (vDirectSumEquiv p A hpA).toLinearMap (V p A hpA).ρ.invariants
      = LinearMap.range (invCoprodIncl p A hpA) := by
  let := (V p A hpA).hV2
  let := (regularFpG (G := G) p).hV2
  refine Submodule.ext fun y => ?_
  rw [mem_range_invCoprodIncl, Submodule.mem_map_equiv]
  constructor
  · intro h i
    rw [Representation.mem_invariants]
    intro g
    have hg := (Representation.mem_invariants _ _).1 h g
    have hy : vDirectSumEquiv p A hpA
        ((V p A hpA).ρ g ((vDirectSumEquiv p A hpA).symm y))
          = vDirectSumEquiv p A hpA ((vDirectSumEquiv p A hpA).symm y) :=
      congrArg _ hg
    rw [vDirectSumEquiv_comm, LinearEquiv.apply_symm_apply] at hy
    have hi := congrArg (fun z => z i) hy
    simpa using hi
  · intro h
    rw [Representation.mem_invariants]
    intro g
    apply (vDirectSumEquiv p A hpA).injective
    rw [vDirectSumEquiv_comm, LinearEquiv.apply_symm_apply]
    refine DFinsupp.ext fun i => ?_
    rw [DirectSum.lmap_apply]
    exact (Representation.mem_invariants _ _).1 (h i) g

/-- The underlying `ℤ`-linear equivalence `V^G ≃ₗ[ℤ] ⨁ i, 𝔽_p[G]^G` obtained by
transporting `V^G` through `vDirectSumEquiv` onto `range invCoprodIncl` and back
along the injection `invCoprodIncl`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
noncomputable def invCoprodEquivAux (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :=
  letI := (V p A hpA).hV2
  letI := (regularFpG (G := G) p).hV2
  letI := (V p A hpA).ρ.invariants.module
  letI := (regularFpG (G := G) p).ρ.invariants.module
  (((vDirectSumEquiv p A hpA).submoduleMap (V p A hpA).ρ.invariants).trans
    ((LinearEquiv.ofEq _ _ (vCoprod_hrange p A hpA)).trans
      (LinearEquiv.ofInjective (invCoprodIncl p A hpA)
        (invCoprodIncl_injective p A hpA)).symm)).toAddEquiv

-- Transparent wrapper (the additive equivalence underlying a composite of three Mathlib
-- linear equivalences `submoduleMap`, `ofEq`, `(ofInjective _ _).symm`): tagged so its
-- characterising lemma below needs no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] invCoprodEquivAux

omit [Finite G] in
private lemma invCoprodIncl_invCoprodEquivAux (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    letI := (V p A hpA).hV2
    letI := (regularFpG (G := G) p).hV2
    letI := (V p A hpA).ρ.invariants.module
    letI := (regularFpG (G := G) p).ρ.invariants.module
    ∀ x, invCoprodIncl p A hpA (invCoprodEquivAux p A hpA x)
        = vDirectSumEquiv p A hpA (x : (V p A hpA).V) := by
  let := (V p A hpA).hV2
  let := (regularFpG (G := G) p).hV2
  let := (V p A hpA).ρ.invariants.module
  let := (regularFpG (G := G) p).ρ.invariants.module
  intro x
  change invCoprodIncl p A hpA
      (((vDirectSumEquiv p A hpA).submoduleMap (V p A hpA).ρ.invariants).trans
        ((LinearEquiv.ofEq _ _ (vCoprod_hrange p A hpA)).trans
          (LinearEquiv.ofInjective (invCoprodIncl p A hpA)
            (invCoprodIncl_injective p A hpA)).symm) x) = _
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.ofInjective_symm_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.submoduleMap_apply]

/-- **Invariants commute with the coproduct `V = ∐_i 𝔽_p[G]`**
(`\label{triviality:p-elementary}`, Step 2).

An invariant element of a coproduct in `Rep ℤ G` — which is the direct sum with
finite support and componentwise `G`-action — is invariant componentwise, so
taking `G`-invariants commutes with arbitrary coproducts.  Concretely this is an
`𝔽_p = ZMod p`-linear equivalence

  `(V p A hpA).ρ.invariants ≃ₗ[ZMod p] ⨁ i, (regularFpG p).ρ.invariants`

compatible with the coproduct injections: it sends the distinguished generator
`genV p A hpA i` to the `i`-th standard summand insertion of `genFpG p`
(`invariantsCoprodEquiv_genV`).

The proof works from the concrete description of `∐` in `Rep ℤ G` (transported
from `Action (ModuleCat ℤ) G`): the forgetful functor `Rep ℤ G ⥤ ModuleCat ℤ`
preserves colimits, so `(V p A hpA).V` is the `DirectSum` of the summand
modules, `G` acts componentwise, and an element is fixed iff each component is
fixed. -/
-- blueprint.tex triviality:p-elementary (Step 2, invariants ∘ coproduct)
noncomputable def invariantsCoprodEquiv (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    letI := (V p A hpA).hV2
    letI := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
    letI := (regularFpG (G := G) p).hV2
    letI := invZmodModule p (regularFpG (G := G) p) (pSMul_regularFpG p)
    letI := Classical.decEq (invIndex p A hpA)
    (V p A hpA).ρ.invariants ≃ₗ[ZMod p]
      DirectSum (invIndex p A hpA) (fun _ => (regularFpG (G := G) p).ρ.invariants) :=
  letI := (V p A hpA).hV2
  letI := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
  letI := (regularFpG (G := G) p).hV2
  letI := invZmodModule p (regularFpG (G := G) p) (pSMul_regularFpG p)
  letI := Classical.decEq (invIndex p A hpA)
  { invCoprodEquivAux p A hpA with
    map_smul' := fun c x => ZMod.map_smul (invCoprodEquivAux p A hpA) c x }

-- Transparent wrapper: the `ZMod p`-linear relabel of the already-built additive/ℤ-linear
-- equivalence `invCoprodEquivAux` (only the `map_smul'` field is added).
attribute [implicit_reducible] invariantsCoprodEquiv

/-- The invariants/coproduct equivalence sends the distinguished norm generator
`genV i` of the `i`-th `𝔽_p[G]` summand of `V^G` to the `i`-th standard summand
insertion of the norm generator `genFpG` of `𝔽_p[G]^G`. -/
-- blueprint.tex triviality:p-elementary (Step 2, compatibility with injections)
lemma invariantsCoprodEquiv_genV (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (i : invIndex p A hpA) :
    letI := (V p A hpA).hV2
    letI := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
    letI := (regularFpG (G := G) p).hV2
    letI := invZmodModule p (regularFpG (G := G) p) (pSMul_regularFpG p)
    letI := Classical.decEq (invIndex p A hpA)
    invariantsCoprodEquiv p A hpA (genV p A hpA i)
      = DirectSum.of (fun _ : invIndex p A hpA =>
          (regularFpG (G := G) p).ρ.invariants) i (genFpG p) := by
  let := (V p A hpA).hV2
  let := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
  let := (regularFpG (G := G) p).hV2
  let := invZmodModule p (regularFpG (G := G) p) (pSMul_regularFpG p)
  let := Classical.decEq (invIndex p A hpA)
  apply invCoprodIncl_injective p A hpA
  have hlhs : (invariantsCoprodEquiv p A hpA (genV p A hpA i))
      = invCoprodEquivAux p A hpA (genV p A hpA i) := rfl
  rw [hlhs, invCoprodIncl_invCoprodEquivAux, invCoprodIncl_of]
  have hval : (genV p A hpA i).val
      = (Limits.Sigma.ι (fun _ : invIndex p A hpA => regularFpG (G := G) p) i).hom
          (genFpG p).val := rfl
  rw [hval, vDirectSumEquiv_ι, DirectSum.lof_eq_of]

/-- The underlying vector of the norm generator `genFpG` of `𝔽_p[G]^G` is the
all-ones function on `G`: at every coordinate `τ` it evaluates to `1`.  This is
`norm_ind_apply` for the trivial `𝔽_p`-action (each `A.ρ g` is the identity), so
the sum `∑_g Pi.single 1 1 (g⁻¹ τ)` collapses to its single nonzero term. -/
-- blueprint.tex triviality:p-elementary (Step 2, norm generator is all-ones)
lemma genFpG_val_apply (τ : G) :
    ((genFpG p : (regularFpG (G := G) p).ρ.invariants) :
      (regularFpG (G := G) p).V) τ = 1 := by
  classical
  change ((TateCohomology.indNormLift (Rep.trivial ℤ G (ZMod p))
      (Representation.Coinvariants.mk _ (Pi.single (1 : G) (1 : ZMod p)))).1) τ = 1
  rw [TateCohomology.indNormLift_mk, TateCohomology.norm_ind_apply,
    Finset.sum_eq_single τ]
  · simp [inv_mul_cancel]
  · intro g _ hg
    have hne : g⁻¹ * τ ≠ 1 := fun h => hg (inv_mul_eq_one.1 h)
    simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ τ) h

omit [Finite G] in
/-- Elements of `𝔽_p[G]^G` are constant functions on `G`: since the `𝔽_p`-action
on the values is trivial, `G`-invariance of `y : (ind (trivial 𝔽_p))^G` forces
`y τ = y 1` for every `τ`. -/
-- blueprint.tex triviality:p-elementary (Step 2, invariants of 𝔽_p[G] are constants)
lemma invariants_regularFpG_const
    (y : (regularFpG (G := G) p).ρ.invariants) (τ : G) :
    (y : (regularFpG (G := G) p).V) τ = (y : (regularFpG (G := G) p).V) 1 := by
  have h := congrFun ((Representation.mem_invariants _ _).1 y.2 τ) τ
  -- BUMP (A.1): `rw [ind_ρ_apply, …] at h` fails (`function expected`: the `ind` carrier is a
  -- function type only after a `default` unfolding). `ind_ρ_apply` and `trivial_ρ_apply` are
  -- `rfl`, so `h : y (τ⁻¹ * τ) = y τ` definitionally; finish by `congrArg`.
  exact h.symm.trans
    (congrArg (fun z : G => (y : (regularFpG (G := G) p).V) z) (inv_mul_cancel τ))

/-- The `𝔽_p = ZMod p`-module structure on the invariants `(𝔽_p[G])^G` coming from
`p·𝔽_p[G] = 0`.  For the *concrete* module `regularFpG p` this is registered as an
instance (there is no free `G`-module variable to create the `ℤ`-module diamond
of `invZmodModule`), so the `𝔽_p`-basis API applies to `(regularFpG p).ρ.invariants`
directly. -/
-- blueprint.tex triviality:p-elementary (Step 2, (𝔽_p[G])^G is an 𝔽_p-vector space)
noncomputable instance instZModModuleRegularFpGInv :
    Module (ZMod p) (regularFpG (G := G) p).ρ.invariants :=
  invZmodModule p (regularFpG (G := G) p)
    (TateCohomology.pSMul_ind p (pSMul_trivial_zmod p))

/-- **Triviality — `(𝔽_p[G])^G` is the `𝔽_p`-line spanned by `genFpG`.**
A singleton `𝔽_p = ZMod p`-basis of the `G`-fixed points of the regular module
`regularFpG p = ind (trivial 𝔽_p)`, whose unique basis vector (at `()`) is the
norm generator `genFpG p`.  This realises blueprint step 2's statement that the
norm element spans the one-dimensional fixed points `𝔽_p[G]^G`.

The basis is transported from `Module.Basis.singleton` along the `𝔽_p`-linear
equivalence `(𝔽_p[G])^G ≃ 𝔽_p` given by evaluation at `1 ∈ G`, which is a
bijection because invariants are constant functions (`invariants_regularFpG_const`)
and the additive image of `1 = genFpG 1` is all of `𝔽_p`. -/
-- blueprint.tex triviality:p-elementary (Step 2, (𝔽_p[G])^G = 𝔽_p·genFpG)
noncomputable def basisRegularFpGInv :
    Module.Basis Unit (ZMod p) (regularFpG (G := G) p).ρ.invariants :=
  -- Evaluation at `1 ∈ G`, as an additive homomorphism `(𝔽_p[G])^G → 𝔽_p`.
  let ev : (regularFpG (G := G) p).ρ.invariants →+ ZMod p :=
    { toFun := fun y => (y : (regularFpG (G := G) p).V) 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hev : Function.Bijective ev := by
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · apply Subtype.ext
      funext τ
      rw [invariants_regularFpG_const p a τ, invariants_regularFpG_const p b τ]
      exact hab
    · refine ⟨(c.val) • genFpG p, ?_⟩
      rw [map_nsmul, show ev (genFpG p) = 1 from genFpG_val_apply p 1]
      simp [nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id]
  -- A `𝔽_p`-linear map between `𝔽_p`-modules is automatic from the additive one.
  let e : (regularFpG (G := G) p).ρ.invariants ≃ₗ[ZMod p] ZMod p :=
    LinearEquiv.ofBijective (ev.toZModLinearMap p) hev
  (Module.Basis.singleton Unit (ZMod p)).map e.symm

-- Transparent wrapper: `Module.Basis.singleton` transported along a named linear equivalence,
-- with `basisRegularFpGInv_apply` as its intended API lemma.
attribute [implicit_reducible] basisRegularFpGInv

/-- The unique basis vector of `basisRegularFpGInv` is the norm generator
`genFpG p`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
@[simp] lemma basisRegularFpGInv_apply :
    basisRegularFpGInv (G := G) p (default : Unit) = genFpG (G := G) p := by
  simp only [basisRegularFpGInv, Module.Basis.map_apply,
    Module.Basis.singleton_apply]
  rw [LinearEquiv.symm_apply_eq]
  exact (genFpG_val_apply p 1).symm

set_option linter.unusedSimpArgs false in
/-- The value of `DFinsupp.basis` (the basis of a direct sum built from bases of
the summands) at `⟨i, x⟩` is the `i`-th summand insertion of the corresponding
summand basis vector `b i x`.  Auxiliary to `Vbasis`.

(blueprint.tex triviality:p-elementary, Step 2, direct-sum basis of ∐ 𝔽_p[G]) -/
private lemma dfinsuppBasis_apply {ι : Type*} {R : Type*} {M : ι → Type*}
    [Semiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {η : ι → Type*} (b : ∀ i, Module.Basis (η i) R (M i)) [DecidableEq ι]
    (i : ι) (x : η i) :
    (DFinsupp.basis b) ⟨i, x⟩ = DirectSum.of M i (b i x) := by
  classical
  apply (DFinsupp.basis b).repr.injective
  rw [Module.Basis.repr_self]
  ext j
  simp only [DFinsupp.basis, LinearEquiv.trans_apply, DFinsupp.mapRange.linearEquiv_apply,
    sigmaFinsuppLequivDFinsupp_symm_apply, AddEquiv.toEquiv_eq_coe, Equiv.invFun_as_coe,
    AddEquiv.coe_toEquiv_symm, sigmaFinsuppAddEquivDFinsupp_symm_apply,
    sigmaFinsuppEquivDFinsupp_symm_apply, DFinsupp.mapRange_apply]
  rcases j with ⟨j1, j2⟩
  by_cases h : j1 = i
  · subst h
    rw [DirectSum.of_eq_same, Module.Basis.repr_self]
    simp [Finsupp.single_apply, eq_comm]
  · rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero]
    simp [Finsupp.single_apply, Ne.symm h]

/-- **The distinguished `𝔽_p`-basis of `V^G` indexed by `invIndex`**
(`\label{triviality:p-elementary}`, Step 2).

Assembled by combining the singleton basis `basisRegularFpGInv` of each summand
`(𝔽_p[G])^G` (`triviality-3-1-3-1-3-2-1`) into a `DFinsupp.basis` of the direct
sum `⊕_i (𝔽_p[G])^G`, then transporting it across the invariants/coproduct
equivalence `invariantsCoprodEquiv` (`triviality-3-1-3-1-3-2-2`).  Its value at
`i` is the distinguished norm generator `genV i` (`Vbasis_apply`). -/
-- blueprint.tex triviality:p-elementary (Step 2, basis {genV i} of V^G)
noncomputable def Vbasis (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    letI := (V p A hpA).hV2
    letI := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
    Module.Basis (invIndex p A hpA) (ZMod p) (V p A hpA).ρ.invariants :=
  letI := (V p A hpA).hV2
  letI := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
  letI := Classical.decEq (invIndex p A hpA)
  ((DFinsupp.basis (fun _ : invIndex p A hpA => basisRegularFpGInv (G := G) p)).reindex
      (Equiv.sigmaUnique (invIndex p A hpA) _)).map (invariantsCoprodEquiv p A hpA).symm

/-- The distinguished basis `Vbasis` of `V^G` sends `i` to the norm generator
`genV i`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma Vbasis_apply (hpA : ∀ a : A.V, (p : ℤ) • a = 0) (i : invIndex p A hpA) :
    letI := (V p A hpA).hV2
    letI := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
    Vbasis p A hpA i = genV p A hpA i := by
  let := (V p A hpA).hV2
  let := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
  let := Classical.decEq (invIndex p A hpA)
  rw [Vbasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    Equiv.sigmaUnique_symm_apply, dfinsuppBasis_apply, basisRegularFpGInv_apply]
  exact ((LinearEquiv.eq_symm_apply _).2 (invariantsCoprodEquiv_genV p A hpA i)).symm

/-- **`dist : A^G → V^G` is an isomorphism** (`\label{triviality:p-elementary}`,
Step 2).

The distinguished invariants map `dist` sends the chosen `𝔽_p`-basis `invBasis`
of `A^G` bijectively to the basis `{genV i} = Vbasis` of `V^G`, hence its
underlying `𝔽_p`-linear map is a linear equivalence (`invBasis.equiv Vbasis`),
so `dist` is bijective, hence an isomorphism in `ModuleCat ℤ`.  This realises
blueprint step 2's identification `A^G ≅ V^G`. -/
-- blueprint.tex triviality:p-elementary (Step 2, A^G ≅ V^G)
theorem isIso_dist (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    IsIso (dist p A hpA) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let := A.hV2
  let := (V p A hpA).hV2
  let := invZmodModule p A hpA
  let := invZmodModule p (V p A hpA) (pSMul_V p A hpA)
  -- The basis-to-basis linear equivalence sending `invBasis i ↦ Vbasis i = genV i`.
  set e : A.ρ.invariants ≃ₗ[ZMod p] (V p A hpA).ρ.invariants :=
    (invBasis p A hpA).equiv (Vbasis p A hpA) (Equiv.refl (invIndex p A hpA)) with he
  -- `dist.hom` is `𝔽_p`-linear: it is additive and an `ℤ`-linear map between modules whose
  -- `ZMod p`-action comes from the `ℤ`-action commutes with that action (`ZMod.map_smul`).
  -- So it is determined by its values on `invBasis`, which `dist_invBasis` names: no
  -- unfolding of `dist` is needed here.
  let : Module (ZMod p) ↥((Rep.invariantsFunctor ℤ G).obj A) := invZmodModule p A hpA
  let : Module (ZMod p) ↥((Rep.invariantsFunctor ℤ G).obj (V p A hpA)) :=
    invZmodModule p (V p A hpA) (pSMul_V p A hpA)
  let d : A.ρ.invariants →ₗ[ZMod p] (V p A hpA).ρ.invariants :=
    { toFun := ⇑(ConcreteCategory.hom (dist p A hpA))
      map_add' := map_add _
      map_smul' := fun c x => ZMod.map_smul (ConcreteCategory.hom (dist p A hpA)) c x }
  have hd : d = e.toLinearMap := by
    apply (invBasis p A hpA).ext
    intro i
    change (dist p A hpA).hom (invBasis p A hpA i) = _
    rw [dist_invBasis, he, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
      Vbasis_apply]
  -- (Coercions of `ZMod p`-linear maps are ambiguous under the ambient `ℤ`-module `let`s,
  -- so the bijectivity is read off `d.toFun`, which is `dist.hom`'s function by construction.)
  have hbij : Function.Bijective d.toFun := by
    rw [hd]
    exact e.toEquiv.bijective
  exact hbij

end ConstructV

/-!
## The ambient short exact sequence `0 → A^G → A → A/A^G → 0`

Blueprint `triviality:p-elementary`, Step 2 (the ambient SES).  For any
`G`-module `A : Rep ℤ G` the `G`-invariants `A^G = A.ρ.invariants` form a
`G`-stable submodule (fixed pointwise by every `A.ρ g`), hence a
`Subrepresentation` of `A.ρ` on which the `G`-action is trivial.  Realised as an
object `invSubRep A` of `Rep ℤ G` it includes into `A` via the (mono) submodule
inclusion `invInclusion A`, and the quotient `A/A^G` is the cokernel of that
inclusion in the abelian category `Rep ℤ G`.  Packaged as the short complex
`invSES A` with its `ShortComplex.ShortExact` witness, this is the sequence the
Hom-cohomology lift of `triviality-3-1-3-2` is applied to.
-/

section AmbientSES

variable (A : Rep ℤ G)

/-- **The invariants `A^G` as a subobject of `A` in `Rep ℤ G`**
(`\label{triviality:p-elementary}`, Step 2).  It is the invariants module
`(Rep.invariantsFunctor ℤ G).obj A = A^G` equipped with the *trivial* `G`-action
(`Rep.trivialFunctor`).  This is the object underlying the counit of the
invariants adjunction `Rep.invariantsAdjunction ℤ G`, so the inclusion into `A`
(`invInclusion`) is Mathlib's counit — sidestepping the `ℤ`-module diamonds that
otherwise obstruct a hand-built `Rep ℤ G` sub-object. -/
-- blueprint.tex triviality:p-elementary (Step 2, A^G ∈ Rep ℤ G)
noncomputable def invSubRep : Rep ℤ G :=
  (Rep.trivialFunctor ℤ G).obj ((Rep.invariantsFunctor ℤ G).obj A)

-- Transparent wrapper: a functor composite applied to `A`.
attribute [implicit_reducible] invSubRep

/-- **The mono inclusion `A^G ↪ A`** (`\label{triviality:p-elementary}`, Step 2).
The counit of the invariants adjunction `Rep.invariantsAdjunction ℤ G` at `A`;
its underlying map is the submodule inclusion `A.ρ.invariants.subtype`, which is
`G`-equivariant because every element of `A^G` is fixed by `A.ρ g`. -/
-- blueprint.tex triviality:p-elementary (Step 2, A^G ↪ A)
noncomputable def invInclusion : invSubRep A ⟶ A :=
  (Rep.invariantsAdjunction ℤ G).counit.app A

-- Transparent wrapper: the counit of `Rep.invariantsAdjunction` at `A`.
attribute [implicit_reducible] invInclusion

omit [Finite G] in
/-- The underlying map of `invInclusion A` is the submodule inclusion, hence
injective. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma invInclusion_injective : Function.Injective (invInclusion A).hom :=
  Subtype.val_injective

instance mono_invInclusion : Mono (invInclusion A) :=
  (Rep.mono_iff_injective _).2 (invInclusion_injective A)

/-- **The quotient `A/A^G` in `Rep ℤ G`** (`\label{triviality:p-elementary}`,
Step 2): the cokernel of `invInclusion A` in the abelian category `Rep ℤ G`. -/
-- blueprint.tex triviality:p-elementary (Step 2, A/A^G = coker(A^G ↪ A))
noncomputable def quotientByInv : Rep ℤ G := Limits.cokernel (invInclusion A)

-- Transparent wrapper: `Limits.cokernel` of a known map.
attribute [implicit_reducible] quotientByInv

/-- **The ambient short exact sequence `0 → A^G → A → A/A^G → 0`**
(`\label{triviality:p-elementary}`, Step 2), as a `ShortComplex (Rep ℤ G)`:
`A^G --invInclusion--> A --cokernel.π--> A/A^G`. -/
-- blueprint.tex triviality:p-elementary (Step 2, the ambient SES)
noncomputable def invSES : ShortComplex (Rep ℤ G) :=
  ShortComplex.cokernelSequence (invInclusion A)

-- Transparent wrapper: `ShortComplex.cokernelSequence` of a known map.
attribute [implicit_reducible] invSES

omit [Finite G] in
/-- **The ambient SES is short exact** (`\label{triviality:p-elementary}`,
Step 2).  `invInclusion A` is mono, `cokernel.π` is epi, and the complex is
exact at `A` (it is the cokernel sequence of a morphism in an abelian
category). -/
-- blueprint.tex triviality:p-elementary (Step 2, the ambient SES is exact)
lemma invSES_shortExact : (invSES A).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact (invInclusion A)
    mono_f := mono_invInclusion A
    epi_g := by dsimp [invSES]; infer_instance }

end AmbientSES

/-!
## Acyclicity of the Hom-module `B = Hom(A/A^G, V)`

Blueprint `triviality:p-elementary`, Step 2 (acyclicity of the Hom-module).
The module `B = Hom(A/A^G, V)` is used, via the Tate long exact sequence of
`Hom(A/A^G, -)` applied to the ambient SES, to lift the distinguished
invariants map to an actual `G`-map `A → V`.  For that lift the only input
needed is that `Ĥ¹(G, B) = 0`, which follows because `B` is *induced*: `V` is
induced (`isInduced_V`), i.e. `V ≅ ind W`, and the Hom-clause of
`foundations:ind-acyclic` (`isInduced_ihom_ind_right`) says `Hom(-, ind W)` is
induced; transport across `V ≅ ind W` by functoriality of `Rep.ihom` in its
second argument.  Induced modules are Tate-acyclic in every degree
(`isZero_tateCohomology_of_isInduced`).
-/

section HomModuleAcyclic

open TateCohomology

variable (p : ℕ) [Fact p.Prime] (A : Rep.{0} ℤ G)

/-- **The Hom-module `B = Hom(A/A^G, V)` is induced**
(`\label{triviality:p-elementary}`, Step 2).

Since `V = V p A hpA` is induced (`isInduced_V`), write `V ≅ ind W`.  The
Hom-clause of `foundations:ind-acyclic` (`isInduced_ihom_ind_right`) shows
`Hom(A/A^G, ind W)` is induced, and `Rep.ihom (A/A^G)` is a functor, so its
image of `V ≅ ind W` transports inducedness back to `Hom(A/A^G, V)`. -/
-- blueprint.tex triviality:p-elementary (Step 2) / foundations:ind-acyclic
lemma isInduced_ihomQuot (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    TateCohomology.IsInduced
      ((Rep.ihom (quotientByInv A)).obj (V p A hpA)) := by
  obtain ⟨W, ⟨e⟩⟩ := isInduced_V p A hpA
  exact (isInduced_ihom_ind_right (quotientByInv A) W).of_iso
    ((Rep.ihom (quotientByInv A)).mapIso e)

/-- **`Ĥ^n(G, Hom(A/A^G, V)) = 0` in every degree**
(`\label{triviality:p-elementary}`, Step 2): the Hom-module is induced
(`isInduced_ihomQuot`), hence Tate-acyclic
(`isZero_tateCohomology_of_isInduced`). -/
-- blueprint.tex triviality:p-elementary (Step 2) / foundations:ind-acyclic
lemma isZero_tateCohomology_ihomQuot (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (n : ℤ) :
    IsZero (tateCohomology
      ((Rep.ihom (quotientByInv A)).obj (V p A hpA)) n) :=
  TateCohomology.isZero_tateCohomology_of_isInduced
    (isInduced_ihomQuot p A hpA) n

/-- **`Ĥ¹(G, Hom(A/A^G, V)) = 0`** (`\label{triviality:p-elementary}`, Step 2),
the degree-1 case used to lift the distinguished invariants map to a `G`-map
`A → V`. -/
-- blueprint.tex triviality:p-elementary (Step 2) / foundations:ind-acyclic
lemma isZero_tateCohomology_ihomQuot_one (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    IsZero (tateCohomology
      ((Rep.ihom (quotientByInv A)).obj (V p A hpA)) 1) :=
  isZero_tateCohomology_ihomQuot p A hpA 1

end HomModuleAcyclic

/-!
## The cohomological restriction surjection `Hom_G(A,V) ↠ Hom_G(A^G,V)`

Blueprint `triviality:p-elementary`, Step 2 (the cohomological surjection).  This
is the key glue for the lift: applying the left-exact contravariant functor
`Hom(-, V)` to the ambient short exact sequence `0 → A^G → A → A/A^G → 0`
(`invSES A`) produces the reversed short complex
`0 → Hom(A/A^G,V) → Hom(A,V) → Hom(A^G,V) → 0`
(`ihomShortComplex (invSES A) V`), which is again short exact because the ambient
SES is `ℤ`-linearly split (`A` is an `𝔽_p`-vector space).  Taking `G`-invariants
(`Rep.invariantsFunctor`) and using that `H¹(G, Hom(A/A^G,V)) = 0` (the module is
induced, `isZero_tateCohomology_ihomQuot_one`), the invariants of the surjection
`Hom(A,V) ↠ Hom(A^G,V)` remain surjective
(`TateCohomology.invariantsShortExact_of_h1_isZero`).  Transporting across the
identification `Hom_G(M,V) ≅ (invariantsFunctor).obj (Hom(M,V))`
(`TateCohomology.homEquivInvariantsIhom`) and its precomposition naturality gives
the restriction surjection on `G`-homomorphisms.
-/

/-- **`p`-torsion inclusions split** (`\label{triviality:p-elementary}`, Step 2,
"ambient SES is `ℤ`-split").  An injective additive map `f : N ↪ M` between abelian
groups killed by a prime `p` admits an additive retraction `r` (`r ∘ f = id`):
both groups are `ZMod p`-vector spaces, so the injective `ZMod p`-linear map `f`
splits (`LinearMap.exists_leftInverse_of_injective` over the field `ZMod p`), and
the splitting is in particular additive.  Stated for plain type variables (outside
the `Rep.hV2`-boosted section) so the `ZMod p`-`LinearMap` `FunLike`/`Module`
synthesis resolves cleanly; the caller upgrades the additive retraction to a
`ℤ`-linear one over its own `Module ℤ` instance. -/
-- blueprint.tex triviality:p-elementary (Step 2, p-torsion inclusions split)
private lemma exists_pTorsion_addRetraction {p : ℕ} [Fact p.Prime]
    {N M : Type} [AddCommGroup N] [AddCommGroup M]
    [Module (ZMod p) N] [Module (ZMod p) M]
    (f : N →+ M) (hf : Function.Injective f) :
    ∃ r : M →+ N, ∀ x : N, r (f x) = x := by
  let fZ : N →ₗ[ZMod p] M := f.toZModLinearMap p
  have hfZinj : Function.Injective (fZ : N → M) := by
    have hc : (fZ : N → M) = f := AddMonoidHom.coe_toZModLinearMap p f
    rw [hc]; exact hf
  obtain ⟨rZ, hrZ⟩ := fZ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hfZinj)
  refine ⟨rZ.toAddMonoidHom, fun x => ?_⟩
  have h := LinearMap.congr_fun hrZ x
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h
  exact h

section RestrictionSurjection

open TateCohomology

-- ℤ-module diamond: `(-).V` carries both `Rep.hV2` (the `ModuleCat`-carried
-- instance that `.hom.toLinearMap` / `ihomShortComplex_shortExact` consume) and
-- the generic `AddCommGroup.toIntModule`.  Boost `Rep.hV2` so every intermediate
-- `Module ℤ` (including inside `ZMod.map_smul`) lands on it, matching the target
-- retraction type.
-- (The source boosted `Rep.hV2` with a file-level `attribute [local instance 100000]`;
-- PORT_STANDARD.md rule 1 forbids file-level attributes.  Since Mathlib #44219 `Rep.hV2`
-- already outranks `AddCommGroup.toIntModule`, and the declarations that need to pin the
-- instance do so with a local `letI := _.hV2`.)

variable (p : ℕ) [Fact p.Prime] (A : Rep.{0} ℤ G)

/-- **The restriction map `Hom_G(A,V) → Hom_G(A^G,V)`**
(`\label{triviality:p-elementary}`, Step 2): precomposition of a `G`-hom
`f : A ⟶ V` with the inclusion `invInclusion A : A^G ↪ A`. -/
-- blueprint.tex triviality:p-elementary (Step 2, restriction on G-homs)
noncomputable def restrictHom (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    (A ⟶ V p A hpA) → (invSubRep A ⟶ V p A hpA) :=
  fun f => invInclusion A ≫ f

omit [Finite G] [Fact (Nat.Prime p)] in
/-- `A^G = invSubRep A` is killed by `p`: its elements include into `A`
(`invInclusion A`, injective), and `p·A = 0`. -/
-- blueprint.tex triviality:p-elementary (Step 2, A^G is 𝔽_p-elementary)
lemma pSMul_invSubRep (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    ∀ x : (invSubRep A).V, (p : ℤ) • x = 0 := by
  intro x
  apply invInclusion_injective A
  rw [map_zsmul, hpA, map_zero]

-- Long proof (59 lines), Edison's three questions.  (1) Is the length necessary?  Yes: the
-- statement needs two independent inputs — the `ℤ`-linear splitting of the ambient SES (which
-- exists only because `p·A = 0`, so it has to be built here: `ZMod p`-structures on `A.V` and
-- `(invSubRep A).V`, the additive retraction, its upgrade to `ℤ`-linear) and the transport of
-- the resulting epi across `homEquivInvariantsIhom`.  (2) A general lemma to extract, or a
-- construction to fix?  The reusable core of the splitting is already a lemma
-- (`TateCohomology.exists_pTorsion_addRetraction`), and what remains around it is instance
-- plumbing for *these* two carriers, which a general statement would have to re-derive; the
-- cohomological half is one call each to `ihomShortComplex_shortExact`,
-- `invariantsShortExact_of_h1_isZero` and `homEquivInvariantsIhom_naturality`.  Nothing is
-- extracted.  (3) Suboptimal or circular?  No: each step is used once, in one direction.
--
-- The two `BUMP (A.1)` steps below cross the `(invSES A).X₂ ≡ A` and
-- `(ihomShortComplex (invSES A) W).X₂ ≡ (ihom A).obj W` field seams of
-- `TateCohomology.ihomShortComplex` / `ihomPrecomp`; both definitions carry an `api-lemma`
-- verdict (dashboard/definitions/TateCohomology.ihomShortComplex.json, …ihomPrecomp.json:
-- the `@[implicit_reducible]` tag belongs in `CFT/Foundations/IhomShortExact.lean`), so the
-- seam is declared here rather than re-attempted.
set_option backward.isDefEq.respectTransparency false in
/-- **The cohomological restriction surjection**
(`\label{triviality:p-elementary}`, Step 2): the restriction map
`Hom_G(A,V) → Hom_G(A^G,V)` is surjective.  Every `G`-hom `A^G ⟶ V` extends to a
`G`-hom `A ⟶ V`, because `H¹(G, Hom(A/A^G,V)) = 0` forces the invariants of the
restriction `Hom(A,V) ↠ Hom(A^G,V)` to be surjective. -/
-- blueprint.tex triviality:p-elementary (Step 2, restriction surjection)
theorem restrictHom_surjective (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    Function.Surjective (restrictHom p A hpA) := by
  set W := V p A hpA with hW
  set T := ihomShortComplex (invSES A) W with hT
  -- `Hom(-, V)` of the ℤ-split ambient SES is short exact.
  have hSE : T.ShortExact := by
    -- The `ℤ`-linear splitting of `0 → A^G → A → A/A^G → 0`: since `p·A = 0`, `A`
    -- and `A^G` are `𝔽_p = ZMod p`-vector spaces and the inclusion `A^G ↪ A` is an
    -- injective `ZMod p`-linear map, hence split; the splitting is a fortiori
    -- `ℤ`-linear.  We equip `A.V` and `(invSubRep A).V` with their `ZMod p`-module
    -- structures (`AddCommGroup.zmodModule`, from `p·A = 0` / `pSMul_invSubRep`),
    -- reinterpret the inclusion as an injective `ZMod p`-linear map, split it over
    -- the field `ZMod p` (`LinearMap.exists_leftInverse_of_injective`), then downgrade
    -- the retraction to `ℤ` via `LinearMap.restrictScalars ℤ` — which reuses the
    -- ambient `Module ℤ` instance (no `AddCommGroup.toIntModule` diamond).
    have hpAnat : ∀ x : A.V, (p : ℕ) • x = 0 := fun x => by
      have h := hpA x; rwa [natCast_zsmul] at h
    have hpSnat : ∀ x : (invSubRep A).V, (p : ℕ) • x = 0 := fun x => by
      have h := pSMul_invSubRep p A hpA x; rwa [natCast_zsmul] at h
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    -- `A` and `A^G` are `𝔽_p = ZMod p`-vector spaces (both killed by `p`)
    let mA : Module (ZMod p) A.V := AddCommMonoid.zmodModule hpAnat
    let mS : Module (ZMod p) (invSubRep A).V := AddCommMonoid.zmodModule hpSnat
    -- additive retraction `r0 : A →+ A^G` of the inclusion `A^G ↪ A`
    obtain ⟨r0, hr0⟩ := exists_pTorsion_addRetraction (p := p)
      (invInclusion A).hom.toLinearMap.toAddMonoidHom (invInclusion_injective A)
    -- upgrade to a `ℤ`-linear retraction over the ambient (`hV2`) `Module ℤ` instance
    let r : A.V →ₗ[ℤ] (invSubRep A).V :=
      { toFun := r0
        map_add' := r0.map_add
        map_smul' := fun m x => by
          simpa using map_intCast_smul r0 ℤ ℤ m x }
    refine ihomShortComplex_shortExact (invSES_shortExact A) W r ?_
    apply LinearMap.ext; intro x
    -- BUMP (A.1): `LinearMap.comp_apply` misses across the `(invSES A).X₂ ≡ A` seam; the
    -- composite applied to `x` is definitionally `r0 (ι x) = x`.
    exact hr0 x
  -- `H¹(G, Hom(A/A^G, V)) = 0` (the module is induced).
  have hZ : IsZero (groupCohomology T.X₁ 1) :=
    (isZero_tateCohomology_ihomQuot_one p A hpA).of_iso
      (tateCohomologyIsoGroupCohomology _ 1).symm
  -- Taking `G`-invariants keeps the surjection surjective.
  have hInv := invariantsShortExact_of_h1_isZero hSE hZ
  have hEpi : Epi ((Rep.invariantsFunctor ℤ G).map T.g) := hInv.epi_g
  have hsurj : Function.Surjective ⇑((Rep.invariantsFunctor ℤ G).map T.g) :=
    (ModuleCat.epi_iff_surjective _).1 hEpi
  -- Transport surjectivity to `restrictHom` across `homEquivInvariantsIhom`.
  intro g
  obtain ⟨x, hx⟩ := hsurj (homEquivInvariantsIhom (invSubRep A) W g)
  refine ⟨(homEquivInvariantsIhom A W).symm x, ?_⟩
  apply (homEquivInvariantsIhom (invSubRep A) W).injective
  rw [restrictHom]
  rw [homEquivInvariantsIhom_naturality (invInclusion A) W
        ((homEquivInvariantsIhom A W).symm x)]
  -- BUMP (A.1): `rw [Equiv.apply_symm_apply]` cannot abstract `x` across the
  -- `T.X₂ ≡ A.ihom.obj W` seam; apply it as a term under `congrArg`.
  exact (congrArg (fun z => (ConcreteCategory.hom ((Rep.invariantsFunctor ℤ G).map
      ((MonoidalClosed.pre (invInclusion A)).app W))) z)
    ((homEquivInvariantsIhom A W).apply_symm_apply x)).trans hx

end RestrictionSurjection

section ConstructJ

open TateCohomology

-- (The source boosted `Rep.hV2` with a file-level `attribute [local instance 100000]`;
-- PORT_STANDARD.md rule 1 forbids file-level attributes.  Since Mathlib #44219 `Rep.hV2`
-- already outranks `AddCommGroup.toIntModule`, and the declarations that need to pin the
-- instance do so with a local `letI := _.hV2`.)

variable (p : ℕ) [Fact p.Prime] (A : Rep.{0} ℤ G)

/-- **The distinguished invariants map as a `G`-hom `A^G ⟶ V`**
(`\label{triviality:p-elementary}`, Step 2). The adjunction
`trivialFunctor ⊣ invariantsFunctor` (`Rep.invariantsAdjunction`) identifies
`Hom_G(A^G, V)` — where `A^G = invSubRep A` carries the trivial `G`-action — with
`Hom(A^G, V^G)`; `distLift'` is the image of `dist`, with underlying map
`V^G ↪ V` composed with `dist.hom`. -/
-- blueprint.tex triviality:p-elementary (Step 2, dist as a G-hom A^G ⟶ V)
noncomputable def distLift' (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    invSubRep A ⟶ V p A hpA :=
  ((Rep.invariantsAdjunction ℤ G).homEquiv _ _).symm (dist p A hpA)

/-- Underlying-map description of `distLift'`: on `a ∈ A^G` it is `(dist a : V)`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma distLift'_hom_apply (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (a : A.ρ.invariants) :
    (distLift' p A hpA).hom a = ((dist p A hpA).hom a).val := by
  have h := LinearMap.congr_fun
    (Rep.invariantsAdjunction_homEquiv_symm_apply_hom (k := ℤ) (G := G)
      (Y := V p A hpA) (dist p A hpA)) a
  exact h

/-- **The lift `j : A ⟶ V`** (`\label{triviality:p-elementary}`, Step 2).
Applying `restrictHom_surjective` to `distLift'` yields a `G`-map `j : A ⟶ V`
with `invInclusion A ≫ j = distLift'` (`restrictHom_j`); taking `G`-invariants
of `j` recovers `dist` (`distLift_map`). -/
-- blueprint.tex triviality:p-elementary (Step 2, the lift j : A ⟶ V)
noncomputable def j (hpA : ∀ a : A.V, (p : ℤ) • a = 0) : A ⟶ V p A hpA :=
  (restrictHom_surjective p A hpA (distLift' p A hpA)).choose

/-- The lift `j` restricts on `A^G` to `distLift'`. -/
-- blueprint.tex triviality:p-elementary (Step 2)
lemma restrictHom_j (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    invInclusion A ≫ j p A hpA = distLift' p A hpA :=
  (restrictHom_surjective p A hpA (distLift' p A hpA)).choose_spec

/-- **Taking `G`-invariants of the lift `j` recovers `dist`**
(`\label{triviality:p-elementary}`, Step 2) — the parent task's deliverable
equation. Since `invInclusion A ≫ j = distLift'` and `invInclusion A` is the
subtype `A^G ↪ A`, for every `a ∈ A^G` we get `j.hom (a : A) = (dist a : V)`, so
`(invariantsFunctor).map j` (which restricts `j.hom` to `A^G`) sends `a` to
`dist a`. -/
-- blueprint.tex triviality:p-elementary (Step 2, (invariantsFunctor).map j = dist)
theorem distLift_map (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    (Rep.invariantsFunctor ℤ G).map (j p A hpA) = dist p A hpA := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  have hrj := restrictHom_j p A hpA
  have h := congrArg (fun φ : invSubRep A ⟶ V p A hpA => φ.hom a) hrj
  simp only [hom_comp] at h
  rw [distLift'_hom_apply] at h
  change (j p A hpA).hom ((invInclusion A).hom a) = _
  exact h

/-- **The embedding `j : A ⟶ V` is a monomorphism**
(`\label{triviality:p-elementary}`, Step 3).

Work with the categorical kernel `K = ker j` in the abelian category `Rep ℤ G`.
It is killed by `p` (restrict `hpA` along the injective `kernel.ι`), and its
invariants vanish: `(invariantsFunctor).map (kernel.ι) ≫ (invariantsFunctor).map j
= 0`, and `(invariantsFunctor).map j = dist` is an iso (`isIso_dist`), hence a
mono, so `(invariantsFunctor).map (kernel.ι) = 0`; that map is itself mono
(`invariantsFunctor` is a right adjoint, so it preserves monos), whence
`K^G = 0`.  The `p`-nilpotence hammer
`subsingleton_of_isPGroup_of_pSMul_of_subsingleton_invariants` then forces
`Subsingleton K.V`, i.e. `IsZero (kernel j)`, so `j` is mono. -/
-- blueprint.tex triviality:p-elementary (Step 3, j : A ⟶ V injective)
theorem mono_j (hG : IsPGroup p G) (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    Mono (j p A hpA) := by
  -- `(invariantsFunctor).map j` is an iso (it equals `dist`), hence mono.
  have hjiso : IsIso ((Rep.invariantsFunctor ℤ G).map (j p A hpA)) := by
    rw [distLift_map]; exact isIso_dist p A hpA
  -- The categorical kernel `K = ker j` and its inclusion `ι : K ⟶ A`.
  set K := kernel (j p A hpA) with hK
  set ι := kernel.ι (j p A hpA) with hι
  -- `ι` is injective on underlying modules (mono in `Rep`).
  have hι_inj : Function.Injective ι.hom :=
    (Rep.mono_iff_injective ι).1 inferInstance
  -- `p` kills `K` (restrict `hpA` along the injective `ι`).
  have hpK : ∀ x : K.V, (p : ℤ) • x = 0 := by
    intro x
    apply hι_inj
    rw [map_zsmul, hpA, map_zero]
  -- `(invariantsFunctor).map ι = 0`, cancelling the mono `(invariantsFunctor).map j`.
  have hmapι : (Rep.invariantsFunctor ℤ G).map ι = 0 := by
    have hcomp : (Rep.invariantsFunctor ℤ G).map ι ≫
        (Rep.invariantsFunctor ℤ G).map (j p A hpA) = 0 := by
      rw [← Functor.map_comp, hι, kernel.condition, Functor.map_zero]
    rw [← cancel_mono ((Rep.invariantsFunctor ℤ G).map (j p A hpA)), hcomp,
      zero_comp]
  -- `(invariantsFunctor).map ι` is mono (right adjoint preserves monos), so `K^G = 0`.
  have hinvZero : Limits.IsZero ((Rep.invariantsFunctor ℤ G).obj K) :=
    Limits.IsZero.of_mono_eq_zero _ hmapι
  have hinvSub : Subsingleton K.ρ.invariants :=
    ModuleCat.subsingleton_of_isZero hinvZero
  -- The `p`-nilpotence hammer: `Subsingleton K.V`.
  have hKV : Subsingleton K.V :=
    subsingleton_of_isPGroup_of_pSMul_of_subsingleton_invariants hG K hpK hinvSub
  -- `K` is a zero object, so `j` is mono.
  have hKzero : Limits.IsZero K := by
    rw [Limits.IsZero.iff_id_eq_zero]
    ext x
    exact Subsingleton.elim _ _
  exact Preadditive.mono_of_isZero_kernel _ hKzero

/-- **The packaged embedding lemma** (`\label{triviality:p-elementary}`, Step 3),
the interface consumed by `triviality-3-1-4`.

For a finite `p`-group `G` and `A : Rep ℤ G` with `p·A = 0`, there is an induced
module `V` and a monomorphism `j : A ⟶ V` inducing an isomorphism on
`G`-invariants (`A^G ≅ V^G`).  Bundles `V` (`isInduced_V`), `j` (`mono_j`), and
the invariants iso (`isIso_dist` transported along `distLift_map`). -/
-- blueprint.tex triviality:p-elementary (Step 3, embedding lemma)
theorem exists_injective_hom_into_induced (hG : IsPGroup p G)
    (hpA : ∀ a : A.V, (p : ℤ) • a = 0) :
    ∃ (W : Rep ℤ G) (jj : A ⟶ W),
      TateCohomology.IsInduced W ∧ Mono jj ∧
        IsIso ((Rep.invariantsFunctor ℤ G).map jj) :=
  ⟨V p A hpA, j p A hpA, isInduced_V p A hpA, mono_j p A hG hpA, by
    rw [distLift_map]; exact isIso_dist p A hpA⟩

end ConstructJ

/-!
## The triviality criterion (Steps 4 & 1/5)

Blueprint `triviality:p-elementary`, Steps 4 and 1/5.  With the embedding
`j : A ⟶ V` into an induced module `V` (`ConstructJ`, from
`exists_injective_hom_into_induced` / `mono_j` / `isIso_dist`) and the
`p`-nilpotence hammer (`subsingleton_of_isPGroup_of_pSMul_of_subsingleton_invariants`)
in hand, we close the `q = 1` core case and then reduce the general single-degree
criterion to it by dimension shifting.
-/

section TrivialityCriterion

open TateCohomology

-- ℤ-module diamond: match `ConstructJ`, boosting `Rep.hV2` so the underlying-module
-- (`ext` / `IntertwiningMap` `FunLike`) synthesis on kernels/cokernels resolves.
-- (The source boosted `Rep.hV2` with a file-level `attribute [local instance 100000]`;
-- PORT_STANDARD.md rule 1 forbids file-level attributes.  Since Mathlib #44219 `Rep.hV2`
-- already outranks `AddCommGroup.toIntModule`, and the declarations that need to pin the
-- instance do so with a local `letI := _.hV2`.)

omit [Finite G] in
/-- If a morphism of `G`-modules is an isomorphism on invariants, it is an isomorphism on
`H⁰`: `groupCohomology.map … 0` is conjugate to `(invariantsFunctor).map` by the natural
iso `groupCohomology.H0Iso` (`groupCohomology.map_id_comp_H0Iso_hom`).

Extracted from `isInduced_of_isPGroup_of_pSMul_eq_zero_one`, whose `H⁰(j)` step this is. -/
private lemma isIso_groupCohomology_map_zero_of_isIso_invariantsMap {A B : Rep ℤ G} (f : A ⟶ B)
    (hf : IsIso ((Rep.invariantsFunctor ℤ G).map f)) :
    IsIso (groupCohomology.map (MonoidHom.id G) f 0) := by
  have hfac := groupCohomology.map_id_comp_H0Iso_hom f
  have heq : groupCohomology.map (MonoidHom.id G) f 0
      = ((groupCohomology.H0Iso A).hom ≫ (Rep.invariantsFunctor ℤ G).map f)
        ≫ (groupCohomology.H0Iso B).inv :=
    (Iso.eq_comp_inv _).mpr hfac
  have hcomp1 : IsIso ((groupCohomology.H0Iso A).hom ≫ (Rep.invariantsFunctor ℤ G).map f) := by
    have hrfl : (groupCohomology.H0Iso A).hom ≫ (Rep.invariantsFunctor ℤ G).map f
        = ((groupCohomology.H0Iso A) ≪≫
            (@asIso _ _ _ _ ((Rep.invariantsFunctor ℤ G).map f) hf)).hom := rfl
    rw [hrfl]; infer_instance
  rw [heq]; infer_instance

-- Long proof (81 lines), Edison's three questions.  (1) Is the length necessary?  Yes: the
-- blueprint's Step 4 is a chain of eight distinct steps (H¹ = 0 from the Tate hypothesis, `j`
-- mono, `H⁰(j)` iso, the cokernel SES, `H⁰(V) → H⁰(C)` zero, `δ` mono so `H⁰(C) = 0`, `p·C = 0`,
-- the nilpotence hammer), each of which is one API call plus its bookkeeping; none can be
-- merged.  (2) A general lemma to extract, or a construction to fix?  One step was genuinely
-- general and is now extracted above as
-- `isIso_groupCohomology_map_zero_of_isIso_invariantsMap` (H⁰ of a map is an iso when the map
-- on invariants is); the remaining steps are about *this* cokernel sequence, and their general
-- forms are already upstream (`ShortComplex.cokernelSequence_exact`,
-- `groupCohomology.mapShortComplex₃_exact`, `Preadditive.epi_of_isZero_cokernel`).  No
-- construction is at fault: `V`, `j` and `dist` are each used through their API lemmas.
-- (3) Suboptimal or circular?  The strategy is the blueprint's and is not circular: the
-- extracted lemma is proved from `groupCohomology.map_id_comp_H0Iso_hom` alone, not from the
-- theorem it serves.
/-- **Triviality criterion, `q = 1` core case**
(`\label{triviality:p-elementary}`, Steps 2–4).

Let `G` be a finite `p`-group and `A` a `G`-module with `p·A = 0`. If
`Ĥ¹(G, A) = 0` then `A` is an induced `G`-module. This is the load-bearing case
of the criterion.

Proof (blueprint Step 4): the embedding `j : A ⟶ V` into the induced `V`
(`ConstructJ`) is mono (`mono_j`) and induces an isomorphism on `G`-invariants
(`isIso_dist` via `distLift_map`).  Form the cokernel short exact sequence
`0 → A →ʲ V → C → 0`.  On degree-`0` cohomology `H⁰(j)` is an isomorphism (its
translate under `H0Iso` is `invariantsFunctor.map j = dist`,
`map_id_comp_H0Iso_hom`), hence the next map `H⁰(V) → H⁰(C)` is zero; by the long
exact sequence (`foundations:les`, `groupCohomology.mapShortComplex₃_exact`) the connecting map
`δ : H⁰(C) ↪ H¹(A)` is therefore mono, and `H¹(G,A) = 0` (from the Tate
hypothesis via `tateCohomologyIsoGroupCohomology`) forces `H⁰(G,C) = 0`, i.e.
`Cᴳ = 0` (`H0Iso`).  Since `C` is a `p`-torsion quotient of `V` over the
`p`-group `G`, the nilpotence hammer gives `C = 0`, so `j` is epi, hence iso; thus
`A ≅ V` is induced. -/
-- blueprint.tex triviality:p-elementary (Prop. 4.x, Step 4)
theorem isInduced_of_isPGroup_of_pSMul_eq_zero_one
    (p : ℕ) [Fact p.Prime] (hG : IsPGroup p G) (A : Rep ℤ G)
    (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (hq : IsZero (tateCohomology A 1)) :
    TateCohomology.IsInduced A := by
  classical
  -- `H¹(G, A) = 0` (ordinary cohomology), from the Tate hypothesis (degree `1 ≥ 1`).
  have hH1A : IsZero (groupCohomology A 1) :=
    hq.of_iso (tateCohomologyIsoGroupCohomology A 1).symm
  -- The embedding `j : A ⟶ V` into the induced `V`, mono and iso on invariants.
  have hmono : Mono (j p A hpA) := mono_j p A hG hpA
  have hInvIso : IsIso ((Rep.invariantsFunctor ℤ G).map (j p A hpA)) := by
    rw [distLift_map]; exact isIso_dist p A hpA
  -- `H⁰(j)` is an isomorphism, via naturality of `H0Iso`.
  have hj0iso : IsIso (groupCohomology.map (MonoidHom.id G) (j p A hpA) 0) :=
    isIso_groupCohomology_map_zero_of_isIso_invariantsMap (j p A hpA) hInvIso
  -- The cokernel short exact sequence `0 → A → V → C → 0`.
  have hSE : (ShortComplex.cokernelSequence (j p A hpA)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact (j p A hpA)
      mono_f := hmono
      epi_g := inferInstance }
  -- `C = coker j`.
  -- `H⁰(V) → H⁰(C)` is zero: `H⁰(j)` is epi and `H⁰(j) ≫ H⁰(π) = H⁰(j ≫ π) = 0`.
  have hFfiso : IsIso ((groupCohomology.functor ℤ G 0).map
      (ShortComplex.cokernelSequence (j p A hpA)).f) := by
    rw [ShortComplex.cokernelSequence_f]; exact hj0iso
  have hg0 : (groupCohomology.functor ℤ G 0).map
      (ShortComplex.cokernelSequence (j p A hpA)).g = 0 := by
    have hcomp : (groupCohomology.functor ℤ G 0).map
          (ShortComplex.cokernelSequence (j p A hpA)).f ≫
        (groupCohomology.functor ℤ G 0).map
          (ShortComplex.cokernelSequence (j p A hpA)).g = 0 := by
      rw [← Functor.map_comp, (ShortComplex.cokernelSequence (j p A hpA)).zero,
        Functor.map_zero]
    refine (cancel_epi ((groupCohomology.functor ℤ G 0).map
      (ShortComplex.cokernelSequence (j p A hpA)).f)).mp ?_
    rw [comp_zero]; exact hcomp
  -- The connecting map `δ : H⁰(C) ↪ H¹(A)` is mono (exactness at `H⁰(C)`).
  have hexact3 := groupCohomology.mapShortComplex₃_exact hSE (rfl : (0 : ℕ) + 1 = 1)
  have hδmono : Mono (groupCohomology.δ hSE 0 1 rfl) := hexact3.mono_g hg0
  -- Hence `H⁰(C) ↪ H¹(A) = 0`, so `H⁰(G, C) = 0`.
  set C := (ShortComplex.cokernelSequence (j p A hpA)).X₃ with hCdef
  have hH0C : IsZero (groupCohomology C 0) :=
    IsZero.of_mono (groupCohomology.δ hSE 0 1 rfl) hH1A
  -- Translate to `Cᴳ = 0`.
  have hCinvZero : Limits.IsZero ((Rep.invariantsFunctor ℤ G).obj C) :=
    hH0C.of_iso (groupCohomology.H0Iso _).symm
  have hCsub := ModuleCat.subsingleton_of_isZero hCinvZero
  -- `p·C = 0`: `C` is a quotient of `V`, which is killed by `p` (`pSMul_V`).
  have hpC : ∀ x : C.V, (p : ℤ) • x = 0 := by
    intro x
    obtain ⟨v, hv⟩ :=
      (Rep.epi_iff_surjective (ShortComplex.cokernelSequence (j p A hpA)).g).1
        inferInstance x
    rw [← hv, ← map_zsmul]
    rw [ShortComplex.cokernelSequence_g] at hv ⊢
    rw [show (p : ℤ) • v = 0 from pSMul_V p A hpA v, map_zero]
  -- `p`-nilpotence hammer: `C = 0`.
  have hCV : Subsingleton C.V :=
    subsingleton_of_isPGroup_of_pSMul_of_subsingleton_invariants hG C hpC hCsub
  have hCzero : Limits.IsZero C := by
    rw [Limits.IsZero.iff_id_eq_zero]
    ext x
    exact Subsingleton.elim _ _
  -- So `j` is epi, hence iso; `A ≅ V` is induced.
  have hepi : Epi (j p A hpA) :=
    Preadditive.epi_of_isZero_cokernel _
      (show Limits.IsZero (Limits.cokernel (j p A hpA)) from hCzero)
  have hjiso : IsIso (j p A hpA) := isIso_of_mono_of_epi _
  exact (isInduced_V p A hpA).of_iso (asIso (j p A hpA))

/-- **Triviality criterion for elementary `p`-modules**
(`\label{triviality:p-elementary}`).

Let `G` be a finite `p`-group and `A` a `G`-module with `p·A = 0` (hence
`p`-primary). If the Tate cohomology `Ĥ^q(G, A)` vanishes for a *single*
`q ∈ ℤ`, then `A` is an induced `G`-module.

Proof (blueprint Steps 1 & 5): dimension-shift the single vanishing degree `q`
down to `Ĥ¹`. Writing `A' = A_{q-1}` (positive shift if `q ≥ 1`, negative shift
`A₋(1-q)` if `q < 1`), the whole-group shift isomorphism gives
`Ĥ¹(G, A') ≅ Ĥ^q(G, A) = 0`; the shifted module is again killed by `p`
(`pSMul_shiftUpIter` / `pSMul_shiftDownIter`), so the `q = 1` core case makes
`A'` induced, hence Tate-acyclic. Feeding that acyclicity back through the shift
isomorphism at `n = 1` yields `Ĥ¹(G, A) = 0`, and a final application of the
`q = 1` core case to `A` itself shows `A` is induced.

Cohomological triviality of `A` follows immediately, since induced modules have
vanishing Tate cohomology in every degree
(`TateCohomology.isZero_tateCohomology_of_isInduced`). -/
-- blueprint.tex triviality:p-elementary (Prop. 4.x)
theorem isInduced_of_isPGroup_of_pSMul_eq_zero
    (p : ℕ) [Fact p.Prime] (hG : IsPGroup p G) (A : Rep ℤ G)
    (hpA : ∀ a : A.V, (p : ℤ) • a = 0)
    (hq : ∃ q : ℤ, IsZero (tateCohomology A q)) :
    TateCohomology.IsInduced A := by
  obtain ⟨q, hAq⟩ := hq
  by_cases hq1 : q < 1
  · -- Negative shift `A' = shiftDownIter A m` with `m = 1 - q ≥ 1`.
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = 1 - q := ⟨(1 - q).toNat, by omega⟩
    have hz1 : IsZero (tateCohomology (TateCohomology.shiftDownIter A m) 1) := by
      have := hAq.of_iso (TateCohomology.tateShiftDownIso' A q m).symm
      rwa [show q + (m : ℤ) = 1 by omega] at this
    have hind : TateCohomology.IsInduced (TateCohomology.shiftDownIter A m) :=
      isInduced_of_isPGroup_of_pSMul_eq_zero_one p hG _
        (TateCohomology.pSMul_shiftDownIter p hpA m) hz1
    have hA1 : IsZero (tateCohomology A 1) :=
      (TateCohomology.isZero_tateCohomology_of_isInduced hind (1 + (m : ℤ))).of_iso
        (TateCohomology.tateShiftDownIso' A 1 m)
    exact isInduced_of_isPGroup_of_pSMul_eq_zero_one p hG A hpA hA1
  · -- Positive shift `A' = shiftUpIter A m` with `m = q - 1 ≥ 0`.
    have hq1' : 1 ≤ q := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = q - 1 := ⟨(q - 1).toNat, by omega⟩
    -- Forward: `Ĥ¹(G, A') ≅ Ĥ^q(G, A) = 0`.
    have hz1 : IsZero (tateCohomology (TateCohomology.shiftUpIter A m) 1) := by
      have := hAq.of_iso (TateCohomology.tateShiftUpIso' A q m).symm
      rwa [show q - (m : ℤ) = 1 by omega] at this
    -- Core `q = 1` case: `A'` is induced.
    have hind : TateCohomology.IsInduced (TateCohomology.shiftUpIter A m) :=
      isInduced_of_isPGroup_of_pSMul_eq_zero_one p hG _
        (TateCohomology.pSMul_shiftUpIter p hpA m) hz1
    -- Backward: `Ĥ¹(G, A) ≅ Ĥ^{1-m}(G, A') = 0` (all Tate of the induced `A'` vanish).
    have hA1 : IsZero (tateCohomology A 1) :=
      (TateCohomology.isZero_tateCohomology_of_isInduced hind (1 - (m : ℤ))).of_iso
        (TateCohomology.tateShiftUpIso' A 1 m)
    exact isInduced_of_isPGroup_of_pSMul_eq_zero_one p hG A hpA hA1

end TrivialityCriterion

end groupCohomology
