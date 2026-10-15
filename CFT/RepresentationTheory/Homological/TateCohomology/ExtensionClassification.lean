/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Foundations: topological group extensions (definitions layer)

This module provides the **definitions** underlying the extension-classification
remark attached to `foundations:H2` in `blueprint.tex` (the remark following
Prop. 1.8). It carries no bijection proofs — those are deferred to the
`foundations-2-1-2 / -3 / -4` follow-ups. Here we only fix, faithfully, the
objects the remark talks about:

* `TateCohomology.TopologicalGroupExtension` — a topological group extension
  `1 → A → Ĝ → G → 1` with `A` closed and the conjugation action of `Ĝ` on `A`
  matching the prescribed `G`-action carried by `A : Rep k G`.
* `TateCohomology.TopologicalGroupExtension.ContinuousNormalizedSection` — a
  continuous, normalized (`s(1) = 1`) set-theoretic section of `Ĝ → G`.
* `TateCohomology.TopologicalGroupExtension.Equiv` — an equivalence of two
  topological extensions: a `GroupExtension.Equiv` whose underlying `MulEquiv` is
  a homeomorphism.

The **semidirect-product topological model** (the extension representing the zero
class, `SemidirectProduct.toGroupExtension` given the product topology) is
deferred to `foundations-2-1-1-1`: Mathlib's `SemidirectProduct` carries no
topology, so making it into a `TopologicalGroupExtension` requires building a
product-topology `IsTopologicalGroup` instance together with joint-continuity
input for the action `A.ρ`, which is a self-contained build of its own.

## Reuse

Per `foundations-2-1`'s reconnaissance, Mathlib supplies only the *algebraic*
extension skeleton in `Mathlib/GroupTheory/GroupExtension/Defs.lean`
(`GroupExtension`, `GroupExtension.Section`, `GroupExtension.Equiv`,
`GroupExtension.conjAct`, `SemidirectProduct.toGroupExtension`), with **no**
topology and **no** `H²`-classification (the latter is an explicit Mathlib
`TODO`). We therefore *extend* Mathlib's `GroupExtension` with topological data
rather than redefine the algebraic notion.

The abelian coefficient module `A` is taken as `A : Rep k G` — the same object
used throughout Mathlib's low-degree group cohomology — so its underlying additive
group is `A` and its `G`-action is `A.ρ`. Since `Mathlib.GroupExtension` is a
sequence of *multiplicative* groups, the kernel is modelled as
`Multiplicative A` (which is a `CommGroup` and inherits `A`'s topology), and the
prescribed action is compared against `A.ρ` through `Multiplicative.ofAdd`.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- **Topological group extension** inducing the prescribed `G`-action on `A`.
A short exact sequence of topological groups `1 → A → Ĝ → G → 1`, where the
kernel is the (multiplicatively-written) abelian module `A : Rep k G`, together
with the topological data the blueprint remark requires:

* `E = Ĝ` is a topological group;
* the inclusion `A → Ĝ` and the projection `Ĝ → G` are continuous;
* the image of `A` is closed in `Ĝ` (the "`A` closed" condition);
* the conjugation action of `Ĝ` on its normal subgroup `A` agrees with the
  prescribed `G`-action `A.ρ` transported along the projection `Ĝ → G`.

We reuse Mathlib's algebraic `GroupExtension (Multiplicative A) E G` verbatim as
the underlying skeleton (via `extends`) and only add the topological fields. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
structure TopologicalGroupExtension (A : Rep k G) [TopologicalSpace A]
    (E : Type u) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    extends GroupExtension (Multiplicative A) E G where
  /-- The inclusion `A → Ĝ` is continuous. -/
  continuous_inl : Continuous toGroupExtension.inl
  /-- The projection `Ĝ → G` is continuous. -/
  continuous_rightHom : Continuous toGroupExtension.rightHom
  /-- The image of `A` in `Ĝ` is closed. -/
  isClosed_range_inl : IsClosed (Set.range toGroupExtension.inl)
  /-- The inclusion `A → Ĝ` is a topological embedding (`A` carries the subspace
  topology): this is the content of "`A` is a topological subgroup of `Ĝ`" in the
  blueprint remark, strengthening `continuous_inl`. It is what lets one recover the
  `A`-component of a product `ι(a)·s(σ)` continuously. -/
  isInducing_inl : Topology.IsInducing toGroupExtension.inl
  /-- The conjugation action of `Ĝ` on `A` matches the prescribed `G`-action
  `A.ρ` transported along the projection `Ĝ → G`. For abelian `A` this makes the
  action factor through `rightHom`, recovering the `G`-module structure on `A`. -/
  conjAct_compat : ∀ (e : E) (a : A),
    toGroupExtension.conjAct e (Multiplicative.ofAdd a)
      = Multiplicative.ofAdd (A.ρ (toGroupExtension.rightHom e) a)

namespace TopologicalGroupExtension

variable {A : Rep k G} [TopologicalSpace A]
variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- **Continuous normalized section** of a topological extension: a set-theoretic
`GroupExtension.Section` (a right inverse `s : G → Ĝ` of the projection) whose
underlying map is continuous and normalized, i.e. `s(1) = 1`. This is precisely
the data supplied in case (3) of the blueprint remark; the induced normalized
`2`-cocycle is built from it in `foundations-2-1-2`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
structure ContinuousNormalizedSection (S : TopologicalGroupExtension A E)
    extends S.toGroupExtension.Section where
  /-- The section map is continuous. -/
  continuous_toFun : Continuous toSection.toFun
  /-- The section is normalized: `s(1) = 1`. -/
  map_one : toSection.toFun 1 = 1

/-- **Equivalence of topological extensions.** A `GroupExtension.Equiv` between
the underlying algebraic extensions whose underlying `MulEquiv` on the middle
groups is a homeomorphism. These are the equivalence classes among which the
remark's bijection lands. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
structure Equiv (S : TopologicalGroupExtension A E)
    {E' : Type u} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    (S' : TopologicalGroupExtension A E') where
  /-- The underlying equivalence of algebraic group extensions. -/
  toExtEquiv : S.toGroupExtension.Equiv S'.toGroupExtension
  /-- The underlying isomorphism `Ĝ ≃* Ĝ'` is continuous. -/
  continuous_toFun : Continuous toExtEquiv.toMulEquiv
  /-- Its inverse is continuous, so it is a homeomorphism. -/
  continuous_invFun : Continuous toExtEquiv.toMulEquiv.symm

/-! ### The section ↦ 2-cocycle map -/

open groupCohomology

section CocycleOfSection

variable {S : TopologicalGroupExtension A E} (cns : S.ContinuousNormalizedSection)

/-- Abbreviation for the underlying section map `s : G → Ĝ`. -/
@[implicit_reducible]
noncomputable def secFun : G → E := cns.toSection.toFun

/-- `secFun cns` evaluates as the underlying section map of `cns`. -/
theorem secFun_apply (g : G) : secFun cns g = cns.toSection.toFun g := rfl

private theorem secFun_rightHom (g : G) :
    S.toGroupExtension.rightHom (secFun cns g) = g :=
  cns.toSection.rightInverse_rightHom g

/-- The group element `s(σ) s(τ) s(στ)⁻¹`, which lies in the image of `A`. -/
noncomputable def cocycleElt (p : G × G) : E :=
  secFun cns p.1 * secFun cns p.2 * (secFun cns (p.1 * p.2))⁻¹

theorem cocycleElt_mem (p : G × G) :
    cocycleElt cns p ∈ S.toGroupExtension.inl.range := by
  rw [S.toGroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  simp only [cocycleElt, map_mul, map_inv, secFun_rightHom]
  group

/-- The function underlying the `2`-cocycle attached to a continuous normalized
section: `x(σ,τ)` is the unique element of `A` with
`s(σ) s(τ) = ι(x(σ,τ)) s(στ)`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
noncomputable def cocycleFun (p : G × G) : A :=
  Multiplicative.toAdd
    ((MonoidHom.ofInjective S.toGroupExtension.inl_injective).symm
      ⟨cocycleElt cns p, cocycleElt_mem cns p⟩)

/-- Defining property of `cocycleFun`: `ι(x(σ,τ)) = s(σ) s(τ) s(στ)⁻¹`. -/
theorem inl_cocycleFun (p : G × G) :
    S.toGroupExtension.inl (Multiplicative.ofAdd (cocycleFun cns p)) = cocycleElt cns p := by
  simp only [cocycleFun, ofAdd_toAdd]
  exact MonoidHom.apply_ofInjective_symm S.toGroupExtension.inl_injective _

/-- The conjugation compatibility, transported to `inl ∘ ofAdd`: for `e : Ĝ`,
`ι(ρ (rightHom e) a) = e · ι(a) · e⁻¹`. -/
private theorem inl_rho (e : E) (a : A) :
    S.toGroupExtension.inl (Multiplicative.ofAdd (A.ρ (S.toGroupExtension.rightHom e) a))
      = e * S.toGroupExtension.inl (Multiplicative.ofAdd a) * e⁻¹ := by
  rw [← S.conjAct_compat e a, S.toGroupExtension.inl_conjAct_comm]

/-- Version of `inl_rho` for a section value, using `rightHom (s g) = g`. -/
theorem inl_rho_sec (g : G) (a : A) :
    S.toGroupExtension.inl (Multiplicative.ofAdd (A.ρ g a))
      = secFun cns g * S.toGroupExtension.inl (Multiplicative.ofAdd a) * (secFun cns g)⁻¹ := by
  conv_lhs => rw [← secFun_rightHom cns g]
  rw [inl_rho]

/-- The map sending a continuous normalized section to its normalized
`2`-cocycle `x` with `s(σ) s(τ) = ι(x(σ,τ)) s(στ)`; well-definedness (the
cocycle identity) is proved from associativity in `Ĝ`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
noncomputable def cocycleOfSection : cocycles₂ A := by
  refine ⟨cocycleFun cns, (mem_cocycles₂_iff _).2 ?_⟩
  intro g h j
  -- It suffices to prove the equation after applying the injection `inl ∘ ofAdd`.
  apply Multiplicative.ofAdd.injective
  apply S.toGroupExtension.inl_injective
  rw [add_comm (cocycleFun cns (g * h, j))]
  simp only [ofAdd_add, map_mul, inl_cocycleFun]
  rw [inl_rho_sec cns g (cocycleFun cns (h, j)), inl_cocycleFun]
  -- Now a pure identity in `Ĝ`; both sides equal `s g · s h · s j · s(g(hj))⁻¹`.
  simp only [cocycleElt, mul_assoc g h j]
  group

@[simp]
theorem inl_cocycleOfSection (p : G × G) :
    S.toGroupExtension.inl (Multiplicative.ofAdd ((cocycleOfSection cns : G × G → A) p))
      = secFun cns p.1 * secFun cns p.2 * (secFun cns (p.1 * p.2))⁻¹ :=
  inl_cocycleFun cns p

/-- The `2`-cocycle of a normalized section is normalized: `x(1,1) = 0`. -/
theorem cocycleOfSection_one_one :
    (cocycleOfSection cns : G × G → A) (1, 1) = 0 := by
  apply Multiplicative.ofAdd.injective
  apply S.toGroupExtension.inl_injective
  rw [inl_cocycleOfSection cns (1, 1)]
  simp [secFun, cns.map_one]

/-- The `2`-cocycle of a normalized section is left-normalized: `x(1, g) = 0`,
since `s(1) s(g) s(g)⁻¹ = 1`. -/
theorem cocycleOfSection_one_left (g : G) :
    (cocycleOfSection cns : G × G → A) (1, g) = 0 := by
  apply Multiplicative.ofAdd.injective
  apply S.toGroupExtension.inl_injective
  rw [inl_cocycleOfSection cns (1, g)]
  simp only [secFun, cns.map_one, one_mul, mul_inv_cancel, ofAdd_zero, map_one]

/-- **Continuity of the section-2-cocycle.** For a continuous normalized section
`cns`, the underlying function `G × G → A` of `cocycleOfSection cns` is
continuous. The group element `cocycleElt cns p = s(p.1) s(p.2) s(p.1 p.2)⁻¹`
is continuous (the section is continuous and the group operations of `Ĝ` are
continuous), and `A → Ĝ` is a topological embedding (`S.isInducing_inl`), so the
`A`-coordinate `cocycleFun cns = toAdd ∘ inl⁻¹ ∘ cocycleElt` is continuous. This
exposes the analytic content of the private `secFun`/`cocycleElt`/`cocycleFun`
for downstream continuous-cochain arguments (case (3) of the remark). -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
theorem continuous_cocycleOfSection_uncurry [IsTopologicalGroup G] :
    Continuous (fun p : G × G => (cocycleOfSection cns : G × G → A) p) := by
  have hs : Continuous (secFun cns) := cns.continuous_toFun
  have hElt : Continuous (cocycleElt cns) :=
    ((hs.comp continuous_fst).mul (hs.comp continuous_snd)).mul
      ((hs.comp (continuous_fst.mul continuous_snd)).inv)
  -- `g p = ofAdd (cocycleFun p)` is continuous because `inl ∘ g = cocycleElt`
  -- and `inl` is inducing.
  have hg : Continuous (fun p : G × G => Multiplicative.ofAdd (cocycleFun cns p)) := by
    rw [S.isInducing_inl.continuous_iff]
    refine hElt.congr (fun p => ?_)
    exact (inl_cocycleFun cns p).symm
  -- `(cocycleOfSection cns) p = cocycleFun cns p = toAdd (ofAdd (cocycleFun cns p))`.
  exact continuous_toAdd.comp hg

/-! #### The `A`-coordinate of a group element relative to a section

For a continuous normalized section `s` of `Ĝ → G`, every `e : Ĝ` factors
uniquely as `e = ι(a) · s(σ)` with `σ = rightHom e` and `a ∈ A`. The coordinate
`a = aOf e` is `ι⁻¹(e · s(σ)⁻¹)`; it is the building block of the twisting
isomorphism of `foundations:H2`. -/

/-- `e · s(rightHom e)⁻¹` lies in `range inl = ker rightHom`. -/
theorem aOf_mem (e : E) :
    e * (secFun cns (S.toGroupExtension.rightHom e))⁻¹ ∈ S.toGroupExtension.inl.range := by
  rw [S.toGroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    map_mul, map_inv, secFun_rightHom cns, mul_inv_cancel]

/-- The `A`-coordinate of `e : Ĝ` relative to the section: the unique `a : A`
with `e = ι(a) · s(rightHom e)`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
noncomputable def aOf (e : E) : A :=
  Multiplicative.toAdd
    ((MonoidHom.ofInjective S.toGroupExtension.inl_injective).symm
      ⟨e * (secFun cns (S.toGroupExtension.rightHom e))⁻¹, aOf_mem cns e⟩)

/-- Defining property of `aOf`: `ι(aOf e) = e · s(rightHom e)⁻¹`. -/
private theorem inl_aOf (e : E) :
    S.toGroupExtension.inl (Multiplicative.ofAdd (aOf cns e))
      = e * (secFun cns (S.toGroupExtension.rightHom e))⁻¹ := by
  simp only [aOf, ofAdd_toAdd]
  exact MonoidHom.apply_ofInjective_symm S.toGroupExtension.inl_injective _

/-- Reconstruction: `ι(aOf e) · s(rightHom e) = e`. -/
theorem inl_aOf_mul_secFun (e : E) :
    S.toGroupExtension.inl (Multiplicative.ofAdd (aOf cns e))
        * secFun cns (S.toGroupExtension.rightHom e) = e := by
  rw [inl_aOf, inv_mul_cancel_right]

/-- `rightHom` of a reconstructed element `ι(a) · s(g)` is `g`. -/
theorem rightHom_recon (a : A) (g : G) :
    S.toGroupExtension.rightHom
        (S.toGroupExtension.inl (Multiplicative.ofAdd a) * secFun cns g) = g := by
  rw [map_mul, S.toGroupExtension.rightHom_inl, secFun_rightHom cns, one_mul]

/-- `aOf` of a reconstructed element `ι(a) · s(g)` is `a`. -/
theorem aOf_recon (a : A) (g : G) :
    aOf cns (S.toGroupExtension.inl (Multiplicative.ofAdd a) * secFun cns g) = a := by
  apply Multiplicative.ofAdd.injective
  apply S.toGroupExtension.inl_injective
  rw [inl_aOf, rightHom_recon cns a g, mul_inv_cancel_right]

/-- `aOf` of an image element `ι(n)` is just `n` (the section is normalized). -/
theorem aOf_inl (n : Multiplicative A) :
    aOf cns (S.toGroupExtension.inl n) = Multiplicative.toAdd n := by
  apply Multiplicative.ofAdd.injective
  apply S.toGroupExtension.inl_injective
  rw [inl_aOf, S.toGroupExtension.rightHom_inl, ofAdd_toAdd]
  simp only [secFun, cns.map_one, inv_one, mul_one]

/-- **Cocycle-addition law for `aOf`.** The `A`-coordinate of a product is the
twisted sum of coordinates corrected by the section's `2`-cocycle:
`aOf (e·f) = aOf e + ρ(rightHom e)(aOf f) + x(rightHom e, rightHom f)`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
theorem aOf_mul (e f : E) :
    aOf cns (e * f)
      = aOf cns e + A.ρ (S.toGroupExtension.rightHom e) (aOf cns f)
          + (cocycleOfSection cns : G × G → A)
              (S.toGroupExtension.rightHom e, S.toGroupExtension.rightHom f) := by
  apply Multiplicative.ofAdd.injective
  apply S.toGroupExtension.inl_injective
  rw [inl_aOf]
  simp only [ofAdd_add, map_mul]
  rw [inl_aOf cns e, inl_rho_sec cns (S.toGroupExtension.rightHom e) (aOf cns f),
    inl_aOf cns f, inl_cocycleOfSection cns]
  group

/-- **Change-of-section coboundary identity (explicit continuous datum).** For
two continuous normalized sections `cns`, `cns'`, the two section 2-cocycles
differ by the coboundary of the *explicit* datum `t σ = aOf cns (s'(σ))` (where
`s'` is the section map of `cns'`), i.e.
`x'(σ,τ) = t σ + ρσ(t τ) + x(σ,τ) - t(στ)`. This is the same pointwise identity
as in `cohomologyClass_eq`, but with the twisting datum named explicitly as
`aOf cns ∘ s'`, which is continuous by `continuous_aOf` — exactly the continuous
1-cochain the case-(3) continuous invariant divides out. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
theorem cocycleOfSection_change_section (cns' : S.ContinuousNormalizedSection)
    (σ τ : G) :
    (cocycleOfSection cns' : G × G → A) (σ, τ)
      = aOf cns (cns'.toSection.toFun σ)
        + A.ρ σ (aOf cns (cns'.toSection.toFun τ))
        + (cocycleOfSection cns : G × G → A) (σ, τ)
        - aOf cns (cns'.toSection.toFun (σ * τ)) := by
  -- Rephrase with the private section abbreviation `secFun cns' = cns'.toSection.toFun`.
  simp only [← secFun_apply cns']
  -- Expand `aOf` of the product `s'(σ) · s'(τ)` via `aOf_mul` (`rightHom s'(·) = ·`).
  have h1 := aOf_mul cns (secFun cns' σ) (secFun cns' τ)
  rw [secFun_rightHom cns' σ, secFun_rightHom cns' τ] at h1
  -- `s'(σ) · s'(τ) = ι(x'(σ,τ)) · s'(στ)`.
  have hprod : secFun cns' σ * secFun cns' τ
      = S.toGroupExtension.inl
            (Multiplicative.ofAdd ((cocycleOfSection cns' : G × G → A) (σ, τ)))
          * secFun cns' (σ * τ) := by
    rw [inl_cocycleOfSection cns' (σ, τ)]; group
  -- Expand `aOf` of that same element the other way.
  have h2 := aOf_mul cns
      (S.toGroupExtension.inl
        (Multiplicative.ofAdd ((cocycleOfSection cns' : G × G → A) (σ, τ))))
      (secFun cns' (σ * τ))
  rw [S.toGroupExtension.rightHom_inl, secFun_rightHom cns' (σ * τ), aOf_inl,
    toAdd_ofAdd, map_one, Module.End.one_apply, cocycleOfSection_one_left] at h2
  -- Combine: `x'(σ,τ) + aOf cns (s'(στ)) = aOf cns (s'σ) + ρσ (aOf cns (s'τ)) + x(σ,τ)`.
  rw [hprod, h2, add_zero] at h1
  rw [eq_sub_iff_add_eq]
  exact h1

end CocycleOfSection

end TopologicalGroupExtension

/-!
## The semidirect-product topological model (image of the zero class)

The blueprint remark on `foundations:H2` says the zero class of `H²(G, A)`
corresponds to the *semidirect product* `A ⋊ G` (equivalently `A × G` with the
twisted product), given the product topology. We build that model here.

Mathlib's `SemidirectProduct` (`Mathlib/GroupTheory/SemidirectProduct.lean`)
supplies the *algebraic* semidirect product `N ⋊[φ] G` together with
`SemidirectProduct.toGroupExtension` and the canonical splitting
`SemidirectProduct.inr_splitting`, but carries **no** topology. We therefore add
the product topology (induced from `x ↦ (x.left, x.right)`) and prove
`IsTopologicalGroup` under the joint-continuity hypothesis on the action
`fun p : G × A => A.ρ p.1 p.2` demanded by the blueprint (automatically true when
`A` is discrete or `G`/`A` finite — the remark's cases (1),(2)). We do **not**
redefine the algebraic action: `φ` is assembled from `A.ρ` via the standard
`AddEquiv.toMultiplicative` conversion.
-/

open SemidirectProduct in
/-- **Product topology** on an (algebraic) semidirect product `N ⋊[ψ] G` of two
topological groups, induced from the injection `x ↦ (x.left, x.right)` into the
product `N × G`. Mathlib gives `SemidirectProduct` no topology, so we install
this one; it is the topology the blueprint's remark attaches to the model. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
instance semidirectProductTopologicalSpace {N : Type u} [Group N]
    [TopologicalSpace N] {H : Type u} [Group H] [TopologicalSpace H]
    (ψ : H →* MulAut N) : TopologicalSpace (N ⋊[ψ] H) :=
  TopologicalSpace.induced (fun x => (x.left, x.right)) inferInstance

namespace SemidirectProduct

/-- Conjugation of `inl n` by an arbitrary element `e` collapses (for **abelian**
`N`) to `inl (ψ e.right n)`: the inner `inl e.left`-conjugation is trivial and
the `inr e.right`-conjugation reproduces the twist `ψ e.right`. This is the
algebraic content behind `conjAct_compat` for the semidirect model. -/
theorem inl_conj {N : Type u} [CommGroup N] {H : Type u} [Group H]
    {ψ : H →* MulAut N} (e : N ⋊[ψ] H) (n : N) :
    e * SemidirectProduct.inl n * e⁻¹ = SemidirectProduct.inl (ψ e.right n) := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      mul_one]
    simp only [map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]
    rw [mul_comm e.left ((ψ e.right) n), mul_assoc, mul_inv_cancel, mul_one]
  · simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      SemidirectProduct.right_inl]

variable {N : Type u} [Group N] [TopologicalSpace N]
variable {H : Type u} [Group H] [TopologicalSpace H] {ψ : H →* MulAut N}

/-- The injection `x ↦ (x.left, x.right)` into the product is continuous (it is
the defining map of the induced product topology). -/
theorem continuous_leftRight :
    Continuous (fun x : N ⋊[ψ] H => (x.left, x.right)) :=
  continuous_induced_dom

/-- The `left` projection is continuous for the product topology. -/
theorem continuous_left : Continuous (SemidirectProduct.left : N ⋊[ψ] H → N) :=
  continuous_fst.comp continuous_leftRight

/-- The `right` projection is continuous for the product topology. -/
theorem continuous_right : Continuous (SemidirectProduct.right : N ⋊[ψ] H → H) :=
  continuous_snd.comp continuous_leftRight

end SemidirectProduct

namespace TopologicalGroupExtension

section SemidirectModel

-- `T1Space G` (equivalently `{1}` closed) is needed for `A = ker rightHom` to be
-- closed in the model; it holds for the blueprint's profinite/finite `G`.
variable [IsTopologicalGroup G] [T1Space G]
variable (A : Rep k G) [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- The additive automorphism of `A` given by acting through `A.ρ g`; its inverse
is `A.ρ g⁻¹` (as `A.ρ` is a monoid hom into `Module.End`). We do not redefine the
action — this only repackages `A.ρ g` as an `AddEquiv`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
def ρAddEquiv (g : G) : A ≃+ A where
  toFun := A.ρ g
  invFun := A.ρ g⁻¹
  left_inv := fun x => by
    have : A.ρ g⁻¹ (A.ρ g x) = A.ρ (g⁻¹ * g) x := by rw [map_mul]; rfl
    rw [this, inv_mul_cancel, map_one]; rfl
  right_inv := fun x => by
    have : A.ρ g (A.ρ g⁻¹ x) = A.ρ (g * g⁻¹) x := by rw [map_mul]; rfl
    rw [this, mul_inv_cancel, map_one]; rfl
  map_add' := (A.ρ g).map_add

/-- The `G`-action on `A` as a homomorphism into the (multiplicative) automorphism
group of `Multiplicative A`. This is the `φ` fed to `SemidirectProduct`; it is
`A.ρ` transported through `AddEquiv.toMultiplicative`, not a new action. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
def ρMulAut : G →* MulAut (Multiplicative A) where
  toFun g := AddEquiv.toMultiplicative (ρAddEquiv A g)
  map_one' := by
    ext x
    simp only [ρAddEquiv, AddEquiv.toMultiplicative_apply_apply, map_one,
      MulAut.one_apply]
    rfl
  map_mul' g h := by
    ext x
    simp only [ρAddEquiv, AddEquiv.toMultiplicative_apply_apply, map_mul,
      MulAut.mul_apply]
    rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [TopologicalSpace A]
  [IsTopologicalAddGroup A] in
@[simp]
theorem ρMulAut_ofAdd (g : G) (a : A) :
    ρMulAut A g (Multiplicative.ofAdd a) = Multiplicative.ofAdd (A.ρ g a) := rfl

omit [IsTopologicalGroup G] [T1Space G] [IsTopologicalAddGroup A] in
/-- Continuity of the assembled action `(g, x) ↦ ρMulAut A g x` on
`G × Multiplicative A`, given the blueprint's joint-continuity hypothesis on
`A.ρ`. (`Multiplicative A` shares `A`'s topology.) -/
theorem continuous_ρMulAut
    (hcont : Continuous fun p : G × A => A.ρ p.1 p.2) :
    Continuous (fun q : G × Multiplicative A => ρMulAut A q.1 q.2) :=
  continuous_ofAdd.comp
    (hcont.comp (continuous_fst.prodMk
      (continuous_toAdd.comp continuous_snd)))

omit [T1Space G] in
/-- The semidirect product `Multiplicative A ⋊[ρMulAut A] G` with the product
topology is a topological group, provided the action is jointly continuous.
The hypothesis is exactly the blueprint's (holds for `A` discrete or `G`/`A`
finite). -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, cases (1),(2))
theorem semidirectIsTopologicalGroup
    (hcont : Continuous fun p : G × A => A.ρ p.1 p.2) :
    IsTopologicalGroup (Multiplicative A ⋊[ρMulAut A] G) :=
  have hact := continuous_ρMulAut A hcont
  have hmul : Continuous
      (fun p : (Multiplicative A ⋊[ρMulAut A] G) × (Multiplicative A ⋊[ρMulAut A] G)
        => p.1 * p.2) := by
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · simp only [SemidirectProduct.mul_left]
      refine (SemidirectProduct.continuous_left.comp continuous_fst).mul ?_
      exact hact.comp
        ((SemidirectProduct.continuous_right.comp continuous_fst).prodMk
          (SemidirectProduct.continuous_left.comp continuous_snd))
    · simp only [SemidirectProduct.mul_right]
      exact (SemidirectProduct.continuous_right.comp continuous_fst).mul
        (SemidirectProduct.continuous_right.comp continuous_snd)
  have hinv : Continuous (fun x : Multiplicative A ⋊[ρMulAut A] G => x⁻¹) := by
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · simp only [SemidirectProduct.inv_left]
      exact hact.comp
        (SemidirectProduct.continuous_right.inv.prodMk
          SemidirectProduct.continuous_left.inv)
    · simp only [SemidirectProduct.inv_right]
      exact SemidirectProduct.continuous_right.inv
  { toContinuousMul := ⟨hmul⟩, toContinuousInv := ⟨hinv⟩ }

/-- **The semidirect-product topological extension** modelling the zero class of
`H²(G, A)`. Built on `SemidirectProduct.toGroupExtension (ρMulAut A)` (the
algebraic skeleton) with the product topology, packaged as a
`TopologicalGroupExtension A (Multiplicative A ⋊[ρMulAut A] G)`. The
joint-continuity hypothesis on the action is carried exactly. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, zero class)
def semidirect (hcont : Continuous fun p : G × A => A.ρ p.1 p.2) :
    letI := semidirectIsTopologicalGroup A hcont
    TopologicalGroupExtension A (Multiplicative A ⋊[ρMulAut A] G) :=
  letI := semidirectIsTopologicalGroup A hcont
  { toGroupExtension := SemidirectProduct.toGroupExtension (ρMulAut A)
    continuous_inl := by
      change Continuous (SemidirectProduct.inl : Multiplicative A → _)
      refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
      · simp only [SemidirectProduct.left_inl]; exact continuous_id
      · simp only [SemidirectProduct.right_inl]; exact continuous_const
    continuous_rightHom := by
      change Continuous (SemidirectProduct.rightHom : Multiplicative A ⋊[ρMulAut A] G → G)
      simpa [SemidirectProduct.rightHom_eq_right] using SemidirectProduct.continuous_right
    isClosed_range_inl := by
      -- range inl = ker rightHom = preimage of {1} under the continuous rightHom,
      -- but we only need it closed; use that it equals `right ⁻¹' {1}`.
      have hrange : Set.range (SemidirectProduct.toGroupExtension (ρMulAut A)).inl
          = (SemidirectProduct.right : Multiplicative A ⋊[ρMulAut A] G → G) ⁻¹' {1} := by
        ext x
        constructor
        · rintro ⟨n, rfl⟩; simp [SemidirectProduct.toGroupExtension]
        · intro hx
          refine ⟨x.left, ?_⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
          ext
          · simp [SemidirectProduct.toGroupExtension]
          · simp [SemidirectProduct.toGroupExtension, hx]
      rw [hrange]
      exact (isClosed_singleton).preimage SemidirectProduct.continuous_right
    isInducing_inl := by
      change Topology.IsInducing (SemidirectProduct.inl : Multiplicative A → _)
      have hlr : Topology.IsInducing
          (fun x : Multiplicative A ⋊[ρMulAut A] G => (x.left, x.right)) := ⟨rfl⟩
      rw [← hlr.of_comp_iff]
      have hcomp : (fun x : Multiplicative A ⋊[ρMulAut A] G => (x.left, x.right))
            ∘ (SemidirectProduct.inl : Multiplicative A → _)
          = fun n : Multiplicative A => (n, (1 : G)) := by
        funext n
        simp [SemidirectProduct.left_inl, SemidirectProduct.right_inl]
      rw [hcomp]
      exact Topology.isInducing_prod_const.mpr Topology.IsInducing.id
    conjAct_compat := by
      intro e a
      apply (SemidirectProduct.toGroupExtension (ρMulAut A)).inl_injective
      rw [GroupExtension.inl_conjAct_comm]
      change e * SemidirectProduct.inl (Multiplicative.ofAdd a) * e⁻¹
        = SemidirectProduct.inl _
      rw [SemidirectProduct.inl_conj]
      rfl }

/-- The canonical section `inr : G → Ĝ` of the semidirect model is continuous and
normalized, hence a `ContinuousNormalizedSection`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
def semidirectSection (hcont : Continuous fun p : G × A => A.ρ p.1 p.2) :
    letI := semidirectIsTopologicalGroup A hcont
    (semidirect A hcont).ContinuousNormalizedSection :=
  letI := semidirectIsTopologicalGroup A hcont
  { toSection := (SemidirectProduct.inr_splitting (ρMulAut A)).toSection
    continuous_toFun := by
      change Continuous (SemidirectProduct.inr : G → Multiplicative A ⋊[ρMulAut A] G)
      refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
      · simp only [SemidirectProduct.left_inr]; exact continuous_const
      · simp only [SemidirectProduct.right_inr]; exact continuous_id
    map_one := by
      change (SemidirectProduct.inr : G → Multiplicative A ⋊[ρMulAut A] G) 1 = 1
      exact map_one _ }

end SemidirectModel

end TopologicalGroupExtension

/-! ### The 2-cocycle ↦ extension map -/

open groupCohomology

variable {A : Rep k G} [TopologicalSpace A]

/-- A **normalized continuous `2`-cocycle** on `A : Rep k G`: a `2`-cocycle `x`
with `x(1,1) = 0` whose underlying map `G × G → A` is continuous. This is the input
data for reconstructing a topological extension in case (3) of the
`foundations:H2` remark. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
structure NormalizedCocycle (A : Rep k G) [TopologicalSpace A] where
  /-- The underlying `2`-cocycle. -/
  val : cocycles₂ A
  /-- Normalization: `x(1,1) = 0`. -/
  normalized : (val : G × G → A) (1, 1) = 0
  /-- Continuity of the cocycle. -/
  continuous_val : Continuous fun p : G × G => (val : G × G → A) p

namespace NormalizedCocycle

variable (x : NormalizedCocycle A)

theorem cocycle (g h j : G) :
    (x.val : G × G → A) (g * h, j) + (x.val : G × G → A) (g, h) =
      A.ρ g ((x.val : G × G → A) (h, j)) + (x.val : G × G → A) (g, h * j) :=
  (mem_cocycles₂_iff _).1 x.val.2 g h j

theorem map_one_fst (g : G) : (x.val : G × G → A) (1, g) = 0 := by
  rw [cocycles₂_map_one_fst, x.normalized]

theorem map_one_snd (g : G) : (x.val : G × G → A) (g, 1) = 0 := by
  rw [cocycles₂_map_one_snd, x.normalized, map_zero]

/-- The **extension carrier** `A × G` with the twisted group law
`(a,σ)(b,τ) = (x(σ,τ) + a + σ•b, στ)`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
@[ext]
structure Extension (x : NormalizedCocycle A) where
  /-- The `A`-component. -/
  fst : A
  /-- The `G`-component. -/
  snd : G

namespace Extension

instance : Mul x.Extension where
  mul p q := ⟨(x.val : G × G → A) (p.snd, q.snd) + p.fst + A.ρ p.snd q.fst, p.snd * q.snd⟩

instance : One x.Extension where
  one := ⟨0, 1⟩

instance : Inv x.Extension where
  inv p := ⟨A.ρ p.snd⁻¹ (-((x.val : G × G → A) (p.snd, p.snd⁻¹) + p.fst)), p.snd⁻¹⟩

@[simp] theorem mul_fst (p q : x.Extension) :
    (p * q).fst = (x.val : G × G → A) (p.snd, q.snd) + p.fst + A.ρ p.snd q.fst := rfl
@[simp] theorem mul_snd (p q : x.Extension) : (p * q).snd = p.snd * q.snd := rfl
@[simp] theorem one_fst : (1 : x.Extension).fst = 0 := rfl
@[simp] theorem one_snd : (1 : x.Extension).snd = 1 := rfl
@[simp] theorem inv_fst (p : x.Extension) :
    p⁻¹.fst = A.ρ p.snd⁻¹ (-((x.val : G × G → A) (p.snd, p.snd⁻¹) + p.fst)) := rfl
@[simp] theorem inv_snd (p : x.Extension) : p⁻¹.snd = p.snd⁻¹ := rfl

instance : Group x.Extension :=
  Group.ofLeftAxioms
    (fun p q r => by
      ext
      · simp only [mul_fst, mul_snd, map_add, map_mul, Module.End.mul_apply]
        linear_combination (norm := abel) x.cocycle p.snd q.snd r.snd
      · simp only [mul_snd, mul_assoc])
    (fun p => by
      ext
      · simp only [mul_fst, one_fst, one_snd, map_one, x.map_one_fst, Module.End.one_apply,
          zero_add, add_zero]
      · simp only [mul_snd, one_snd, one_mul])
    (fun p => by
      ext
      · simp only [mul_fst, inv_fst, inv_snd, one_fst, map_neg, map_add]
        have hc := x.cocycle p.snd⁻¹ p.snd p.snd⁻¹
        simp only [inv_mul_cancel, mul_inv_cancel, x.map_one_fst, x.map_one_snd,
          zero_add, add_zero] at hc
        linear_combination (norm := abel) hc
      · simp only [mul_snd, inv_snd, one_snd, inv_mul_cancel])

omit [TopologicalSpace G] [TopologicalSpace A] in
/-- The action `A.ρ` is a two-sided involution across `σ, σ⁻¹`. -/
private theorem rho_inv_apply (σ : G) (y : A) : A.ρ σ (A.ρ σ⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

omit [TopologicalSpace G] [TopologicalSpace A] in
private theorem rho_inv_apply' (σ : G) (y : A) : A.ρ σ⁻¹ (A.ρ σ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-! #### Monoid homomorphisms of the extension -/

/-- The inclusion `A ↪ A × G`, `a ↦ (a, 1)`. -/
def inlHom : Multiplicative A →* x.Extension where
  toFun m := ⟨Multiplicative.toAdd m, 1⟩
  map_one' := rfl
  map_mul' m n := by
    ext
    · simp only [mul_fst, x.normalized, map_one, Module.End.one_apply, toAdd_mul, zero_add]
    · simp only [mul_snd, mul_one]

/-- The projection `A × G ↠ G`, `(a, σ) ↦ σ`. -/
def rightHomHom : x.Extension →* G where
  toFun p := p.snd
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem inlHom_apply (m : Multiplicative A) :
    inlHom x m = ⟨Multiplicative.toAdd m, 1⟩ := rfl
@[simp] theorem rightHomHom_apply (p : x.Extension) : rightHomHom x p = p.snd := rfl

theorem inlHom_injective : Function.Injective (inlHom x) := by
  intro m n h
  have : Multiplicative.toAdd m = Multiplicative.toAdd n := congrArg Extension.fst h
  exact Multiplicative.toAdd.injective this

theorem range_inlHom_eq_ker : (inlHom x).range = (rightHomHom x).ker := by
  ext p
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker, rightHomHom_apply, inlHom_apply]
  constructor
  · rintro ⟨m, rfl⟩; rfl
  · intro h
    exact ⟨Multiplicative.ofAdd p.fst, by ext <;> simp [h]⟩

theorem rightHomHom_surjective : Function.Surjective (rightHomHom x) :=
  fun g => ⟨⟨0, g⟩, rfl⟩

/-- The algebraic group extension `1 → A → A × G → G → 1` from a normalized
cocycle. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
def groupExtension : GroupExtension (Multiplicative A) x.Extension G where
  inl := inlHom x
  rightHom := rightHomHom x
  inl_injective := inlHom_injective x
  range_inl_eq_ker_rightHom := range_inlHom_eq_ker x
  rightHom_surjective := rightHomHom_surjective x

/-! #### Topology on the extension -/

section Topology

variable [IsTopologicalGroup G] [IsTopologicalAddGroup A]

/-- Product topology on the extension carrier. -/
instance : TopologicalSpace x.Extension :=
  TopologicalSpace.induced (fun p => (p.fst, p.snd)) inferInstance

omit [IsTopologicalGroup G] [IsTopologicalAddGroup A] in
theorem continuous_toProd : Continuous (fun p : x.Extension => (p.fst, p.snd)) :=
  continuous_induced_dom

omit [IsTopologicalGroup G] [IsTopologicalAddGroup A] in
theorem continuous_projFst : Continuous (Extension.fst : x.Extension → A) :=
  continuous_fst.comp (continuous_toProd x)

omit [IsTopologicalGroup G] [IsTopologicalAddGroup A] in
theorem continuous_projSnd : Continuous (Extension.snd : x.Extension → G) :=
  continuous_snd.comp (continuous_toProd x)

omit [IsTopologicalGroup G] [IsTopologicalAddGroup A] in
theorem continuous_into {X : Type*} [TopologicalSpace X] {f : X → x.Extension}
    (h1 : Continuous fun a => (f a).fst) (h2 : Continuous fun a => (f a).snd) :
    Continuous f :=
  continuous_induced_rng.2 (h1.prodMk h2)

/-- The extension carrier is a topological group, given joint continuity of the
action of `G` on `A`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
theorem isTopologicalGroup (hact : Continuous fun q : G × A => A.ρ q.1 q.2) :
    IsTopologicalGroup x.Extension := by
  have s1 : Continuous fun pq : x.Extension × x.Extension => pq.1.snd :=
    (continuous_projSnd x).comp continuous_fst
  have s2 : Continuous fun pq : x.Extension × x.Extension => pq.2.snd :=
    (continuous_projSnd x).comp continuous_snd
  have f1 : Continuous fun pq : x.Extension × x.Extension => pq.1.fst :=
    (continuous_projFst x).comp continuous_fst
  have f2 : Continuous fun pq : x.Extension × x.Extension => pq.2.fst :=
    (continuous_projFst x).comp continuous_snd
  have cm : ContinuousMul x.Extension := by
    constructor
    apply continuous_into x
    · simp only [mul_fst]
      exact ((x.continuous_val.comp (s1.prodMk s2)).add f1).add (hact.comp (s1.prodMk f2))
    · simp only [mul_snd]
      exact (continuous_mul (M := G)).comp (s1.prodMk s2)
  have ci : ContinuousInv x.Extension := by
    constructor
    apply continuous_into x
    · simp only [inv_fst]
      have psi : Continuous fun p : x.Extension => p.snd⁻¹ :=
        (continuous_inv (G := G)).comp (continuous_projSnd x)
      have inner : Continuous fun p : x.Extension =>
          -((x.val : G × G → A) (p.snd, p.snd⁻¹) + p.fst) :=
        ((x.continuous_val.comp ((continuous_projSnd x).prodMk psi)).add
          (continuous_projFst x)).neg
      exact hact.comp (psi.prodMk inner)
    · simp only [inv_snd]
      exact (continuous_inv (G := G)).comp (continuous_projSnd x)
  exact { toContinuousMul := cm, toContinuousInv := ci }

/-! #### Packaging as a topological group extension -/

/-- **The extension `A × G` attached to a normalized continuous `2`-cocycle**,
as a topological group extension inducing the given `G`-action, provided the
action is jointly continuous (automatic in the blueprint's cases (1),(2)). The
zero cocycle recovers the semidirect product. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
def extensionOfCocycle [T2Space G] (hact : Continuous fun q : G × A => A.ρ q.1 q.2) :
    letI := isTopologicalGroup x hact
    TopologicalGroupExtension A x.Extension :=
  letI := isTopologicalGroup x hact
  { toGroupExtension := groupExtension x
    continuous_inl := continuous_into x continuous_toAdd continuous_const
    continuous_rightHom := continuous_projSnd x
    isClosed_range_inl := by
      have : Set.range (groupExtension x).inl = Extension.snd ⁻¹' ({1} : Set G) := by
        ext p
        simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨m, rfl⟩; rfl
        · intro h
          exact ⟨Multiplicative.ofAdd p.fst, by
            ext <;> simp [groupExtension, inlHom_apply, toAdd_ofAdd, h]⟩
      rw [this]
      exact (isClosed_singleton).preimage (continuous_projSnd x)
    isInducing_inl := by
      change Topology.IsInducing (inlHom x)
      have htp : Topology.IsInducing (fun p : x.Extension => (p.fst, p.snd)) := ⟨rfl⟩
      rw [← htp.of_comp_iff]
      have hcomp : (fun p : x.Extension => (p.fst, p.snd)) ∘ (inlHom x)
          = fun m : Multiplicative A => (Multiplicative.toAdd m, (1 : G)) := by
        funext m; simp [inlHom_apply]
      rw [hcomp]
      have htoAdd : Topology.IsInducing (Multiplicative.toAdd : Multiplicative A → A) :=
        (Homeomorph.mk (Multiplicative.toAdd) continuous_toAdd continuous_ofAdd).isInducing
      exact Topology.isInducing_prod_const.mpr htoAdd
    conjAct_compat := fun e a => by
      refine (groupExtension x).inl_injective ?_
      rw [(groupExtension x).inl_conjAct_comm]
      change e * inlHom x (Multiplicative.ofAdd a) * e⁻¹
          = inlHom x (Multiplicative.ofAdd (A.ρ (rightHomHom x e) a))
      ext
      · simp only [mul_fst, inv_fst, inv_snd, mul_snd, mul_one, inlHom_apply, rightHomHom_apply,
          toAdd_ofAdd, x.map_one_snd, rho_inv_apply]
        abel
      · simp only [mul_snd, inv_snd, mul_one, inlHom_apply, mul_inv_cancel] }

/-- The projection of `extensionOfCocycle x hact` is `(a, σ) ↦ σ`. -/
theorem extensionOfCocycle_rightHom_apply [T2Space G]
    (hact : Continuous fun q : G × A => A.ρ q.1 q.2) (p : x.Extension) :
    letI := isTopologicalGroup x hact
    (extensionOfCocycle x hact).toGroupExtension.rightHom p = p.snd :=
  rfl

/-- The canonical continuous normalized section `σ ↦ (0, σ)` of
`extensionOfCocycle`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
def sectionOfCocycle [T2Space G] (hact : Continuous fun q : G × A => A.ρ q.1 q.2) :
    letI := isTopologicalGroup x hact
    (extensionOfCocycle x hact).ContinuousNormalizedSection :=
  letI := isTopologicalGroup x hact
  { toSection :=
      { toFun := fun σ => ⟨0, σ⟩
        rightInverse_rightHom := fun _ => rfl }
    continuous_toFun := continuous_into x continuous_const continuous_id
    map_one := rfl }

end Topology

end Extension

end NormalizedCocycle

/-!
## The extension-classification bijections (statements)

We now *state* the three-case classification of the `foundations:H2` remark:
`H²(G, A)` classifies the topological extensions `1 → A → Ĝ → G → 1` (with `A`
closed and the indicated continuous section) inducing the given action, the zero
class corresponding to the semidirect product. The two constructions realising
the bijection are the section↦cocycle map `TopologicalGroupExtension.cocycleOfSection`
and the cocycle↦extension map `NormalizedCocycle.Extension.extensionOfCocycle`
from the earlier sections. All proofs are deferred to `foundations-2-1-4`.

Because the middle group `Ĝ` ranges over an entire universe of types, we do not
form a literal quotient type of "all extensions"; instead the bijection of
pointed sets onto equivalence classes is stated by its defining properties:

* a **well-defined invariant** `cohomologyClass` (independent of the chosen
  section, and constant on equivalence classes) — `cohomologyClass_eq`,
  `cohomologyClass_congr`;
* it is a **complete** invariant (equal classes ⟹ equivalent extensions) —
  `nonempty_equiv_of_cohomologyClass_eq`;
* it is **realised** by `extensionOfCocycle` (surjectivity) —
  `cocycleOfSection_sectionOfCocycle`, `cohomologyClass_extensionOfCocycle`,
  `nonempty_equiv_extensionOfCocycle_cocycleOfSection`;
* it is **pointed**: the semidirect model has class `0` —
  `cohomologyClass_semidirect`.

In cases (1) `G` finite and (2) `A` finite the continuous normalized section
exists automatically (`nonempty_continuousNormalizedSection_of_finite_group`,
`nonempty_continuousNormalizedSection_of_finite_kernel`), so the section-as-data
hypothesis of case (3) may be dropped.
-/

namespace TopologicalGroupExtension

open groupCohomology

variable {A : Rep k G} [TopologicalSpace A]
variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- **The cohomology class of a topological extension** with a chosen continuous
normalized section: the class in `H²(G, A)` of the normalized `2`-cocycle
`cocycleOfSection cns`. This is the classifying map of the remark. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
noncomputable def cohomologyClass {S : TopologicalGroupExtension A E}
    (cns : S.ContinuousNormalizedSection) : H2 A :=
  H2π A (cocycleOfSection cns)

/-- **Independence of the section.** Changing the continuous normalized section
changes `cocycleOfSection` by a coboundary, so `cohomologyClass` depends only on
the extension. (Blueprint: "a change of `s` changing `x` by a coboundary".) -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
theorem cohomologyClass_eq {S : TopologicalGroupExtension A E}
    (cns cns' : S.ContinuousNormalizedSection) :
    cohomologyClass cns = cohomologyClass cns' := by
  -- The two sections differ by a map `t : G → A` with `s'(σ) = ι(t σ) · s(σ)`,
  -- and the induced cocycles differ by the coboundary `d¹ t`.
  -- `ι(t σ) := s'(σ) · s(σ)⁻¹` lies in `range inl = ker rightHom`.
  have hmem : ∀ σ : G,
      secFun cns' σ * (secFun cns σ)⁻¹ ∈ S.toGroupExtension.inl.range := by
    intro σ
    rw [S.toGroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    simp only [map_mul, map_inv, secFun_rightHom]
    group
  set t : G → A := fun σ =>
    Multiplicative.toAdd
      ((MonoidHom.ofInjective S.toGroupExtension.inl_injective).symm
        ⟨secFun cns' σ * (secFun cns σ)⁻¹, hmem σ⟩) with ht_def
  have ht : ∀ σ : G,
      S.toGroupExtension.inl (Multiplicative.ofAdd (t σ))
        = secFun cns' σ * (secFun cns σ)⁻¹ := by
    intro σ
    rw [ht_def]
    simp only [ofAdd_toAdd]
    exact MonoidHom.apply_ofInjective_symm S.toGroupExtension.inl_injective _
  have hs' : ∀ σ : G,
      secFun cns' σ
        = S.toGroupExtension.inl (Multiplicative.ofAdd (t σ)) * secFun cns σ := by
    intro σ; rw [ht σ]; group
  -- Key pointwise identity: `x'(σ,τ) = x(σ,τ) + (ρσ(tτ) - t(στ) + tσ)`.
  have key : ∀ p : G × G,
      (cocycleOfSection cns' : G × G → A) p
        = t p.1 + A.ρ p.1 (t p.2) + (cocycleOfSection cns : G × G → A) p
          - t (p.1 * p.2) := by
    rintro ⟨σ, τ⟩
    apply Multiplicative.ofAdd.injective
    apply S.toGroupExtension.inl_injective
    rw [inl_cocycleOfSection cns' (σ, τ)]
    simp only [ofAdd_add, ofAdd_sub, map_mul, div_eq_mul_inv, map_inv,
      inl_rho_sec cns σ (t τ), inl_cocycleOfSection cns (σ, τ)]
    rw [hs' σ, hs' τ, hs' (σ * τ)]
    group
  -- Hence the cocycles differ by the coboundary `d₁₂ (-t)`.
  unfold cohomologyClass
  rw [H2π_eq_iff]
  refine ⟨fun σ => -(t σ), ?_⟩
  funext p
  obtain ⟨σ, τ⟩ := p
  have hkey := key (σ, τ)
  simp only [d₁₂_hom_apply, Pi.sub_apply, map_neg]
  rw [hkey]
  abel

/-- **The invariant is constant on equivalence classes.** Equivalent topological
extensions have the same cohomology class (for any choice of sections). -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
theorem cohomologyClass_congr {E' : Type u} [Group E'] [TopologicalSpace E']
    [IsTopologicalGroup E'] {S : TopologicalGroupExtension A E}
    {S' : TopologicalGroupExtension A E'} (e : S.Equiv S')
    (cns : S.ContinuousNormalizedSection) (cns' : S'.ContinuousNormalizedSection) :
    cohomologyClass cns = cohomologyClass cns' := by
  -- The underlying isomorphism `φ : Ĝ ≃* Ĝ'` and the commuting-diagram identities.
  set φ : E ≃* E' := e.toExtEquiv.toMulEquiv with hφ
  have hright : ∀ x : E,
      S'.toGroupExtension.rightHom (φ x) = S.toGroupExtension.rightHom x :=
    fun x => congrFun e.toExtEquiv.rightHom_comm x
  have hinl : ∀ y : Multiplicative A,
      φ (S.toGroupExtension.inl y) = S'.toGroupExtension.inl y :=
    fun y => congrFun e.toExtEquiv.inl_comm y
  -- Transport `cns` through `φ` to a continuous normalized section of `S'`.
  let cnst : S'.ContinuousNormalizedSection :=
    { toSection :=
        { toFun := fun g => φ (secFun cns g)
          rightInverse_rightHom := fun g => by
            rw [hright]; exact secFun_rightHom cns g }
      continuous_toFun := e.continuous_toFun.comp cns.continuous_toFun
      map_one := by
        change φ (secFun cns 1) = 1
        rw [show secFun cns 1 = 1 from cns.map_one]; exact map_one φ }
  -- The transported section has the *same* cocycle: `φ` commutes with `inl`.
  have hcoc : cocycleOfSection cnst = cocycleOfSection cns := by
    ext σ τ
    apply Multiplicative.ofAdd.injective
    apply S'.toGroupExtension.inl_injective
    rw [inl_cocycleOfSection cnst (σ, τ)]
    rw [← hinl]
    rw [inl_cocycleOfSection cns (σ, τ)]
    simp only [map_mul, map_inv, secFun_apply cnst]
    rfl
  -- Hence equal classes; then compare with `cns'` on `S'` via `cohomologyClass_eq`.
  have h1 : cohomologyClass cnst = cohomologyClass cns := by
    unfold cohomologyClass; rw [hcoc]
  rw [← h1]
  exact cohomologyClass_eq cnst cns'

/-- **Coboundary extracted from equal cohomology classes.** If two continuous
normalized sections (of possibly different extensions) have the same cohomology
class, then their normalized `2`-cocycles differ by the coboundary `d¹ t` of some
`t : G → A`: `x(σ,τ) - x'(σ,τ) = ρ σ (t τ) - t (σ τ) + t σ`. This `t` is the
twisting datum feeding the isomorphism of `nonempty_equiv_of_cohomologyClass_eq`
(blueprint: "the two cocycles differ by a coboundary `d¹ t`"). -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
theorem exists_coboundary_of_cohomologyClass_eq {E' : Type u} [Group E']
    [TopologicalSpace E'] [IsTopologicalGroup E']
    {S : TopologicalGroupExtension A E} {S' : TopologicalGroupExtension A E'}
    (cns : S.ContinuousNormalizedSection) (cns' : S'.ContinuousNormalizedSection)
    (h : cohomologyClass cns = cohomologyClass cns') :
    ∃ t : G → A, ∀ σ τ : G,
      (cocycleOfSection cns : G × G → A) (σ, τ)
          - (cocycleOfSection cns' : G × G → A) (σ, τ)
        = A.ρ σ (t τ) - t (σ * τ) + t σ := by
  have hmem : ⇑(cocycleOfSection cns) - ⇑(cocycleOfSection cns') ∈ coboundaries₂ A :=
    (H2π_eq_iff _ _).1 h
  obtain ⟨t, ht⟩ := hmem
  refine ⟨t, fun σ τ => ?_⟩
  have hcongr := (congrFun ht (σ, τ)).symm
  simpa [d₁₂_hom_apply, Pi.sub_apply] using hcongr

/-- **Continuous coboundary datum, case (1) `G` finite/discrete.** When `G`
carries the discrete topology (blueprint remark case (1) — where "the continuity
condition on the maps `Gⁿ → A` is vacuous"), the coboundary datum produced by
`exists_coboundary_of_cohomologyClass_eq` is *automatically continuous*: every
function out of a discrete space is continuous. This is the continuous twisting
datum required to assemble a **topological** `Equiv` in
`nonempty_equiv_of_cohomologyClass_eq` (see `foundations-2-1-4-3-3`).

In the general profinite setting the algebraic invariant `cohomologyClass`
(built from Mathlib's *algebraic* `groupCohomology.H2π`) is **not** a complete
invariant of topological extensions — algebraically-cohomologous continuous
cocycles need not be *continuously* cohomologous — so a continuous datum cannot
be extracted without either a finiteness hypothesis (cases (1)/(2)) or replacing
the invariant by a genuinely continuous degree-2 cohomology (case (3)); those
remain deferred (`foundations-2-1-4-3-5`, `foundations-2-1-4-3-6`). -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (1))
theorem exists_continuous_coboundary_of_cohomologyClass_eq [DiscreteTopology G]
    {E' : Type u} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    {S : TopologicalGroupExtension A E} {S' : TopologicalGroupExtension A E'}
    (cns : S.ContinuousNormalizedSection) (cns' : S'.ContinuousNormalizedSection)
    (h : cohomologyClass cns = cohomologyClass cns') :
    ∃ t : G → A, Continuous t ∧ ∀ σ τ : G,
      (cocycleOfSection cns : G × G → A) (σ, τ)
          - (cocycleOfSection cns' : G × G → A) (σ, τ)
        = A.ρ σ (t τ) - t (σ * τ) + t σ := by
  obtain ⟨t, ht⟩ := exists_coboundary_of_cohomologyClass_eq cns cns' h
  exact ⟨t, continuous_of_discreteTopology, ht⟩

/-- **Multiplicativity of the twisting map** (generic form). For sections `c₁`,
`c₂` of two extensions of `A` by `G` and a coboundary datum `t` relating their
`2`-cocycles, the map `e ↦ ι₂(aOf c₁ e + t σ)·s₂(σ)` (`σ = rightHom e`) is a
group homomorphism. This is where the cocycle/coboundary relation is consumed. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
theorem twistFun_mul {E₁ E₂ : Type u} [Group E₁] [TopologicalSpace E₁]
    [IsTopologicalGroup E₁] [Group E₂] [TopologicalSpace E₂] [IsTopologicalGroup E₂]
    {S₁ : TopologicalGroupExtension A E₁} {S₂ : TopologicalGroupExtension A E₂}
    (c₁ : S₁.ContinuousNormalizedSection) (c₂ : S₂.ContinuousNormalizedSection)
    (t : G → A)
    (ht : ∀ σ τ : G,
      (cocycleOfSection c₁ : G × G → A) (σ, τ)
          - (cocycleOfSection c₂ : G × G → A) (σ, τ)
        = A.ρ σ (t τ) - t (σ * τ) + t σ)
    (e f : E₁) :
    S₂.toGroupExtension.inl (Multiplicative.ofAdd
          (aOf c₁ (e * f) + t (S₁.toGroupExtension.rightHom (e * f))))
        * secFun c₂ (S₁.toGroupExtension.rightHom (e * f))
      = (S₂.toGroupExtension.inl (Multiplicative.ofAdd
            (aOf c₁ e + t (S₁.toGroupExtension.rightHom e)))
          * secFun c₂ (S₁.toGroupExtension.rightHom e))
        * (S₂.toGroupExtension.inl (Multiplicative.ofAdd
            (aOf c₁ f + t (S₁.toGroupExtension.rightHom f)))
          * secFun c₂ (S₁.toGroupExtension.rightHom f)) := by
  set σ := S₁.toGroupExtension.rightHom e with hσ
  set ρ := S₁.toGroupExtension.rightHom f with hρ
  -- Reconstruct the RHS product via the coordinate laws for `c₂`.
  set y := (S₂.toGroupExtension.inl (Multiplicative.ofAdd (aOf c₁ e + t σ)) * secFun c₂ σ)
      * (S₂.toGroupExtension.inl (Multiplicative.ofAdd (aOf c₁ f + t ρ)) * secFun c₂ ρ)
    with hy
  have hyr : S₂.toGroupExtension.rightHom y = σ * ρ := by
    rw [hy, map_mul, rightHom_recon c₂, rightHom_recon c₂]
  have hya : aOf c₂ y = (aOf c₁ e + t σ) + A.ρ σ (aOf c₁ f + t ρ)
      + (cocycleOfSection c₂ : G × G → A) (σ, ρ) := by
    rw [hy, aOf_mul c₂, rightHom_recon c₂, rightHom_recon c₂,
      aOf_recon c₂, aOf_recon c₂]
  -- Rewrite the RHS as its own reconstruction.
  rw [← inl_aOf_mul_secFun c₂ y, hyr, hya]
  -- Now unfold the LHS coordinates.
  have hrm : S₁.toGroupExtension.rightHom (e * f) = σ * ρ := map_mul _ _ _
  rw [hrm, aOf_mul c₁ e f, ← hσ, ← hρ]
  -- Reduce to the coordinate identity, then consume `ht`.
  have hPQ : aOf c₁ e + A.ρ σ (aOf c₁ f)
        + (cocycleOfSection c₁ : G × G → A) (σ, ρ) + t (σ * ρ)
      = (aOf c₁ e + t σ) + A.ρ σ (aOf c₁ f + t ρ)
        + (cocycleOfSection c₂ : G × G → A) (σ, ρ) := by
    rw [map_add]
    have hx := sub_eq_iff_eq_add.mp (ht σ ρ)
    rw [hx]; abel
  rw [hPQ]

/-- **The algebraic twisting isomorphism `Ĝ ≃* Ĝ'`.** Given continuous
normalized sections `cns`, `cns'` of two topological extensions of the same `A`
by `G`, and a coboundary datum `t : G → A` witnessing that their `2`-cocycles
differ by `d¹ t` (as produced by `exists_coboundary_of_cohomologyClass_eq`), the
map `ι(a)·s(σ) ↦ ι(a + tσ)·s'(σ)` is an isomorphism of group extensions
commuting with `inl`/`rightHom`. The homomorphism property is exactly where the
cocycle/coboundary relation `ht` is consumed; the inverse uses `-t`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
noncomputable def equivOfCoboundary {E' : Type u} [Group E']
    [TopologicalSpace E'] [IsTopologicalGroup E']
    {S : TopologicalGroupExtension A E} {S' : TopologicalGroupExtension A E'}
    (cns : S.ContinuousNormalizedSection) (cns' : S'.ContinuousNormalizedSection)
    (t : G → A)
    (ht : ∀ σ τ : G,
      (cocycleOfSection cns : G × G → A) (σ, τ)
          - (cocycleOfSection cns' : G × G → A) (σ, τ)
        = A.ρ σ (t τ) - t (σ * τ) + t σ) :
    S.toGroupExtension.Equiv S'.toGroupExtension := by
  -- The coboundary relation with roles swapped, using `-t`.
  have ht' : ∀ σ τ : G,
      (cocycleOfSection cns' : G × G → A) (σ, τ)
          - (cocycleOfSection cns : G × G → A) (σ, τ)
        = A.ρ σ ((-t) τ) - (-t) (σ * τ) + (-t) σ := by
    intro σ τ
    have h := ht σ τ
    simp only [Pi.neg_apply, map_neg]
    rw [← neg_sub, h]; abel
  -- `t 1 = 0`, from the coboundary relation at `(1,1)` (both cocycles normalized).
  have ht1 : t 1 = 0 := by
    have h := ht 1 1
    rw [cocycleOfSection_one_one cns, cocycleOfSection_one_one cns', mul_one] at h
    simp only [sub_zero, map_one, Module.End.one_apply] at h
    have : (0 : A) = t 1 := by rw [h]; abel
    exact this.symm
  refine
    { toMulEquiv :=
      { toFun := fun e => S'.toGroupExtension.inl (Multiplicative.ofAdd
            (aOf cns e + t (S.toGroupExtension.rightHom e)))
          * secFun cns' (S.toGroupExtension.rightHom e)
        invFun := fun e' => S.toGroupExtension.inl (Multiplicative.ofAdd
            (aOf cns' e' + (-t) (S'.toGroupExtension.rightHom e')))
          * secFun cns (S'.toGroupExtension.rightHom e')
        map_mul' := fun e f => twistFun_mul cns cns' t ht e f
        left_inv := fun e => ?_
        right_inv := fun e' => ?_ }
      inl_comm := ?_
      rightHom_comm := ?_ }
  · -- `bwd (fwd e) = e`
    dsimp only
    rw [rightHom_recon cns', aOf_recon cns']
    simp only [Pi.neg_apply, add_neg_cancel_right]
    exact inl_aOf_mul_secFun cns e
  · -- `fwd (bwd e') = e'`
    dsimp only
    rw [rightHom_recon cns, aOf_recon cns]
    simp only [Pi.neg_apply, neg_add_cancel_right]
    exact inl_aOf_mul_secFun cns' e'
  · -- `inl_comm`
    funext n
    simp only [Function.comp_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [aOf_inl cns, S.toGroupExtension.rightHom_inl, ht1]
    simp only [add_zero, secFun, ofAdd_toAdd]
    rw [cns'.map_one, mul_one]
  · -- `rightHom_comm`
    funext e
    simp only [Function.comp_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk]
    exact rightHom_recon cns' _ _

/-! ### `Ĝ ≃ₜ A × G` via a continuous section

The continuity part of the classification reduces to the continuity of the
"`A`-component" map `aOf : Ĝ → A`, `aOf e = ι⁻¹(e · s(σ)⁻¹)` with
`σ = rightHom e`. Because the structure records that `inl` is a topological
embedding (`isInducing_inl` — "`A` is a topological subgroup of `Ĝ`" in the
blueprint remark), this component is continuous, and
`(a, σ) ↦ ι(a)·s(σ) : A × G → Ĝ` is a homeomorphism. This is the reusable
topological substrate feeding `nonempty_equiv_of_cohomologyClass_eq`.

The `A`-component `aOf` and its defining property `inl_aOf` are already
introduced above (`section CocycleOfSection`); here we only add the continuity
and the homeomorphism `A × G ≃ₜ Ĝ`. -/

section ContinuousSectionHomeomorph

variable {S : TopologicalGroupExtension A E} (cns : S.ContinuousNormalizedSection)

/-- **Continuity of the `A`-component.** Since `inl` is a topological embedding
(`isInducing_inl`), continuity of `e ↦ ι(aOf e) = e · s(rightHom e)⁻¹` transfers
to `aOf` itself. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
theorem continuous_aOf : Continuous (aOf cns) := by
  have hsec : Continuous (secFun cns) := cns.continuous_toFun
  have hG : Continuous (fun e : E => Multiplicative.ofAdd (aOf cns e)) := by
    rw [S.isInducing_inl.continuous_iff]
    have hc : (S.toGroupExtension.inl ∘ fun e : E => Multiplicative.ofAdd (aOf cns e))
        = fun e => e * (secFun cns (S.toGroupExtension.rightHom e))⁻¹ := by
      funext e; exact inl_aOf cns e
    rw [hc]
    exact continuous_id.mul ((hsec.comp S.continuous_rightHom).inv)
  exact continuous_toAdd.comp hG

/-- The map `(a, σ) ↦ ι(a)·s(σ) : A × G → Ĝ`, the forward direction of the
homeomorphism. -/
noncomputable def ofProd (p : A × G) : E :=
  S.toGroupExtension.inl (Multiplicative.ofAdd p.1) * secFun cns p.2

theorem rightHom_ofProd (p : A × G) :
    S.toGroupExtension.rightHom (ofProd cns p) = p.2 := by
  rw [ofProd, map_mul, S.toGroupExtension.rightHom_inl, secFun_rightHom cns, one_mul]

/-- **`Ĝ ≃ₜ A × G` via a continuous normalized section.** The map
`(a, σ) ↦ ι(a)·s(σ)` is a homeomorphism `A × G ≃ₜ Ĝ`, with continuous inverse
`e ↦ (aOf e, rightHom e)`. This is the topological content of
"a continuous section splits `Ĝ` as `A × G` topologically". -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
noncomputable def prodHomeomorph : (A × G) ≃ₜ E where
  toFun := ofProd cns
  invFun := fun e => (aOf cns e, S.toGroupExtension.rightHom e)
  left_inv := by
    rintro ⟨a, σ⟩
    have hr : S.toGroupExtension.rightHom (ofProd cns (a, σ)) = σ := rightHom_ofProd cns (a, σ)
    refine Prod.ext ?_ ?_
    · -- recover `a` from `aOf (ι(a)·s σ)`
      apply Multiplicative.ofAdd.injective
      apply S.toGroupExtension.inl_injective
      rw [inl_aOf cns (ofProd cns (a, σ)), hr, ofProd]
      group
    · exact hr
  right_inv := by
    intro e
    rw [ofProd, inl_aOf cns e]
    group
  continuous_toFun := by
    have hsec : Continuous (secFun cns) := cns.continuous_toFun
    exact (S.continuous_inl.comp (continuous_ofAdd.comp continuous_fst)).mul
      (hsec.comp continuous_snd)
  continuous_invFun :=
    (continuous_aOf cns).prodMk S.continuous_rightHom

@[simp]
theorem prodHomeomorph_apply (p : A × G) :
    prodHomeomorph cns p = S.toGroupExtension.inl (Multiplicative.ofAdd p.1) * secFun cns p.2 :=
  rfl

end ContinuousSectionHomeomorph

/-- **Assembling a topological equivalence from a continuous coboundary datum.**
Given continuous normalized sections `cns`, `cns'` of two topological extensions
of `A` by `G` and a *continuous* coboundary datum `t : G → A` relating their
`2`-cocycles, the algebraic twisting isomorphism `equivOfCoboundary cns cns' t ht`
is a homeomorphism, hence upgrades to a `TopologicalGroupExtension.Equiv`. Both
continuities are obtained by conjugating the coordinate twist through the
`A × G ≃ₜ Ĝ` homeomorphisms `prodHomeomorph cns` / `prodHomeomorph cns'`: the
forward map is `ofProd cns' ∘ (e ↦ (aOf cns e + t(rightHom e), rightHom e))` and
the inverse is `ofProd cns ∘ (e' ↦ (aOf cns' e' - t(rightHom e'), rightHom e'))`,
both continuous once `t` is. This is the case-agnostic core of the completeness
of the invariant. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
theorem nonempty_equiv_of_continuous_coboundary {E' : Type u} [Group E']
    [TopologicalSpace E'] [IsTopologicalGroup E']
    {S : TopologicalGroupExtension A E} {S' : TopologicalGroupExtension A E'}
    (cns : S.ContinuousNormalizedSection) (cns' : S'.ContinuousNormalizedSection)
    (t : G → A) (htc : Continuous t)
    (ht : ∀ σ τ : G,
      (cocycleOfSection cns : G × G → A) (σ, τ)
          - (cocycleOfSection cns' : G × G → A) (σ, τ)
        = A.ρ σ (t τ) - t (σ * τ) + t σ) :
    Nonempty (S.Equiv S') := by
  refine ⟨{ toExtEquiv := equivOfCoboundary cns cns' t ht
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · -- forward map, factored so no `ContinuousAdd A` is needed:
    -- `e ↦ (ι'(aOf cns e) · ι'(t(rightHom e))) · s'(rightHom e)`.
    have hkey : ⇑(equivOfCoboundary cns cns' t ht).toMulEquiv
        = fun e =>
          (S'.toGroupExtension.inl (Multiplicative.ofAdd (aOf cns e))
            * S'.toGroupExtension.inl
                (Multiplicative.ofAdd (t (S.toGroupExtension.rightHom e))))
          * secFun cns' (S.toGroupExtension.rightHom e) := by
      funext e
      change S'.toGroupExtension.inl
            (Multiplicative.ofAdd (aOf cns e + t (S.toGroupExtension.rightHom e)))
            * secFun cns' (S.toGroupExtension.rightHom e) = _
      rw [ofAdd_add, map_mul]
    rw [hkey]
    exact
      (((S'.continuous_inl.comp (continuous_ofAdd.comp (continuous_aOf cns))).mul
          (S'.continuous_inl.comp
            (continuous_ofAdd.comp (htc.comp S.continuous_rightHom)))).mul
        (cns'.continuous_toFun.comp S.continuous_rightHom))
  · -- inverse map, factored the same way with `-t`:
    -- `e' ↦ (ι(aOf cns' e') · ι(-t(rightHom e'))) · s(rightHom e')`.
    have hkey : ⇑(equivOfCoboundary cns cns' t ht).toMulEquiv.symm
        = fun e' =>
          (S.toGroupExtension.inl (Multiplicative.ofAdd (aOf cns' e'))
            * (S.toGroupExtension.inl
                (Multiplicative.ofAdd (t (S'.toGroupExtension.rightHom e'))))⁻¹)
          * secFun cns (S'.toGroupExtension.rightHom e') := by
      funext e'
      change S.toGroupExtension.inl
            (Multiplicative.ofAdd (aOf cns' e' + (-t) (S'.toGroupExtension.rightHom e')))
            * secFun cns (S'.toGroupExtension.rightHom e') = _
      rw [ofAdd_add, map_mul, show ((-t) (S'.toGroupExtension.rightHom e'))
        = -(t (S'.toGroupExtension.rightHom e')) from rfl, ofAdd_neg, map_inv]
    rw [hkey]
    exact
      (((S.continuous_inl.comp (continuous_ofAdd.comp (continuous_aOf cns'))).mul
          (S.continuous_inl.comp
            (continuous_ofAdd.comp (htc.comp S'.continuous_rightHom))).inv).mul
        (cns.continuous_toFun.comp S'.continuous_rightHom))

/-- **Completeness of the invariant.** Two topological extensions with equal
cohomology class are equivalent. Together with `cohomologyClass_congr` this is
the injectivity half of the bijection onto equivalence classes.

The algebraic invariant `cohomologyClass` (Mathlib's `groupCohomology.H2π`) is a
complete invariant of *topological* extensions only once the coboundary datum can
be chosen continuous. Under `[DiscreteTopology G]` (blueprint remark case (1),
where the continuity conditions on `Gⁿ → A` are vacuous) this is automatic via
`exists_continuous_coboundary_of_cohomologyClass_eq`; cases (2)/(3) supply the
same continuous datum under finiteness of `A` / a continuous degree-2 invariant
(`foundations-2-1-4-3-5`, `-6`). The case hypothesis is stated openly rather than
hidden, since the general algebraic statement is false for infinite profinite
`G`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (1))
theorem nonempty_equiv_of_cohomologyClass_eq [DiscreteTopology G] {E' : Type u} [Group E']
    [TopologicalSpace E'] [IsTopologicalGroup E']
    {S : TopologicalGroupExtension A E} {S' : TopologicalGroupExtension A E'}
    (cns : S.ContinuousNormalizedSection) (cns' : S'.ContinuousNormalizedSection)
    (h : cohomologyClass cns = cohomologyClass cns') :
    Nonempty (S.Equiv S') := by
  obtain ⟨t, htc, ht⟩ := exists_continuous_coboundary_of_cohomologyClass_eq cns cns' h
  exact nonempty_equiv_of_continuous_coboundary cns cns' t htc ht

/-- **Roundtrip cocycle → extension → cocycle** (case (3)). The canonical section
`σ ↦ (0, σ)` of `extensionOfCocycle x` recovers `x` on the nose. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
theorem cocycleOfSection_sectionOfCocycle [IsTopologicalGroup G] [IsTopologicalAddGroup A]
    [T2Space G] (x : NormalizedCocycle A)
    (hact : Continuous fun q : G × A => A.ρ q.1 q.2) :
    letI := NormalizedCocycle.Extension.isTopologicalGroup x hact
    cocycleOfSection (NormalizedCocycle.Extension.sectionOfCocycle x hact)
      = x.val := by
  let := NormalizedCocycle.Extension.isTopologicalGroup x hact
  apply Subtype.ext
  funext p
  obtain ⟨σ, τ⟩ := p
  -- The chosen section is `σ ↦ (0, σ)`; both `inl(ofAdd(–))` land on the same
  -- product element of `x.Extension`, so `inl` and `ofAdd` injectivity finish it.
  have key : (NormalizedCocycle.Extension.extensionOfCocycle x hact).toGroupExtension.inl
        (Multiplicative.ofAdd
          ((cocycleOfSection (NormalizedCocycle.Extension.sectionOfCocycle x hact) : G × G → A)
            (σ, τ)))
      = (⟨0, σ⟩ : x.Extension) * ⟨0, τ⟩ * (⟨0, σ * τ⟩ : x.Extension)⁻¹ := by
    rw [inl_cocycleOfSection (NormalizedCocycle.Extension.sectionOfCocycle x hact) (σ, τ)]
    rfl
  have hx : (NormalizedCocycle.Extension.extensionOfCocycle x hact).toGroupExtension.inl
        (Multiplicative.ofAdd ((x.val : G × G → A) (σ, τ)))
      = (⟨0, σ⟩ : x.Extension) * ⟨0, τ⟩ * (⟨0, σ * τ⟩ : x.Extension)⁻¹ := by
    apply NormalizedCocycle.Extension.ext
    · change (x.val : G × G → A) (σ, τ) = _
      simp only [NormalizedCocycle.Extension.mul_fst, NormalizedCocycle.Extension.mul_snd,
        NormalizedCocycle.Extension.inv_fst, NormalizedCocycle.Extension.inv_snd,
        map_zero, map_neg, add_zero]
      rw [NormalizedCocycle.Extension.rho_inv_apply]
      abel
    · change (1 : G) = _
      simp only [NormalizedCocycle.Extension.mul_snd, NormalizedCocycle.Extension.inv_snd,
        mul_inv_cancel]
  exact Multiplicative.ofAdd.injective
    ((NormalizedCocycle.Extension.extensionOfCocycle x hact).toGroupExtension.inl_injective
      (key.trans hx.symm))

/-- **Realisation (surjectivity).** The extension attached to a normalized
continuous `2`-cocycle `x` has cohomology class `H2π A x.val`; hence every class
represented by such a cocycle arises from an extension-with-section. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark)
theorem cohomologyClass_extensionOfCocycle [IsTopologicalGroup G] [IsTopologicalAddGroup A]
    [T2Space G] (x : NormalizedCocycle A)
    (hact : Continuous fun q : G × A => A.ρ q.1 q.2) :
    letI := NormalizedCocycle.Extension.isTopologicalGroup x hact
    cohomologyClass (NormalizedCocycle.Extension.sectionOfCocycle x hact)
      = H2π A x.val := by
  let := NormalizedCocycle.Extension.isTopologicalGroup x hact
  change H2π A (cocycleOfSection (NormalizedCocycle.Extension.sectionOfCocycle x hact))
      = H2π A x.val
  rw [cocycleOfSection_sectionOfCocycle x hact]

open NormalizedCocycle.Extension in
/-- **Roundtrip extension → cocycle → extension** (case (3)). Every topological
extension with a continuous normalized section is equivalent to the extension
reconstructed from its `2`-cocycle. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (3))
theorem nonempty_equiv_extensionOfCocycle_cocycleOfSection [IsTopologicalGroup G]
    [IsTopologicalAddGroup A] [T2Space G]
    {S : TopologicalGroupExtension A E} (cns : S.ContinuousNormalizedSection)
    (hact : Continuous fun q : G × A => A.ρ q.1 q.2) :
    ∃ x : NormalizedCocycle A,
      letI := NormalizedCocycle.Extension.isTopologicalGroup x hact
      Nonempty ((NormalizedCocycle.Extension.extensionOfCocycle x hact).Equiv S) := by
  have hsec : Continuous (secFun cns) := cns.continuous_toFun
  have hs1 : secFun cns 1 = 1 := cns.map_one
  -- `cocycleOfSection cns` is normalized: `x(1,1) = 0`.
  have hnorm : (cocycleOfSection cns : G × G → A) (1, 1) = 0 := by
    have h := inl_cocycleOfSection cns (1, 1)
    simp only [mul_one, hs1, inv_one] at h
    have hone : Multiplicative.ofAdd ((cocycleOfSection cns : G × G → A) (1, 1)) = 1 :=
      S.toGroupExtension.inl_injective (by rw [h, map_one])
    exact Multiplicative.ofAdd.injective (hone.trans ofAdd_zero.symm)
  -- The group element `s σ · s τ · s(στ)⁻¹` is continuous in `(σ,τ)`.
  have hcocycleElt : Continuous (fun p : G × G => cocycleElt cns p) :=
    ((hsec.comp continuous_fst).mul (hsec.comp continuous_snd)).mul
      ((hsec.comp continuous_mul).inv)
  -- Continuity of `cocycleOfSection cns`, using that `inl` is inducing.
  have hcv : Continuous fun p : G × G => (cocycleOfSection cns : G × G → A) p := by
    have hF : Continuous (fun p : G × G =>
        Multiplicative.ofAdd ((cocycleOfSection cns : G × G → A) p)) := by
      rw [S.isInducing_inl.continuous_iff]
      have hcomp : (S.toGroupExtension.inl ∘ fun p : G × G =>
            Multiplicative.ofAdd ((cocycleOfSection cns : G × G → A) p))
          = fun p => cocycleElt cns p := by
        funext p; exact inl_cocycleOfSection cns p
      rw [hcomp]; exact hcocycleElt
    exact continuous_toAdd.comp hF
  -- Assemble the normalized continuous cocycle.
  let x : NormalizedCocycle A :=
    { val := cocycleOfSection cns, normalized := hnorm, continuous_val := hcv }
  refine ⟨x, ?_⟩
  let := NormalizedCocycle.Extension.isTopologicalGroup x hact
  -- Defining property of `x.val`, restated on `x`.
  have hxval : ∀ p : G × G,
      S.toGroupExtension.inl (Multiplicative.ofAdd ((x.val : G × G → A) p))
        = secFun cns p.1 * secFun cns p.2 * (secFun cns (p.1 * p.2))⁻¹ :=
    fun p => inl_cocycleOfSection cns p
  -- The isomorphism `(a, σ) ↦ ι(a)·s(σ) : A × G → Ĝ` as a group hom.
  let φ : x.Extension →* E :=
    { toFun := fun p => S.toGroupExtension.inl (Multiplicative.ofAdd p.fst) * secFun cns p.snd
      map_one' := by
        change S.toGroupExtension.inl (Multiplicative.ofAdd (0 : A)) * secFun cns (1 : G) = 1
        rw [ofAdd_zero, map_one, hs1, mul_one]
      map_mul' := fun p q => by
        have hB : secFun cns p.snd * S.toGroupExtension.inl (Multiplicative.ofAdd q.fst)
            = S.toGroupExtension.inl (Multiplicative.ofAdd (A.ρ p.snd q.fst))
                * secFun cns p.snd := by
          rw [inl_rho_sec cns p.snd q.fst]; group
        have hA : secFun cns p.snd * secFun cns q.snd
            = S.toGroupExtension.inl (Multiplicative.ofAdd ((x.val : G × G → A) (p.snd, q.snd)))
                * secFun cns (p.snd * q.snd) := by
          rw [hxval (p.snd, q.snd)]; group
        symm
        calc
          (S.toGroupExtension.inl (Multiplicative.ofAdd p.fst) * secFun cns p.snd)
              * (S.toGroupExtension.inl (Multiplicative.ofAdd q.fst) * secFun cns q.snd)
            = S.toGroupExtension.inl (Multiplicative.ofAdd p.fst)
                * (secFun cns p.snd * S.toGroupExtension.inl (Multiplicative.ofAdd q.fst))
                * secFun cns q.snd := by group
          _ = S.toGroupExtension.inl (Multiplicative.ofAdd p.fst)
                * (S.toGroupExtension.inl (Multiplicative.ofAdd (A.ρ p.snd q.fst))
                    * secFun cns p.snd)
                * secFun cns q.snd := by rw [hB]
          _ = (S.toGroupExtension.inl (Multiplicative.ofAdd p.fst)
                * S.toGroupExtension.inl (Multiplicative.ofAdd (A.ρ p.snd q.fst)))
                * (secFun cns p.snd * secFun cns q.snd) := by group
          _ = (S.toGroupExtension.inl (Multiplicative.ofAdd p.fst)
                * S.toGroupExtension.inl (Multiplicative.ofAdd (A.ρ p.snd q.fst)))
                * (S.toGroupExtension.inl
                      (Multiplicative.ofAdd ((x.val : G × G → A) (p.snd, q.snd)))
                    * secFun cns (p.snd * q.snd)) := by rw [hA]
          _ = ((S.toGroupExtension.inl (Multiplicative.ofAdd p.fst)
                * S.toGroupExtension.inl (Multiplicative.ofAdd (A.ρ p.snd q.fst)))
                * S.toGroupExtension.inl
                    (Multiplicative.ofAdd ((x.val : G × G → A) (p.snd, q.snd))))
                * secFun cns (p.snd * q.snd) := by rw [← mul_assoc]
          _ = S.toGroupExtension.inl (Multiplicative.ofAdd
                  (p.fst + A.ρ p.snd q.fst + (x.val : G × G → A) (p.snd, q.snd)))
                * secFun cns (p.snd * q.snd) := by
                rw [← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add]
          _ = S.toGroupExtension.inl (Multiplicative.ofAdd (p * q).fst)
                * secFun cns (p * q).snd := by
                rw [mul_fst, mul_snd, show p.fst + A.ρ p.snd q.fst
                      + (x.val : G × G → A) (p.snd, q.snd)
                    = (x.val : G × G → A) (p.snd, q.snd) + p.fst + A.ρ p.snd q.fst from by abel] }
  -- `rightHom (φ p) = p.snd`.
  have hrφ : ∀ p : x.Extension, S.toGroupExtension.rightHom (φ p) = p.snd := by
    intro p
    change S.toGroupExtension.rightHom
        (S.toGroupExtension.inl (Multiplicative.ofAdd p.fst) * secFun cns p.snd) = p.snd
    rw [map_mul, S.toGroupExtension.rightHom_inl, secFun_rightHom cns, one_mul]
  -- The inverse map `e ↦ (ι⁻¹(e·s(π e)⁻¹), π e)`.
  have hmem : ∀ e : E, e * (secFun cns (S.toGroupExtension.rightHom e))⁻¹
      ∈ S.toGroupExtension.inl.range := by
    intro e
    rw [S.toGroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
      map_mul, map_inv, secFun_rightHom cns, mul_inv_cancel]
  let ψ : E → x.Extension := fun e =>
    ⟨Multiplicative.toAdd
        ((MonoidHom.ofInjective S.toGroupExtension.inl_injective).symm
          ⟨e * (secFun cns (S.toGroupExtension.rightHom e))⁻¹, hmem e⟩),
      S.toGroupExtension.rightHom e⟩
  have hψinl : ∀ e : E, S.toGroupExtension.inl (Multiplicative.ofAdd (ψ e).fst)
      = e * (secFun cns (S.toGroupExtension.rightHom e))⁻¹ := by
    intro e
    rw [ofAdd_toAdd]
    exact MonoidHom.apply_ofInjective_symm S.toGroupExtension.inl_injective _
  -- The topological equivalence `A × G ≃* Ĝ`.
  let e0 : x.Extension ≃* E :=
    { toFun := fun p => φ p
      invFun := ψ
      map_mul' := φ.map_mul'
      left_inv := fun p => by
        refine NormalizedCocycle.Extension.ext ?_ ?_
        · have h1 := hψinl (φ p)
          rw [hrφ p] at h1
          have h2 : φ p * (secFun cns p.snd)⁻¹
              = S.toGroupExtension.inl (Multiplicative.ofAdd p.fst) := by
            change (S.toGroupExtension.inl (Multiplicative.ofAdd p.fst) * secFun cns p.snd)
                * (secFun cns p.snd)⁻¹ = _
            group
          rw [h2] at h1
          exact Multiplicative.ofAdd.injective (S.toGroupExtension.inl_injective h1)
        · change S.toGroupExtension.rightHom (φ p) = p.snd
          exact hrφ p
      right_inv := fun e => by
        change S.toGroupExtension.inl (Multiplicative.ofAdd (ψ e).fst) * secFun cns (ψ e).snd = e
        rw [hψinl e]
        change e * (secFun cns (S.toGroupExtension.rightHom e))⁻¹
            * secFun cns (S.toGroupExtension.rightHom e) = e
        group }
  -- The underlying equivalence of algebraic extensions.
  let ee : (NormalizedCocycle.Extension.extensionOfCocycle x hact).toGroupExtension.Equiv
      S.toGroupExtension :=
    { toMulEquiv := e0
      inl_comm := by
        funext m
        change S.toGroupExtension.inl (Multiplicative.ofAdd (Multiplicative.toAdd m))
            * secFun cns (1 : G) = S.toGroupExtension.inl m
        rw [ofAdd_toAdd, hs1, mul_one]
      rightHom_comm := by
        funext p
        rw [Function.comp_apply, NormalizedCocycle.Extension.extensionOfCocycle_rightHom_apply]
        exact hrφ p }
  -- Continuity of the equivalence and its inverse.
  have hcontφ : Continuous (fun p : x.Extension => φ p) :=
    (S.continuous_inl.comp (continuous_ofAdd.comp
        (NormalizedCocycle.Extension.continuous_projFst x))).mul
      (hsec.comp (NormalizedCocycle.Extension.continuous_projSnd x))
  have hcontψ : Continuous (fun e : E => ψ e) := by
    apply NormalizedCocycle.Extension.continuous_into x
    · have hG : Continuous (fun e : E => Multiplicative.ofAdd ((ψ e).fst)) := by
        rw [S.isInducing_inl.continuous_iff]
        have hc : (S.toGroupExtension.inl ∘ fun e : E => Multiplicative.ofAdd ((ψ e).fst))
            = fun e => e * (secFun cns (S.toGroupExtension.rightHom e))⁻¹ := by
          funext e; exact hψinl e
        rw [hc]
        exact continuous_id.mul ((hsec.comp S.continuous_rightHom).inv)
      exact continuous_toAdd.comp hG
    · exact S.continuous_rightHom
  exact ⟨{ toExtEquiv := ee, continuous_toFun := hcontφ, continuous_invFun := hcontψ }⟩

section Pointed

-- Ambient topological setting of the semidirect model (see `SemidirectModel`).
variable [IsTopologicalGroup G] [T1Space G] [IsTopologicalAddGroup A]

/-- **Pointed-set clause.** The zero class of `H²(G, A)` corresponds to the
semidirect product: the canonical `inr` section of the semidirect model has
cohomology class `0`. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, zero class)
theorem cohomologyClass_semidirect
    (hcont : Continuous fun p : G × A => A.ρ p.1 p.2) :
    letI := semidirectIsTopologicalGroup A hcont
    cohomologyClass (semidirectSection A hcont) = 0 := by
  let := semidirectIsTopologicalGroup A hcont
  have hzero : cocycleOfSection (semidirectSection A hcont) = 0 := by
    apply Subtype.ext
    funext p
    obtain ⟨σ, τ⟩ := p
    -- The section is the group hom `inr`, so `inr σ * inr τ * inr(στ)⁻¹ = 1`.
    have key : (semidirect A hcont).toGroupExtension.inl (Multiplicative.ofAdd
          ((cocycleOfSection (semidirectSection A hcont) : G × G → A) (σ, τ))) = 1 := by
      rw [inl_cocycleOfSection (semidirectSection A hcont) (σ, τ)]
      change SemidirectProduct.inr σ * SemidirectProduct.inr τ
          * (SemidirectProduct.inr (σ * τ))⁻¹ = 1
      rw [← map_mul, mul_inv_cancel]
    have h1 : (semidirect A hcont).toGroupExtension.inl (Multiplicative.ofAdd (0 : A)) = 1 := by
      rw [ofAdd_zero, map_one]
    exact Multiplicative.ofAdd.injective
      ((semidirect A hcont).toGroupExtension.inl_injective (key.trans h1.symm))
  change H2π A (cocycleOfSection (semidirectSection A hcont)) = 0
  rw [hzero, map_zero]

end Pointed

/-! ### Automatic existence of a continuous normalized section (cases (1), (2)) -/

/-- **Case (1): `G` finite.** When `G` is finite and discrete, every topological
extension admits a continuous normalized section (any set-theoretic section is
automatically continuous), so the section-as-data hypothesis is unnecessary. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (1))
theorem nonempty_continuousNormalizedSection_of_finite_group
    [Finite G] [DiscreteTopology G] (S : TopologicalGroupExtension A E) :
    Nonempty S.ContinuousNormalizedSection := by
  classical
  have surj := S.toGroupExtension.rightHom_surjective
  -- A normalized set-theoretic section: `1 ↦ 1`, otherwise any preimage.
  set s : G → E := fun g => if g = 1 then 1 else Function.surjInv surj g with hs
  have hsec : ∀ g, S.toGroupExtension.rightHom (s g) = g := by
    intro g
    by_cases h : g = 1
    · simp only [hs, h, ite_eq_left, map_one]
    · simp only [hs, ite_eq_right h]; exact Function.surjInv_eq surj g
  exact ⟨{ toSection := { toFun := s, rightInverse_rightHom := hsec }
           continuous_toFun := continuous_of_discreteTopology
           map_one := by simp only [hs, ite_eq_left rfl] }⟩

/-- In a profinite group, a finite subgroup `N` meets some open subgroup only in `1`. -/
private theorem exists_openSubgroup_inf_eq_one
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (N : Subgroup E) (hN : (N : Set E).Finite) :
    ∃ U : OpenSubgroup E, ∀ x ∈ U, x ∈ N → x = 1 := by
  have hVopen : IsOpen ((N : Set E) \ {1})ᶜ := hN.sdiff.isClosed.isOpen_compl
  obtain ⟨V, ⟨hVclopen, h1V⟩, hVsub⟩ :=
    (nhds_basis_isClopen (1 : E)).mem_iff.mp (hVopen.mem_nhds (by simp))
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hVclopen h1V
  exact ⟨U, fun x hxU hxN ↦ of_not_not fun hx ↦ hVsub (hU hxU) ⟨hxN, hx⟩⟩

/-- **A closed transversal of the fibres.** If `π : Ĝ → H` is a surjective homomorphism and
the open subgroup `U` meets `ker π` only in `1`, then choosing a representative `r e` of each
coset `e (U ⊔ ker π)`, the closed set `T = {e | (r e)⁻¹ e ∈ U}` meets every fibre of `π`
exactly once. -/
private theorem exists_isClosed_transversal {H : Type*} [Group H] (π : E →* H)
    (hπ : Function.Surjective π) (U : OpenSubgroup E) (hUN : ∀ x ∈ U, x ∈ π.ker → x = 1) :
    ∃ T : Set E, IsClosed T ∧ Function.Bijective (fun e : T ↦ π e) := by
  classical
  set W : Subgroup E := (U : Subgroup E) ⊔ π.ker with hW
  have hWopen : IsOpen (W : Set E) := Subgroup.isOpen_mono le_sup_left U.isOpen
  set r : E → E := fun e ↦ (QuotientGroup.mk e : E ⧸ W).out with hr
  have hr_cont : Continuous r := by
    have := QuotientGroup.discreteTopology hWopen
    exact (continuous_of_discreteTopology (f := fun q : E ⧸ W ↦ q.out)).comp
      continuous_quotient_mk'
  have hr_mem : ∀ e, (r e)⁻¹ * e ∈ W := fun e ↦
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk e : E ⧸ W))
  have hr_eq : ∀ e e', e⁻¹ * e' ∈ W → r e = r e' := fun e e' h ↦ by
    simp only [hr, QuotientGroup.eq.mpr h]
  refine ⟨{e | (r e)⁻¹ * e ∈ U}, U.isClosed.preimage (hr_cont.inv.mul continuous_id), ?_, ?_⟩
  · rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq
    have hmem : e₁⁻¹ * e₂ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      exact inv_mul_eq_one.mpr heq
    have h₂' : (r e₁)⁻¹ * e₂ ∈ U := hr_eq _ _ (Subgroup.mem_sup_right hmem) ▸ h₂
    have hU₁₂ : e₁⁻¹ * e₂ ∈ U := by
      simpa [mul_assoc] using U.mul_mem (U.inv_mem h₁) h₂'
    exact Subtype.ext (inv_mul_eq_one.mp (hUN _ hU₁₂ hmem))
  · intro g
    obtain ⟨e, rfl⟩ := hπ g
    have hmem := hr_mem e
    rw [← SetLike.mem_coe, hW, Subgroup.mul_normal] at hmem
    obtain ⟨u, hu, n, hn, hun⟩ := hmem
    have hun' : u * n = (r e)⁻¹ * e := hun
    have hn' : (r e * u)⁻¹ * e = n := by
      rw [mul_inv_rev, mul_assoc, ← hun', inv_mul_cancel_left]
    have hre : r (r e * u) = r e := hr_eq _ _ (hn' ▸ Subgroup.mem_sup_right hn)
    refine ⟨⟨r e * u, ?_⟩, ?_⟩
    · change (r (r e * u))⁻¹ * (r e * u) ∈ U
      rw [hre, inv_mul_cancel_left]
      exact hu
    · change π (r e * u) = π e
      have he : e = r e * u * n := by rw [← hn', mul_inv_cancel_left]
      conv_rhs => rw [he]
      rw [map_mul π (r e * u) n, (MonoidHom.mem_ker).mp hn, mul_one]

/-- **Case (2): `A` finite.** A continuous surjection of profinite groups with
finite kernel admits a continuous section; hence when `A` (the kernel) is finite
and the ambient groups `Ĝ`, `G` are profinite, every topological extension
admits a continuous normalized section. -/
-- blueprint.tex foundations:H2 (Prop. 1.8, extension-classification remark, case (2))
theorem nonempty_continuousNormalizedSection_of_finite_kernel
    [Finite A] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (S : TopologicalGroupExtension A E) :
    Nonempty S.ContinuousNormalizedSection := by
  -- Serre, Galois Cohomology I.1.2 Prop. 1 (finite-kernel case): the projection restricts
  -- to a homeomorphism from a closed transversal `T` onto `G` (compact to Hausdorff); its
  -- inverse is a continuous section, normalized at the end.
  set π := S.toGroupExtension.rightHom with hπ
  have hNfin : (π.ker : Set E).Finite := by
    rw [hπ, ← S.toGroupExtension.range_inl_eq_ker_rightHom, MonoidHom.coe_range]
    exact Set.finite_range _
  obtain ⟨U, hUN⟩ := exists_openSubgroup_inf_eq_one π.ker hNfin
  obtain ⟨T, hTclosed, hbij⟩ :=
    exists_isClosed_transversal π S.toGroupExtension.rightHom_surjective U hUN
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTclosed.isCompact
  have hcont : Continuous (Equiv.ofBijective _ hbij) := by
    rw [Equiv.coe_ofBijective]
    exact S.continuous_rightHom.comp' continuous_subtype_val
  obtain ⟨h, hh⟩ : ∃ h : T ≃ₜ G, h.toEquiv = Equiv.ofBijective _ hbij :=
    ⟨_, Continuous.toEquiv_homeoOfEquivCompactToT2 hcont⟩
  have hs' : ∀ g, π (h.symm g) = g := fun g ↦ by
    have := h.apply_symm_apply g
    rwa [← Homeomorph.coe_toEquiv, hh, Equiv.coe_ofBijective] at this
  set s : G → E := fun g ↦ (h.symm g : E) * (h.symm 1 : E)⁻¹ with hs
  have hsec : ∀ g, π (s g) = g := fun g ↦ by
    simp only [hs, map_mul, map_inv, hs', inv_one, mul_one]
  exact ⟨{ toSection := { toFun := s, rightInverse_rightHom := hsec }
           continuous_toFun :=
             (continuous_subtype_val.comp h.symm.continuous).mul continuous_const
           map_one := mul_inv_cancel _ }⟩

end TopologicalGroupExtension

end TateCohomology
