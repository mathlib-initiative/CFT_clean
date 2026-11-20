/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import Mathlib.RepresentationTheory.Submodule
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Algebra.Category.Grp.Injective

/-!
# Part 9/10: the per-layer universal-norm subgroup `N_U C`

This module introduces the **per-open-normal-`U` universal-norm subgroup**
`N_U C = varprojlim_{V ⊆ U} N_{U/V}C^V` and the divisibility predicate for it,
the load-bearing hypothesis of the abstract duality theorem
(`\label{dual:abstract}` / `\label{dual:abstract-hypotheses}`).

Per `\label{cf:universal-norms}` and the remark following
`\label{cf:tate-les-lc}` (blueprint `\UN{U}{(-)} = varprojlim_V N_{U/V}(-)^V`),
`N_U C` is the intersection — equivalently the inverse limit along the inclusions
`N_{U/V'}C^{V'} ⊆ N_{U/V}C^V` (for `V' ⊆ V`, via norm transitivity) — of the
finite norm images `N_{U/V}C^V` over the open normal `V ⊴ G` with `V ⊆ U`. It is
a submodule of `C^U = Rep.quotientToInvariants A U`.

This is **not** the whole-group universal norms
`N_G C = ⋂_U N_{G/U}C^U = ClassFieldTheory.universalNorms` already on `main`:
that intersects the finite norms over the *whole* group and lands in `C^G`,
whereas `N_U C` is indexed by the sublevels `V ⊆ U` and lands in `C^U`. Taking
`U = ⊤` (so `V ⊆ U` is no constraint and `C^U = C^G` up to the invariants
identification) recovers the whole-group notion.

## Main definitions

* `ClassFieldTheory.layerUniversalNorms A U : Submodule k (A.quotientToInvariants U)` —
  the per-layer universal-norm subgroup `N_U C`, the infimum of the norm-image
  submodules `LinearMap.range (layerNormTransition h) = N_{U/V}C^V ⊆ C^U` over the
  open normal `V ⊆ U`.
  -- blueprint.tex cf:universal-norms (`N_U C = varprojlim_V N_{U/V}C^V`)

* `ClassFieldTheory.LayerUniversalNormsDivisible A : Prop` — the `dual:abstract`
  hypothesis: `N_U C` is divisible for **every** open normal `U ⊴ G`, i.e. for
  every positive `n` multiplication by `n` is surjective on `N_U C` (with the
  witness taken inside `N_U C`).
  -- blueprint.tex dual:abstract-hypotheses (`N_U C` divisible for all open `U`)

## Reuse

The finite norm images `N_{U/V}C^V` are the ranges of the **existing** norm
transition maps `ClassFieldTheory.layerNormTransition`
(`CFT/ClassFormations/UniversalNormLimits.lean`), themselves built from
`Representation.norm` of the residual `U/V`-representation on `C^V`. No new norm
machinery is introduced here; we only assemble the inverse limit / intersection
and package the divisibility hypothesis. We do **not** redefine
`universalNorms` / `normImage`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Non-degeneracy of the profinite tower** — the infinite-Galois hypothesis of
the blueprint's class-formation setting, made precise as the minimal sufficient
condition for the `cf:tate-les-lc`(i) universal-norm middle-exactness.  Every
open normal subgroup `V` *properly* contains a smaller open normal subgroup;
equivalently `G` has **no minimal open normal subgroup** (in particular `⊥` is
not open), i.e. `G` is an *infinite* profinite group.

This rules out the finite / minimal-`V` degeneracy that makes the crux
`exists_fixedRep_A'_normTransition_eq` (and its blueprint-facing parent
`unLayerNegOneClass_residualCorrection_of_augmentation`) FALSE as stated over an
arbitrary compact group: in the C₂×C₂ / 𝔽₂ counter-model (task
`…-steering-3-1-2-1-1`) the minimal open normal subgroup `V = ⊥` collapses
`layerUniversalNorms A ⊥ = A^⊥`, so the universal-norm hypothesis carries no
information and the `Ĥ⁻¹ → Ĥ⁰` norm-transition connecting map is a nonzero
isomorphism.  Only the presence of arbitrarily deep open normal subgroups below
the working level (this condition) supplies the universal norms that kill it —
"a single finite level does not suffice".  A finite `G` fails `exists_lt` at
`⊥`, so the counter-model is no longer an instance of the corrected statement. -/
class NoMinimalOpenNormal (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  /-- Every open normal subgroup strictly contains a smaller one. -/
  exists_lt : ∀ V : OpenNormalSubgroup G, ∃ W : OpenNormalSubgroup G, W < V

/-- The **per-layer universal-norm subgroup** `N_U C = varprojlim_{V ⊆ U} N_{U/V}C^V`,
as a submodule of `C^U = A.quotientToInvariants U`. It is the intersection of the finite norm
images `N_{U/V}C^V = LinearMap.range (layerNormTransition h)` over the open normal
subgroups `V ⊆ U`; by norm transitivity (`layerNorm_comp_normTransition`) these
form a decreasing family, so the intersection is the inverse limit along the
inclusions, matching the blueprint's `varprojlim`. -/
-- blueprint.tex cf:universal-norms (`N_U C = ⋂_{V⊆U} N_{U/V}C^U = varprojlim_V N_{U/V}C^V`)
@[implicit_reducible]
noncomputable def layerUniversalNorms (A : Rep k G) (U : OpenNormalSubgroup G) :
    Submodule k (Rep.quotientToInvariants A U.toSubgroup) :=
  ⨅ V : {V : OpenNormalSubgroup G // V ≤ U},
    LinearMap.range (layerNormTransition (A := A) V.property)

/-- Membership in `N_U C`: `a ∈ N_U C` iff `a` is an `N_{U/V}`-norm from `C^V` for
every open normal `V ⊆ U`. -/
-- blueprint.tex cf:universal-norms (`a ∈ N_U C ↔ ∀ V ⊆ U, a ∈ N_{U/V}C^V`)
theorem mem_layerUniversalNorms {A : Rep k G} {U : OpenNormalSubgroup G}
    {a : Rep.quotientToInvariants A U.toSubgroup} :
    a ∈ layerUniversalNorms A U ↔
      ∀ V : {V : OpenNormalSubgroup G // V ≤ U},
        a ∈ LinearMap.range (layerNormTransition (A := A) V.property) := by
  rw [layerUniversalNorms, Submodule.mem_iInf]

/-- `N_U C ⊆ C^U`: every element of the per-layer universal norms is `U`-invariant
(tautological, since `N_U C` is by construction a submodule of `C^U = A^U`).
Recorded for readability at use sites. -/
-- blueprint.tex cf:universal-norms (`N_U C ⊆ C^U`)
theorem layerUniversalNorms_le_top (A : Rep k G) (U : OpenNormalSubgroup G) :
    layerUniversalNorms A U ≤ ⊤ :=
  le_top

/-- **Norm-transition stability of the per-layer universal norms** ("norms of
norms are norms").  For `V ≤ U` the transition `N_{U/V} : C^V → C^U` carries
`N_V C` into `N_U C`: this is the `transition_le` field required to exhibit the
family `U ↦ N_U C = layerUniversalNorms A U` as a `FlexibleFamily` with the
faithful flexibility hypothesis `\UN{U}{A} ⊆ A(U)`.

Proof: given `a ∈ N_V C` and any `W ≤ U`, put `W' := W ⊓ V ≤ V, W`.  Since
`a ∈ N_V C` it is an `N_{V/W'}`-norm `a = N_{V/W'} b`; then by norm transitivity
`N_{U/V} a = N_{U/W'} b = N_{U/W}(N_{W/W'} b) ∈ N_{U/W} C^W`.  As `W ≤ U` was
arbitrary, `N_{U/V} a ∈ N_U C`. -/
-- blueprint.tex cf:universal-norms / cf:flexibility (`N_{U/V}(N_V A) ⊆ N_U A`)
theorem layerUniversalNorms_transition_le {A : Rep k G} {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    (layerUniversalNorms A V).map (layerNormTransition (A := A) h)
      ≤ layerUniversalNorms A U := by
  rw [Submodule.map_le_iff_le_comap]
  intro a ha
  rw [Submodule.mem_comap, mem_layerUniversalNorms]
  rintro ⟨W, hWU⟩
  set W' : OpenNormalSubgroup G := W ⊓ V with hW'
  have hW'V : W' ≤ V := inf_le_right
  have hW'W : W' ≤ W := inf_le_left
  obtain ⟨b, hb⟩ := (mem_layerUniversalNorms.mp ha) ⟨W', hW'V⟩
  refine ⟨layerNormTransition (A := A) hW'W b, ?_⟩
  rw [layerNormTransition_comp hW'W hWU b, ← hb, layerNormTransition_comp hW'V h b]

/-- **`G/U`-invariance of the per-layer universal norms.**  `N_U C` is a closed
`G`-submodule of `C^U`: it is invariant under the residual `G/U`-action.

This is the `invt` field required to exhibit `U ↦ N_U C = layerUniversalNorms A U`
as a `FlexibleFamily`.  Mathematically each `N_{U/V} C^V` is stable under the
residual `G/U`-action because conjugation by a lift of `g ∈ G/U` permutes the deck
group `U/V` (both `U` and `V` are normal in `G`), so
`ρ_{G/U}(g)(N_{U/V} a) = N_{U/V}(ρ(g) a)` with `ρ(g) a ∈ C^V`; the intersection of
invariant submodules is invariant.

Proof deferred to `class-formations-2-flexfamily-hyp-1`. -/
-- blueprint.tex cf:universal-norms / cf:flexibility (`N_U A` is a `G/U`-submodule)
theorem layerUniversalNorms_invt (A : Rep k G) (U : OpenNormalSubgroup G) :
    layerUniversalNorms A U ∈ (Rep.quotientToInvariants A U.toSubgroup).ρ.invtSubmodule := by
  -- `N_U C = ⨅_V range (N_{U/V})`; it suffices to see each `range (N_{U/V})` is
  -- `G/U`-invariant, which is exactly the equivariance `layerNormTransition_ρ`.
  rw [Representation.mem_invtSubmodule]
  intro g
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  rw [mem_layerUniversalNorms] at hx ⊢
  intro V
  obtain ⟨a, rfl⟩ := hx V
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
  -- `ρ_{G/U}(g)(N_{U/V} a) = N_{U/V}(ρ_{G/V}(g) a) ∈ range (N_{U/V})`
  exact ⟨(Rep.quotientToInvariants A V.val.toSubgroup).ρ (QuotientGroup.mk g') a,
    layerNormTransition_ρ V.property g' a⟩

/-- The **divisibility hypothesis of the abstract duality theorem**
(`\label{dual:abstract-hypotheses}`): the per-layer universal-norm subgroup
`N_U C` is divisible for *every* open normal `U ⊴ G`. Divisibility is expressed
directly: for every positive natural `n` and every `x ∈ N_U C` there is a witness
`y ∈ N_U C` with `n • y = x` (the witness is required to lie in `N_U C`, i.e.
`N_U C` is a divisible group in its own right). -/
-- blueprint.tex dual:abstract-hypotheses (`N_U C` divisible for all open normal `U`)
def LayerUniversalNormsDivisible (A : Rep k G) : Prop :=
  ∀ (U : OpenNormalSubgroup G) (n : ℕ), 0 < n →
    ∀ x ∈ layerUniversalNorms A U, ∃ y ∈ layerUniversalNorms A U, n • y = x

/-- **The per-layer universal norms `\UN_U(A) = layerUniversalNorms A U` are
`ℤ`-divisible, given `LayerUniversalNormsDivisible A`.**

`LayerUniversalNormsDivisible A` supplies, for each positive natural `n` and each
`x ∈ N_U C`, a witness `y ∈ N_U C` with `n • y = x`.  Since `N_U C` is a
submodule (hence an `AddCommGroup` in its own right), this `ℕ`-divisibility
upgrades to `ℤ`-divisibility: for a nonzero integer `n = ±|n|`, solve
`|n| • y = x` (positive case) or `|n| • y = -x` and negate the witness (negative
case).  Packaged as the constructive `DivisibleBy _ ℤ` structure via
`divisibleByOfSMulRightSurj`. -/
-- blueprint.tex cf:tate-les-lc-surj (`\UN_U C` divisible ⟹ ℤ-injective, algebraic half)
@[reducible]
noncomputable def layerUniversalNormsDivisibleBy {A : Rep k G}
    (hdiv : LayerUniversalNormsDivisible A) (U : OpenNormalSubgroup G) :
    DivisibleBy (layerUniversalNorms A U) ℤ :=
  divisibleByOfSMulRightSurj (A := layerUniversalNorms A U) (α := ℤ) <| by
    intro n hn x
    have hm : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    rcases Int.natAbs_eq n with hcast | hcast
    · obtain ⟨y, hy_mem, hy⟩ := hdiv U n.natAbs hm x.val x.property
      refine ⟨⟨y, hy_mem⟩, ?_⟩
      apply Subtype.ext
      rw [AddSubgroupClass.coe_zsmul, hcast, natCast_zsmul]
      exact hy
    · obtain ⟨y, hy_mem, hy⟩ := hdiv U n.natAbs hm (-x.val) ((layerUniversalNorms A U).neg_mem
        x.property)
      refine ⟨⟨y, hy_mem⟩, ?_⟩
      apply Subtype.ext
      rw [AddSubgroupClass.coe_zsmul, hcast, neg_zsmul, natCast_zsmul, hy, neg_neg]

/-- **`\UN_U(A) = layerUniversalNorms A U` is an injective `ℤ`-module**, given the
divisibility hypothesis `LayerUniversalNormsDivisible A`.

This is the purely-algebraic half of the terminal-snake `δ = 0` argument of the
abstract duality theorem (`\label{cf:tate-les-lc-surj}`): "the universal norms
`\UN_U C` are divisible, hence ℤ-injective".  A divisible abelian group satisfies
Baer's criterion over `ℤ` (`Module.Baer.of_divisible`), and Baer's criterion
implies injectivity (`Module.Baer.injective`).  We reuse both Mathlib facts
rather than reproving Baer; the only new input is
`layerUniversalNormsDivisibleBy`, which repackages `LayerUniversalNormsDivisible`
as the `DivisibleBy _ ℤ` structure. -/
-- blueprint.tex cf:tate-les-lc-surj (`\UN_U C` divisible ⟹ ℤ-injective)
theorem layerUniversalNorms_injective_module {A : Rep k G}
    (hdiv : LayerUniversalNormsDivisible A) (U : OpenNormalSubgroup G) :
    Module.Injective ℤ (layerUniversalNorms A U) := by
  let : DivisibleBy (layerUniversalNorms A U) ℤ := layerUniversalNormsDivisibleBy hdiv U
  exact (Module.Baer.of_divisible _).injective

/-- **`\UN_U(A) = layerUniversalNorms A U` is closed in the level-compact
topology on the layer `A^U`.**

`\UN_U(A) = ⨅_{V ⊆ U} N_{U/V}C^V` is an intersection of the finite-layer norm
images `range (layerNormTransition h)`.  Each such image is the continuous
(`continuous_layerNormTransition`) image of the compact layer `A^V`
(`hlc.compactSpace`), hence compact, hence closed in the Hausdorff
(`hlc.t2Space`) layer `A^U`.  An intersection of closed sets is closed.

This discharges the `sub_isClosed` field of both `univNormFamily` and
`unUnivNormFamily`, whose underlying submodule is `layerUniversalNorms A U`. -/
-- blueprint.tex cf:universal-norms-lc (`\UN_U(A)` closed submodule)
theorem layerUniversalNorms_isClosed {A : Rep k G} (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (hlc.topology U.toOpenSubgroup)
      (SetLike.coe (layerUniversalNorms A U)) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topology U.toOpenSubgroup
  have : T2Space (Rep.quotientToInvariants A U.toSubgroup) := hlc.t2Space U.toOpenSubgroup
  have hset : (SetLike.coe (layerUniversalNorms A U) :
      Set (Rep.quotientToInvariants A U.toSubgroup)) = ⋂ V : {V : OpenNormalSubgroup G // V ≤ U},
          (LinearMap.range (layerNormTransition (A := A) V.property) : Set _) := by
    rw [layerUniversalNorms, Submodule.coe_iInf]
  rw [hset]
  refine isClosed_iInter (fun V => ?_)
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.val.toSubgroup) :=
    hlc.topology V.val.toOpenSubgroup
  have : @CompactSpace _ tV := hlc.compactSpace V.val.toOpenSubgroup
  have hcont : @Continuous _ _ tV tU (layerNormTransition (A := A) V.property) :=
    continuous_layerNormTransition hlc V.property
  have hr : (LinearMap.range (layerNormTransition (A := A) V.property)
        : Set (Rep.quotientToInvariants A U.toSubgroup))
      = Set.range (layerNormTransition (A := A) V.property) := by
    ext x; simp [LinearMap.mem_range]
  rw [hr]
  exact (@isCompact_range _ _ tV tU _ _ hcont).isClosed

/-- The `≤ comap` witness that `UN_U(A) = layerUniversalNorms A U` is a
`G/U`-subrepresentation of `A^U`, extracted from `layerUniversalNorms_invt`. -/
-- blueprint.tex cf:universal-norms / cf:flexibility (`\UN_U(A)` is a `G/U`-submodule)
theorem layerUniversalNorms_le_comap (A : Rep k G) (U : OpenNormalSubgroup G)
    (g : G ⧸ U.toSubgroup) :
    layerUniversalNorms A U ≤
      (layerUniversalNorms A U).comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g) :=
  (Rep.quotientToInvariants A U.toSubgroup).ρ.mem_invtSubmodule.mp (layerUniversalNorms_invt A U) g

/-- The per-layer universal norms `UN_U(A) = layerUniversalNorms A U` packaged as
the residual `G ⧸ U`-representation, restricting the `G/U`-action on `A^U`. -/
-- blueprint.tex cf:universal-norms-lc (`UN_U(A)` as a `G/U`-module)
@[implicit_reducible]
noncomputable def layerUniversalNormsRep (A : Rep k G) (U : OpenNormalSubgroup G) :
    Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (layerUniversalNorms A U)
    (layerUniversalNorms_le_comap A U)

/-- The subrepresentation inclusion `j : UN_U(A) = layerUniversalNorms A U ↪ A^U`
as a morphism of `G ⧸ U`-representations, built from the `G/U`-invariance of the
per-layer universal norms (`layerUniversalNorms_invt`). -/
-- blueprint.tex cf:universal-norms-lc (`UN_U(A) ↪ A^U` as `G/U`-modules)
@[implicit_reducible]
noncomputable def layerUniversalNormsSubtype (A : Rep k G) (U : OpenNormalSubgroup G) :
    layerUniversalNormsRep A U ⟶ Rep.quotientToInvariants A U.toSubgroup :=
  Rep.subtype (Rep.quotientToInvariants A U.toSubgroup) (layerUniversalNorms A U)
    (layerUniversalNorms_le_comap A U)

end ClassFieldTheory
