/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Separation.Hausdorff
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits


/-!
# Part 9: the compact product space `Ã_V = ∏_{σ ∈ G/U} A^V`

This module builds the product-space carrier used in the augmentation
surjectivity step of the flexibility lemma
(`blueprint.tex` ~7409–7422, `\label{cf:flexibility}`). For a level-compact
discrete `G`-module `A` (`ClassFieldTheory.IsLevelCompact`) and open normal
subgroups `V ≤ U`, one forms the finite product

  `Ã_V = ∏_{σ ∈ G/U} A^V`

of copies of the fixed layer `A^V = Rep.quotientToInvariants A V.toSubgroup`, indexed by the
finite coset space `G ⧸ U`. Since `A` is level-compact, each factor carries a
compact Hausdorff topological-additive-group structure, so the (finite) product
is again compact Hausdorff and a topological additive group.

This file supplies **definitions and topology only** — no maps, continuity, or
fibre content (those are the sibling tasks `class-formations-5-3-2-2-2` /
`-2-2-3`).

## Main definitions

* `ClassFieldTheory.flexProd A U V` — the product carrier
  `G ⧸ U.toSubgroup → Rep.quotientToInvariants A V.toSubgroup`.
* `ClassFieldTheory.flexProdTopology hlc U V` — the product topology on
  `flexProd A U V`, built from the per-layer `IsLevelCompact` topology at `V`.
* `ClassFieldTheory.flexProd_compactSpace` / `flexProd_t2Space` /
  `flexProd_isTopologicalAddGroup` — the packaged compact / Hausdorff /
  topological-additive-group facts for `flexProdTopology`, ready for downstream
  `@Continuous` and `IsCompact` goals.

## Reuse

`IsLevelCompact.topology` is a *bundled field*, not a registered instance, so we
cannot let instance resolution find the per-layer topology. We therefore expose
the product topology as an explicit `def` (`flexProdTopology`) and package the
`CompactSpace` / `T2Space` / `IsTopologicalAddGroup` requirements as `@`-explicit
theorems, so downstream siblings can state `@Continuous`/`IsCompact` against a
stable named topology. The factor `Rep.quotientToInvariants A V.toSubgroup`
(`ContinuousCohomology.Rep.quotientToInvariants`) is definitionally the layer `invSub A V`
(`ClassFieldTheory.invSub`) that `IsLevelCompact` topologises — both unfold to
`invariants (A.ρ.comp V.toSubgroup.subtype)` — which is what lets the field
`hlc.topology V.toOpenSubgroup` be reused as the factor topology here. Finiteness
of the index `G ⧸ U.toSubgroup` reuses the `Finite (G ⧸ U.toSubgroup)` instance
available for open subgroups of a compact group (as in `UniversalNormLimits`).
-/

@[expose] public section

open Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

section FlexProd

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- The coset space `G ⧸ U` is finite for an open normal subgroup `U` of a
compact group `G` (the deck group of the finite layer `A^U`). -/
-- blueprint.tex cf:flexibility (finite index set `G/U`)
noncomputable instance fintypeQuotU (U : OpenNormalSubgroup G) :
    Fintype (G ⧸ U.toSubgroup) := by
  haveI : Finite (G ⧸ U.toSubgroup) := inferInstance
  exact Fintype.ofFinite _

/-- The product carrier `Ã_V = ∏_{σ ∈ G/U} A^V`, a family of elements of the
fixed layer `A^V = Rep.quotientToInvariants A V.toSubgroup` indexed by the finite coset space
`G ⧸ U`. -/
-- blueprint.tex cf:flexibility (product space Ã_V, i = -1)
-- Tagged: a type synonym for the pi type, so the pi-type API (`continuous_pi`,
-- `continuous_apply`, application `a σ`) applies to `flexProd` at `.implicit` transparency.
@[implicit_reducible]
def flexProd (A : Rep k G) (U V : OpenNormalSubgroup G) : Type u :=
  G ⧸ U.toSubgroup → Rep.quotientToInvariants A V.toSubgroup

/-- `flexProd` is an additive commutative group (pointwise), inheriting the group
structure of the fixed layer `A^V` on each factor. -/
noncomputable instance (A : Rep k G) (U V : OpenNormalSubgroup G) :
    AddCommGroup (flexProd A U V) :=
  inferInstanceAs (AddCommGroup (G ⧸ U.toSubgroup → Rep.quotientToInvariants A V.toSubgroup))

/-- The `IsLevelCompact` topology on the factor `A^V`.

The factor `Rep.quotientToInvariants A V.toSubgroup` is definitionally the layer
`invSub A V.toOpenSubgroup` that `IsLevelCompact.topology` topologises (both
unfold to `invariants (A.ρ.comp V.toSubgroup.subtype)`), so the bundled field can
be reused here directly. -/
-- blueprint.tex cf:flexibility (per-factor compact Hausdorff topology on A^V)
@[reducible] def flexFactorTopology (hlc : IsLevelCompact A) (V : OpenNormalSubgroup G) :
    TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
  hlc.topology V.toOpenSubgroup

/-- The product topology on `Ã_V = ∏_{σ ∈ G/U} A^V`, built from the per-layer
`IsLevelCompact` topology at `V`. Exposed as an explicit `def` (rather than a
registered instance) because `IsLevelCompact.topology` is a bundled field. -/
-- blueprint.tex cf:flexibility (product topology on Ã_V)
@[reducible] def flexProdTopology (hlc : IsLevelCompact A) (U V : OpenNormalSubgroup G) :
    TopologicalSpace (flexProd A U V) :=
  @Pi.topologicalSpace (G ⧸ U.toSubgroup) (fun _ => Rep.quotientToInvariants A V.toSubgroup)
    (fun _ => flexFactorTopology hlc V)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- `Ã_V` is compact: a finite (indeed arbitrary) product of the compact layers
`A^V`. -/
-- blueprint.tex cf:flexibility (Ã_V compact)
theorem flexProd_compactSpace (hlc : IsLevelCompact A) (U V : OpenNormalSubgroup G) :
    @CompactSpace (flexProd A U V) (flexProdTopology hlc U V) :=
  @Pi.compactSpace (G ⧸ U.toSubgroup) (fun _ => Rep.quotientToInvariants A V.toSubgroup)
    (fun _ => flexFactorTopology hlc V)
    (fun _ => hlc.compactSpace V.toOpenSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- `Ã_V` is Hausdorff: a product of the Hausdorff layers `A^V`. -/
-- blueprint.tex cf:flexibility (Ã_V Hausdorff)
theorem flexProd_t2Space (hlc : IsLevelCompact A) (U V : OpenNormalSubgroup G) :
    @T2Space (flexProd A U V) (flexProdTopology hlc U V) :=
  @Pi.t2Space (G ⧸ U.toSubgroup) (fun _ => Rep.quotientToInvariants A V.toSubgroup)
    (fun _ => flexFactorTopology hlc V)
    (fun _ => hlc.t2Space V.toOpenSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- `Ã_V` is a topological additive group: a product of the topological
additive-group layers `A^V`. -/
-- blueprint.tex cf:flexibility (Ã_V topological additive group)
theorem flexProd_isTopologicalAddGroup (hlc : IsLevelCompact A)
    (U V : OpenNormalSubgroup G) :
    @IsTopologicalAddGroup (flexProd A U V) (flexProdTopology hlc U V) _ :=
  @Pi.isTopologicalAddGroup (G ⧸ U.toSubgroup) (fun _ => Rep.quotientToInvariants A V.toSubgroup)
    (fun _ => flexFactorTopology hlc V) _
    (fun _ => hlc.topologicalAddGroup V.toOpenSubgroup)

end FlexProd

/-! ## The structure maps `f_U`, `Ñ_{U/V}`, `f_V` and their continuity -/

section FlexMaps

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- The augmentation-submodule target topology on `aug_{G/U} A^U = augSub A U`,
the subspace topology induced from the `IsLevelCompact` topology on the layer
`A^U = Rep.quotientToInvariants A U.toSubgroup`. Since `augSub A U` is a closed additive subgroup
of the compact Hausdorff layer, this makes it a compact Hausdorff target for the
coset-sum map `f_U`. -/
-- blueprint.tex cf:flexibility (maps f_U, Ñ_{U/V}, f_V, i = -1)
@[reducible] def flexAugTopology (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    TopologicalSpace (augSub A U) :=
  TopologicalSpace.induced (fun x : augSub A U => (x : Rep.quotientToInvariants A U.toSubgroup))
    (flexFactorTopology hlc U)

/-- The coset-sum map `f_U : Ã_U → aug_{G/U} A^U`,
`(a_σ)_σ ↦ ∑_{σ ∈ G/U} (σ - 1)·a_σ`. Each summand `(σ - 1)·a_σ = ρ σ (a_σ) - a_σ`
is a defining generator of `augSub A U = Coinvariants.ker`, so the finite sum
lands in `augSub A U`. The `G ⧸ U`-action `ρ σ` is well defined on the coset
`σ ∈ G ⧸ U.toSubgroup` directly (no representative choice needed). -/
-- blueprint.tex cf:flexibility (maps f_U, Ñ_{U/V}, f_V, i = -1)
noncomputable def flexFU (U : OpenNormalSubgroup G) :
    flexProd A U U → augSub A U := fun a =>
  ⟨∑ σ : G ⧸ U.toSubgroup, ((Rep.quotientToInvariants A U.toSubgroup).ρ σ (a σ) - a σ),
    Submodule.sum_mem _ (fun σ _ =>
      Representation.Coinvariants.sub_mem_ker σ (a σ))⟩

/-- The underlying value of `f_U a`: the coset sum `∑_{σ ∈ G/U} (ρ σ (a_σ) - a_σ)`. -/
theorem flexFU_coe (U : OpenNormalSubgroup G) (a : flexProd A U U) :
    ((flexFU U a : augSub A U) : Rep.quotientToInvariants A U.toSubgroup)
      = ∑ σ : G ⧸ U.toSubgroup, ((Rep.quotientToInvariants A U.toSubgroup).ρ σ (a σ) - a σ) :=
  rfl

/-- The componentwise norm-transition map `Ñ_{U/V} : Ã_V → Ã_U`,
`(a_σ)_σ ↦ (N_{U/V} a_σ)_σ`, applying the layer norm transition
`layerNormTransition h` in each coordinate. -/
-- blueprint.tex cf:flexibility (maps f_U, Ñ_{U/V}, f_V, i = -1)
noncomputable def flexNTilde {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    flexProd A U V → flexProd A U U := fun a σ => layerNormTransition (A := A) h (a σ)

/-- `Ñ_{U/V}` acts coordinatewise by the layer norm transition. -/
theorem flexNTilde_apply {V U : OpenNormalSubgroup G} (h : V ≤ U) (a : flexProd A U V)
    (σ : G ⧸ U.toSubgroup) :
    flexNTilde h a σ = layerNormTransition (A := A) h (a σ) :=
  rfl

/-- The composite `f_V := f_U ∘ Ñ_{U/V} : Ã_V → aug_{G/U} A^U`. -/
-- blueprint.tex cf:flexibility (maps f_U, Ñ_{U/V}, f_V, i = -1)
noncomputable def flexFV {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    flexProd A U V → augSub A U := flexFU U ∘ flexNTilde h

/-- The underlying value of `f_V a`: the coset sum
`∑_{σ ∈ G/U} (ρ σ (N_{U/V} a_σ) - N_{U/V} a_σ)`. -/
theorem flexFV_coe {V U : OpenNormalSubgroup G} (h : V ≤ U) (a : flexProd A U V) :
    ((flexFV h a : augSub A U) : Rep.quotientToInvariants A U.toSubgroup)
      = ∑ σ : G ⧸ U.toSubgroup,
          ((Rep.quotientToInvariants A U.toSubgroup).ρ σ (layerNormTransition (A := A) h (a σ))
            - layerNormTransition (A := A) h (a σ)) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Continuity of the single-layer `G ⧸ U`-action `ρ σ : A^U → A^U`. Choosing a
representative `g` of the coset `σ`, `ρ σ` agrees with the level-compact action
map `sigmaMap A g : C^U → C^U` (`U` normal ⇒ `g⁻¹ U g ⊆ U`), which is continuous
by `hlc.continuous_sigmaMap`. -/
-- blueprint.tex cf:flexibility (continuity of the coset action ρ σ on A^U)
theorem continuous_layerAction (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
    (σ : G ⧸ U.toSubgroup) :
    @Continuous _ _ (flexFactorTopology hlc U) (flexFactorTopology hlc U)
      (fun x : Rep.quotientToInvariants A U.toSubgroup =>
        (Rep.quotientToInvariants A U.toSubgroup).ρ σ x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
  have hσ : ∀ v : G, v ∈ U.toOpenSubgroup → g⁻¹ * v * g ∈ U.toOpenSubgroup :=
    fun v hv => (inferInstance : (U.toSubgroup).Normal).conj_mem' v hv g
  have hcont := hlc.continuous_sigmaMap U.toOpenSubgroup U.toOpenSubgroup g hσ
  have hfun : (fun x : Rep.quotientToInvariants A U.toSubgroup =>
        (Rep.quotientToInvariants A U.toSubgroup).ρ (QuotientGroup.mk g) x)
      = (fun x => sigmaMap A g hσ x) := by
    funext x
    apply Subtype.ext
    rw [sigmaMap_apply]
    exact fixedRep_ρ_mk_coe U.toSubgroup g x
  rw [hfun]
  exact hcont

/-- Continuity of the norm-transition map `N_{U/V} : A^V → A^U`. The inclusion
`ι : A^U ↪ A^V` (`= sigmaMap A 1`) is a continuous injection from the compact
layer `A^U` into the Hausdorff layer `A^V`, hence a (closed) embedding; so it
suffices to check that `ι ∘ N_{U/V}` is continuous. On underlying values that
composite is `a ↦ ∑_{s ∈ U/V} (out s)·a`, a finite sum of level-compact action
maps `sigmaMap A (out s) : A^V → A^V` (each `out s ∈ U` and `V` normal, so
`(out s)⁻¹ V (out s) = V`), continuous by `hlc.continuous_sigmaMap`. -/
-- blueprint.tex cf:flexibility (continuity of the norm transition N_{U/V})
-- Length (~45 lines): necessary as a sequence of small steps — ten of them only register the
-- bundled `IsLevelCompact` topology and its compact/T2/group facts as local instances on the
-- two layers (they are fields, not instances); the rest is the closed-embedding reduction and
-- the finite-sum rewrite. No general lemma to extract: the reduction "continuous into `A^U` iff
-- continuous after `A^U ↪ A^V`" is `IsEmbedding.continuous_iff`, already used. The construction
-- is not at fault (`IsLevelCompact` bundles topologies on purpose) and the strategy is direct.
theorem continuous_layerNormTransition (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @Continuous _ _ (flexFactorTopology hlc V) (flexFactorTopology hlc U)
      (layerNormTransition (A := A) h) := by
  let tVf : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
    hlc.topology V.toOpenSubgroup
  let tUf : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topology U.toOpenSubgroup
  let tVi : TopologicalSpace (invSub A V.toOpenSubgroup) := hlc.topology V.toOpenSubgroup
  let tUi : TopologicalSpace (invSub A U.toOpenSubgroup) := hlc.topology U.toOpenSubgroup
  have : CompactSpace (invSub A U.toOpenSubgroup) := hlc.compactSpace U.toOpenSubgroup
  have : T2Space (invSub A V.toOpenSubgroup) := hlc.t2Space V.toOpenSubgroup
  have : IsTopologicalAddGroup (invSub A V.toOpenSubgroup) :=
    hlc.topologicalAddGroup V.toOpenSubgroup
  -- the inclusion `A^U ↪ A^V`, realised as the action of `1`
  have hσincl :
      ∀ v : G, v ∈ V.toOpenSubgroup → (1 : G)⁻¹ * v * 1 ∈ U.toOpenSubgroup := fun v hv => by
    simpa using (show V.toSubgroup ≤ U.toSubgroup from h) hv
  set incl := sigmaMap A (U := U.toOpenSubgroup) (V := V.toOpenSubgroup) (1 : G) hσincl
    with hincl
  have hinclcont : Continuous incl :=
    hlc.continuous_sigmaMap U.toOpenSubgroup V.toOpenSubgroup (1 : G) hσincl
  have hinclinj : Function.Injective incl := fun x y hxy => Subtype.ext <| by
    simpa only [hincl, sigmaMap_apply, map_one, Module.End.one_apply] using
      congrArg Subtype.val hxy
  have hemb := hinclcont.isClosedEmbedding hinclinj
  -- the coset action maps `sigmaMap A (out s) : A^V → A^V` (V normal)
  have hσs : ∀ s : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup,
      ∀ v : G, v ∈ V.toOpenSubgroup →
        (((Quotient.out s : U.toSubgroup) : G))⁻¹ * v * ((Quotient.out s : U.toSubgroup) : G)
          ∈ V.toOpenSubgroup :=
    fun s v hv => (inferInstance : (V.toSubgroup).Normal).conj_mem' v hv _
  refine (hemb.isEmbedding.continuous_iff).2 ?_
  -- `incl ∘ N_{U/V} = ∑_{s ∈ U/V} sigmaMap A (out s)`
  have hcomp : (incl ∘ layerNormTransition (A := A) h)
      = fun a : Rep.quotientToInvariants A V.toSubgroup =>
          ∑ s : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup,
            sigmaMap A ((Quotient.out s : U.toSubgroup) : G) (hσs s) a := by
    funext a
    apply Subtype.ext
    rw [Function.comp_apply]
    simp only [hincl, sigmaMap_apply, map_one, Module.End.one_apply]
    rw [layerNormTransition_coe_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [sigmaMap_apply]
  rw [hcomp]
  refine continuous_finsetSum Finset.univ (fun s _ => ?_)
  exact hlc.continuous_sigmaMap V.toOpenSubgroup V.toOpenSubgroup _ (hσs s)

/-- **Continuity of `f_U`.** `f_U` is a finite sum of the continuous summands
`a ↦ ρ σ (a_σ) - a_σ`; each is a difference of the continuous coset action
(`continuous_layerAction`) precomposed with a projection and the projection
itself, and the target `augSub A U` carries the subspace topology. -/
-- blueprint.tex cf:flexibility (Continuous f_U)
theorem continuous_flexFU (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    @Continuous _ _ (flexProdTopology hlc U U) (flexAugTopology hlc U) (flexFU U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  have : IsTopologicalAddGroup (Rep.quotientToInvariants A U.toSubgroup) :=
    hlc.topologicalAddGroup U.toOpenSubgroup
  refine (continuous_induced_rng
    (f := fun x : augSub A U => (x : Rep.quotientToInvariants A U.toSubgroup))
    (g := flexFU U)).2 ?_
  have hfun : ((fun x : augSub A U => (x : Rep.quotientToInvariants A U.toSubgroup)) ∘ flexFU U)
      = fun a : flexProd A U U => ∑ σ : G ⧸ U.toSubgroup,
        ((Rep.quotientToInvariants A U.toSubgroup).ρ σ (a σ) - a σ) :=
    funext (flexFU_coe U)
  rw [hfun]
  let tD : TopologicalSpace (flexProd A U U) := flexProdTopology hlc U U
  refine continuous_finsetSum Finset.univ (fun σ _ => ?_)
  exact ((continuous_layerAction hlc U σ).comp (continuous_apply σ)).sub (continuous_apply σ)

/-- **Continuity of `Ñ_{U/V}`.** Componentwise `layerNormTransition`, continuous
factorwise by `continuous_layerNormTransition`; assembled by `continuous_pi`. -/
-- blueprint.tex cf:flexibility (Continuous Ñ_{U/V})
theorem continuous_flexNTilde (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    @Continuous _ _ (flexProdTopology hlc U V) (flexProdTopology hlc U U) (flexNTilde h) := by
  let tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hlc V
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  have hfun : flexNTilde h = (fun (a : flexProd A U V) (σ : G ⧸ U.toSubgroup) =>
      layerNormTransition (A := A) h (a σ) : flexProd A U V → flexProd A U U) :=
    funext fun a => funext fun σ => flexNTilde_apply h a σ
  rw [hfun]
  let tD : TopologicalSpace (flexProd A U V) := flexProdTopology hlc U V
  refine continuous_pi (fun σ => ?_)
  exact (continuous_layerNormTransition hlc h).comp (continuous_apply σ)

/-- **Continuity of `f_V = f_U ∘ Ñ_{U/V}`**, a composite of continuous maps. -/
-- blueprint.tex cf:flexibility (Continuous f_V)
theorem continuous_flexFV (hlc : IsLevelCompact A) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) :
    @Continuous _ _ (flexProdTopology hlc U V) (flexAugTopology hlc U) (flexFV h) := by
  exact @Continuous.comp _ _ _ (flexProdTopology hlc U V) (flexProdTopology hlc U U)
    (flexAugTopology hlc U) (flexNTilde h) (flexFU U)
    (continuous_flexFU hlc U) (continuous_flexNTilde hlc h)

end FlexMaps

/-! ## The fibres `f_V⁻¹(a_U)`: nonempty, closed, hence compact -/

section FlexFibres

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Algebraic heart of the nonempty-fibre claim.** Every element `w` of the
augmentation submodule `I_{G/V}C^V = augSub A V` has its norm `N_{U/V} w` in the
image of the underlying coset-sum-of-norms map
`(b_σ)_σ ↦ ∑_{σ∈G/U} (σ-1) N_{U/V} b_σ`, i.e. `N_{U/V} w ∈ aug_{G/U}(N_{U/V}C^V)`.

Proof by `Submodule.span` induction on the generators `σ̄·y - y` of `augSub A V`:
the norm equivariance `layerNormTransition_ρ` turns `N_{U/V}(σ̄·y - y)` into
`(σ-1) N_{U/V} y`, which is hit by the family `b` supported at the single coset
`σ ∈ G/U` (`Pi.single`). Additivity/`k`-linearity extend this over the span. -/
-- blueprint.tex cf:flexibility (nonempty compact fibres, i = -1)
theorem augSub_mem_flexFV_image {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    ∀ w ∈ augSub A V, ∃ b : G ⧸ U.toSubgroup → Rep.quotientToInvariants A V.toSubgroup,
      ∑ σ : G ⧸ U.toSubgroup,
          ((Rep.quotientToInvariants A U.toSubgroup).ρ σ (layerNormTransition (A := A) h (b σ))
            - layerNormTransition (A := A) h (b σ))
        = layerNormTransition (A := A) h w := by
  classical
  intro w hw
  rw [augSub, Representation.Coinvariants.ker] at hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨⟨τ, y⟩, rfl⟩ := hz
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective τ
      refine ⟨Pi.single (QuotientGroup.mk g : G ⧸ U.toSubgroup) y, ?_⟩
      rw [map_sub, layerNormTransition_ρ,
        Finset.sum_eq_single (QuotientGroup.mk g : G ⧸ U.toSubgroup)
          (fun σ _ hσ => by simp [Pi.single_eq_of_ne hσ])
          (fun hc => absurd (Finset.mem_univ _) hc),
        Pi.single_eq_same]
  | zero => exact ⟨0, by simp⟩
  | add z1 z2 _ _ h1 h2 =>
      obtain ⟨b1, hb1⟩ := h1
      obtain ⟨b2, hb2⟩ := h2
      refine ⟨b1 + b2, ?_⟩
      rw [map_add, ← hb1, ← hb2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp only [Pi.add_apply, map_add]
      abel
  | smul c z _ h1 =>
      obtain ⟨b, hb⟩ := h1
      refine ⟨c • b, ?_⟩
      rw [map_smul, ← hb, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp only [Pi.smul_apply, map_smul, smul_sub]

/-- The transition/coherence law for a limit element `x ∈ augLimit A`: its
`V`-component maps to its `U`-component under `N_{U/V}` (`V ≤ U`), read off the
inverse-limit coherence `mem_AddInvLim` of `layerNormLimit`. -/
-- blueprint.tex cf:flexibility (nonempty compact fibres, i = -1)
theorem augLimit_transition {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual W).toSubgroup} (hx : x ∈ augLimit A)
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    layerNormTransition (A := A) h (x (OrderDual.toDual V)) = x (OrderDual.toDual U) := by
  have hcoh := ((mem_augLimit A).mp hx).1
  rw [layerNormLimit, mem_AddInvLim] at hcoh
  exact hcoh (OrderDual.toDual_le_toDual.mpr h)

/-- **NONEMPTY fibre.** The fibre `f_V⁻¹(a_U)` is nonempty, where `a_U` is the
`U`-component of a limit element `x ∈ augLimit A`. Indeed `a_U = N_{U/V}(x_V)` with
`x_V ∈ augSub A V` (coherence `augLimit_transition`), so `a_U ∈ aug_{G/U}(N_{U/V}C^V)`
(`augSub_mem_flexFV_image`), which is exactly the range of `f_V = f_U ∘ Ñ_{U/V}`. -/
-- blueprint.tex cf:flexibility (nonempty compact fibres, i = -1)
theorem flexFV_fibre_nonempty
    {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual W).toSubgroup}
    (hx : x ∈ augLimit A) {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (flexFV h ⁻¹'
        {(⟨x (OrderDual.toDual U), hx.2 (OrderDual.toDual U)⟩ : augSub A U)}).Nonempty := by
  obtain ⟨b, hb⟩ := augSub_mem_flexFV_image h (x (OrderDual.toDual V))
    (hx.2 (OrderDual.toDual V))
  refine ⟨b, ?_⟩
  -- `x (toDual U)` lives in `Rep.quotientToInvariants A (ofDual (toDual U)).toSubgroup`, which
  -- is only `default`-defeq to `Rep.quotientToInvariants A U.toSubgroup`; let elaboration
  -- (not `rw`) unify it
  refine Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (Subtype.ext ?_))
  rw [flexFV_coe, hb, augLimit_transition hx h]

/-- **CLOSED fibre.** The fibre `f_V⁻¹(a_U)` is closed: it is the preimage of the
point `a_U` under the continuous `f_V` (`continuous_flexFV`), and — pushing to the
underlying layer `A^U = Rep.quotientToInvariants A U` (Hausdorff via `hlc.t2Space`, so
`{a_U}` is closed by `isClosed_singleton`) through the injection `Subtype.val` —
the preimage is closed by `IsClosed.preimage`. -/
-- blueprint.tex cf:flexibility (nonempty compact fibres, i = -1)
theorem flexFV_fibre_isClosed (hlc : IsLevelCompact A)
    {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual W).toSubgroup}
    (hx : x ∈ augLimit A) {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @IsClosed _ (flexProdTopology hlc U V)
      (flexFV h ⁻¹'
        {(⟨x (OrderDual.toDual U), hx.2 (OrderDual.toDual U)⟩ : augSub A U)}) := by
  let tD : TopologicalSpace (flexProd A U V) := flexProdTopology hlc U V
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hlc U
  have : T2Space (Rep.quotientToInvariants A U.toSubgroup) := hlc.t2Space U.toOpenSubgroup
  have hgcont : @Continuous _ _ (flexProdTopology hlc U V) tU
      (fun a => ((flexFV h a : augSub A U) : Rep.quotientToInvariants A U.toSubgroup)) :=
    (continuous_induced_dom).comp (continuous_flexFV hlc h)
  have hset : (flexFV h ⁻¹'
        {(⟨x (OrderDual.toDual U), hx.2 (OrderDual.toDual U)⟩ : augSub A U)})
      = (fun a => ((flexFV h a : augSub A U) : Rep.quotientToInvariants A U.toSubgroup)) ⁻¹'
          {x (OrderDual.toDual U)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Subtype.ext_iff
  rw [hset]
  exact (isClosed_singleton).preimage hgcont

/-- **COMPACT fibre.** The fibre `f_V⁻¹(a_U)` is compact: a closed
(`flexFV_fibre_isClosed`) subset of the compact product `Ã_V`
(`flexProd_compactSpace`), via `IsClosed.isCompact`. -/
-- blueprint.tex cf:flexibility (nonempty compact fibres, i = -1)
theorem flexFV_fibre_isCompact (hlc : IsLevelCompact A)
    {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual W).toSubgroup}
    (hx : x ∈ augLimit A) {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @IsCompact _ (flexProdTopology hlc U V)
      (flexFV h ⁻¹'
        {(⟨x (OrderDual.toDual U), hx.2 (OrderDual.toDual U)⟩ : augSub A U)}) := by
  let tD : TopologicalSpace (flexProd A U V) := flexProdTopology hlc U V
  have : @CompactSpace _ tD := flexProd_compactSpace hlc U V
  exact (flexFV_fibre_isClosed hlc hx h).isCompact

end FlexFibres

end ClassFieldTheory
