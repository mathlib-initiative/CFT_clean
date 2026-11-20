/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.ModuleColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Part 7 infra: layer short-exactness below a trivializing `U₀`

For a short exact sequence of discrete `G`-modules each finitely generated over
`ℤ`,
\[ 0 \to A' \to A \to A'' \to 0, \]
taking `V`-invariants `(·)^V` is only *left* exact in general, so the fixed-point
sequence `0 → A'^V → A^V → A''^V → 0` need not be short exact for an arbitrary
open normal `V`. Faithful to the proof of `profinite-cohom:tate-les`
(blueprint.tex ~L5555–5560), it becomes short exact once we descend below a
**trivializing** open normal subgroup `U₀`: pick `U₀` fixing all three modules
(intersect the three open kernels); for every open normal `V ⊆ U₀` the sequence
`0 → A'^V → A^V → A''^V → 0` *equals* `0 → A' → A → A'' → 0` and is exact.

This module provides that machinery, used by the profinite Tate connecting maps
`δ` (`profinite-cohom-5-2` / `5-2-1` / `5-2-2`), which only make sense at layers
`G/V` where the finite-layer boundaries exist — i.e. below `U₀`.

## Main definitions

* `ContinuousCohomology.IsFixedBy A U` — the action of `U` on `A` is trivial,
  i.e. `U₀` "fixes" `A` (equivalently `A^U = A`).
* `ContinuousCohomology.trivializingIncl U₀` — the inclusion functor of the
  down-set `{V // V ≤ U₀}` into `OpenNormalSubgroup G`.

## Main results

* `exists_trivializingSubgroup` — existence of a trivializing open normal `U₀`
  fixing all three modules of a f.g. discrete short exact sequence.
* `layerShortExact` — the fixed-point SES on `Rep ℤ (G ⧸ V)` is short exact for
  open normal `V ≤ U₀`.
* `trivializingIncl_initial` / `trivializingIncl_op_final` — the trivializing
  subsystem `{V ≤ U₀}` is initial in `OpenNormalSubgroup G` (the poset the
  deflation limit `tateProfiniteDiagram` lives on) and its opposite is final in
  `(OpenNormalSubgroup G)ᵒᵖ` (the poset the inflation colimit `finiteLayerSystem`
  lives on), so the deflation limit / inflation colimit over the full poset agree
  with those over the subsystem. (The scaffold's original `op.Initial`/`Final`
  spellings were on the wrong side and are not provable; see the declarations.)

The hard analytic/exactness proofs are deferred to the dedicated proof tasks
`profinite-cohom-5-2-3-1/2/3`; every statement here is faithful and complete.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation

namespace ContinuousCohomology

universe u

section Fixed

variable {k : Type*} {G : Type u} [CommRing k] [Group G]

-- The `PreservesZeroMorphisms` instance for `Rep.quotientToInvariantsFunctor`
-- (needed to form the fixed-point short complex
-- `S.map (Rep.quotientToInvariantsFunctor V)`) is reused from
-- `TateCohomology.ChangeCompat` (imported above); we do not re-register it here.

/-- A representation `A` of `G` is **fixed by** a subgroup `U` when `U` acts
trivially on `A`, i.e. `A^U = A`. This is the "trivializing" condition of the
profinite Tate long exact sequence: below such a `U`, taking `U`-invariants is
the identity, hence exact.

`@[implicit_reducible]`: a transparent wrapper — a named formula (`∀ a, ∀ g ∈ U, …`) that
consumers apply and build as a function without a transparency seam. -/
-- blueprint.tex profinite-cohom:tate-les (the trivializing `U₀`, ~L5555)
@[implicit_reducible]
def IsFixedBy (A : Rep k G) (U : Subgroup G) : Prop :=
  ∀ (a : A), ∀ g ∈ U, A.ρ g a = a

/-- Monotonicity: if `U` fixes `A` and `V ≤ U`, then `V` fixes `A`. -/
theorem IsFixedBy.mono {A : Rep k G} {V U : Subgroup G} (h : IsFixedBy A U)
    (hVU : V ≤ U) : IsFixedBy A V :=
  fun a g hg => h a g (hVU hg)

end Fixed

section Existence

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Given a finite set of vectors of a discrete `G`-module `A` over a profinite
group, there is a single open normal subgroup fixing every element of the set
(intersect the finitely many open stabilizers). -/
theorem exists_openNormal_forall_mem_invariants (A : Rep k G) (hA : IsDiscrete A)
    (t : Finset A.V) :
    ∃ U : OpenNormalSubgroup G,
      ∀ a ∈ t, a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype) := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨⟨(⊤ : OpenSubgroup G), Subgroup.normal_top⟩, by simp⟩
  | @insert a s _ ih =>
      obtain ⟨U, hU⟩ := ih
      obtain ⟨Ua, hUa⟩ := exists_openNormalSubgroup_mem_invariants hA a
      refine ⟨U ⊓ Ua, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact invariants_comp_subtype_mono
          (fun _ hg => (inf_le_right : U ⊓ Ua ≤ Ua) hg) hUa
      · exact invariants_comp_subtype_mono
          (fun _ hg => (inf_le_left : U ⊓ Ua ≤ U) hg) (hU x hxs)

/-- **Existence of a trivializing open normal subgroup for one module.** A
discrete `G`-module `A` that is finitely generated over `ℤ` is fixed by some open
normal subgroup `U` (intersect the open stabilizers of a finite generating set
and pass to the open normal core). -/
-- blueprint.tex profinite-cohom:tate-les (intersect open kernels, ~L5555)
theorem exists_openNormal_isFixedBy (A : Rep k G) (hA : IsDiscrete A)
    (hfg : Module.Finite ℤ A.V) :
    ∃ U : OpenNormalSubgroup G, IsFixedBy A (U : Subgroup G) := by
  classical
  -- A finite ℤ-generating set of `A.V`.
  have hfgtop : (⊤ : Submodule ℤ A.V).FG := Module.finite_def.mp hfg
  obtain ⟨t, ht⟩ := hfgtop
  -- An open normal subgroup fixing every generator.
  obtain ⟨U, hU⟩ := exists_openNormal_forall_mem_invariants A hA t
  refine ⟨U, ?_⟩
  intro a g hg
  -- `A.ρ g` fixes the whole ℤ-span of the generators.
  have ha : a ∈ Submodule.span ℤ (↑t : Set A.V) := by rw [ht]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
      have := (mem_invariants _ _).mp (hU x hx) ⟨g, hg⟩
      simpa using this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_zsmul, hx]

/-- **Existence of a trivializing open normal subgroup for a short exact
sequence.** Given a short exact sequence of discrete `G`-modules each finitely
generated over `ℤ`, there is an open normal `U₀` fixing all three modules (the
intersection of the three trivializing subgroups). -/
-- blueprint.tex profinite-cohom:tate-les (intersect the three open kernels, ~L5556)
theorem exists_trivializingSubgroup (S : ShortComplex (Rep k G))
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (hfg₁ : Module.Finite ℤ S.X₁.V) (hfg₂ : Module.Finite ℤ S.X₂.V)
    (hfg₃ : Module.Finite ℤ S.X₃.V) :
    ∃ U₀ : OpenNormalSubgroup G,
      IsFixedBy S.X₁ (U₀ : Subgroup G) ∧ IsFixedBy S.X₂ (U₀ : Subgroup G) ∧
        IsFixedBy S.X₃ (U₀ : Subgroup G) := by
  obtain ⟨U₁, h₁⟩ := exists_openNormal_isFixedBy S.X₁ hd₁ hfg₁
  obtain ⟨U₂, h₂⟩ := exists_openNormal_isFixedBy S.X₂ hd₂ hfg₂
  obtain ⟨U₃, h₃⟩ := exists_openNormal_isFixedBy S.X₃ hd₃ hfg₃
  exact ⟨U₁ ⊓ U₂ ⊓ U₃,
    h₁.mono (le_trans inf_le_left inf_le_left),
    h₂.mono (le_trans inf_le_left inf_le_right),
    h₃.mono inf_le_right⟩

end Existence

section LayerExact

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- **Layer short-exactness below the trivializing subgroup.** If `U₀` fixes all
three modules of a short exact sequence `S` of `G`-modules, then for every open
normal `V ≤ U₀` the fixed-point sequence `0 → S.X₁^V → S.X₂^V → S.X₃^V → 0` on
`Rep ℤ (G ⧸ V)` is short exact. Below `U₀` the invariants functor is exact on
`S` because the action is trivial there and `(·)^V` is the identity on each
module (blueprint.tex ~L5557–5560). -/
-- blueprint.tex profinite-cohom:tate-les (fixed-point SES is short exact for `V ⊆ U₀`)
theorem layerShortExact (S : ShortComplex (Rep k G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G)) :
    (S.map (Rep.quotientToInvariantsFunctor (k := k) (V : Subgroup G))).ShortExact := by
  -- Below `U₀` the action of `V ≤ U₀` on each module is trivial, so `A^V = A`.
  set W : Subgroup G := (V : Subgroup G) with hW
  -- Trivial action of `V` on each of the three modules (restricted from `U₀`).
  have hV₁ : IsFixedBy S.X₁ W := h₁.mono hV
  have hV₂ : IsFixedBy S.X₂ W := h₂.mono hV
  have hV₃ : IsFixedBy S.X₃ W := h₃.mono hV
  -- For a module fixed by `W`, every element is `W`-invariant, so `A^W ≃ A`
  -- with the underlying map the identity (its inverse being the inclusion).
  let equivOf : ∀ (A : Rep k G), IsFixedBy A W →
      (A.V ≃ₗ[k] Representation.invariants (A.ρ.comp W.subtype)) := fun A hA =>
    { toFun := fun x => ⟨x, (Representation.mem_invariants _ _).2 (fun g => hA x g.val g.property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => v.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  -- The underlying `ModuleCat k` short complex of `S` is short exact (`forget₂` exact).
  have hSM : (S.map (forget₂ (Rep k G) (ModuleCat k))).ShortExact :=
    hS.map_of_exact _
  -- Reflect short-exactness through the faithful forgetful functor to modules.
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k (G ⧸ W)) (ModuleCat k))
  -- Transport `hSM` across the iso of `ModuleCat k` short complexes
  --   `S.map forget₂  ≅  (S.map (QTI W)).map forget₂`
  -- given objectwise by `A ≃ A^W` (identity on underlying elements).
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (equivOf S.X₁ hV₁).toModuleIso (equivOf S.X₂ hV₂).toModuleIso
    (equivOf S.X₃ hV₃).toModuleIso ?_ ?_) hSM
  · apply ModuleCat.hom_ext; ext x
    exact Subtype.ext rfl
  · apply ModuleCat.hom_ext; ext x
    exact Subtype.ext rfl

end LayerExact

section Cofinal

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The **trivializing subsystem** functor: the inclusion of the down-set
`{V : OpenNormalSubgroup G // V ≤ U₀}` into `OpenNormalSubgroup G`, as a functor
of the induced preorder categories.

`@[implicit_reducible]`: a transparent wrapper — `Monotone.functor` of `Subtype.val`. -/
-- blueprint.tex profinite-cohom:tate-les (restrict to `V ⊆ U₀`)
@[implicit_reducible]
def trivializingIncl (U₀ : OpenNormalSubgroup G) :
    {V : OpenNormalSubgroup G // V ≤ U₀} ⥤ OpenNormalSubgroup G :=
  (Monotone.functor (f := (Subtype.val : {V : OpenNormalSubgroup G // V ≤ U₀} → _))
    (fun _ _ h => h))

/-- The inclusion of the down-set `{V ≤ U₀}` into a preorder is **faithful**
(preorder categories are thin, so any two parallel maps agree). -/
instance trivializingIncl_faithful (U₀ : OpenNormalSubgroup G) :
    (trivializingIncl U₀).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The inclusion of the down-set `{V ≤ U₀}` into a preorder is **full**: a map
`V.1 ⟶ W.1` in `OpenNormalSubgroup G` is `V.1 ≤ W.1`, which is exactly the order
on the subtype `{V ≤ U₀}`, hence comes from a map `V ⟶ W`. -/
instance trivializingIncl_full (U₀ : OpenNormalSubgroup G) :
    (trivializingIncl U₀).Full where
  map_surjective f := ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩

/-- **Cofinality for the deflation limit.** The trivializing subsystem is
*initial* in `OpenNormalSubgroup G` — the (natural-inclusion) poset the deflation
inverse system `tateProfiniteDiagram` actually lives on
(`ContinuousCohomology.tateProfiniteDiagram : OpenNormalSubgroup G ⥤ _`, with a
transition `V ⟶ U` for `V ≤ U`): for any open normal `W` there is
`V := W ⊓ U₀ ≤ U₀` with `V ≤ W`, i.e. a morphism `V ⟶ W` from the subsystem.
Since `OpenNormalSubgroup G` is cofiltered (`SemilatticeInf`) and the inclusion is
fully faithful, `V := W ⊓ U₀` witnesses `Functor.Initial`. Hence the deflation
limit over the full poset agrees with the limit over `{V ≤ U₀}`.

NOTE: the scaffold requested `(trivializingIncl U₀).op.Initial`, but the deflation
limit `tateProfiniteDiagram` is a diagram on `OpenNormalSubgroup G` itself (not its
opposite; the *inflation colimit* `finiteLayerSystem` is the one on the opposite),
and a down-set inclusion into a poset is `Initial` (not `op.Initial`, which would
be equivalent to `Final` and is false for a proper down-set). The faithful
cofinality statement for the limit is therefore `Initial`. -/
-- blueprint.tex profinite-cohom:tate-les (restrict the limit to the trivializing subsystem)
instance trivializingIncl_initial (U₀ : OpenNormalSubgroup G) :
    (trivializingIncl U₀).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
  intro W
  exact ⟨⟨W ⊓ U₀, inf_le_right⟩, ⟨homOfLE inf_le_left⟩⟩

/-- **Cofinality for the inflation colimit.** The trivializing subsystem is
*final* in `(OpenNormalSubgroup G)ᵒᵖ` — the reverse-inclusion poset the inflation
direct system `finiteLayerSystem : (OpenNormalSubgroup G)ᵒᵖ ⥤ _` lives on — so the
inflation colimit over the full poset agrees with the colimit over `{V ≤ U₀}`.
This is the opposite of `trivializingIncl_initial`: an `Initial` functor `F` has
`F.op` `Final` (`CategoryTheory.Functor.final_op_of_initial`).

NOTE: the scaffold requested `(trivializingIncl U₀).Final`, but the inflation
colimit lives on `(OpenNormalSubgroup G)ᵒᵖ`, so the cofinality of the subsystem
for that colimit is finality of `(trivializingIncl U₀).op`, not of
`trivializingIncl U₀` (which, being a proper down-set inclusion, is not final). -/
-- blueprint.tex profinite-cohom:tate-les (restrict the colimit to the trivializing subsystem)
instance trivializingIncl_op_final (U₀ : OpenNormalSubgroup G) :
    (trivializingIncl U₀).op.Final :=
  inferInstance

end Cofinal

end ContinuousCohomology
