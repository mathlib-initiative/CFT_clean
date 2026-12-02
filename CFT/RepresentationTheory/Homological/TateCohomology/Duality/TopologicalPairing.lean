/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRep

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ProfiniteAssembly

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Axioms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvMap

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteNormMult

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.CupProfinite

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Tate

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits

/-!
# Part 10: level-compactness of `Hom(A,C)` and continuity of the pairing

This module formalises the **topological pairing** proposition, blueprint
`\label{dual:topological-pairing}` (blueprint.tex lines ~8173–8320, skeleton
"Part 10").

Setup: `G` a profinite group, `C` a **level-compact formation module** for `G`
(`cf:level-compact` + `cf:axioms`), and `A` a discrete `G`-module that is
**finitely generated over `ℤ`**. The derived coefficient module is the internal
Hom `Hom_ℤ(A,C)`, which we take to be Mathlib's `Rep`-internal hom
`(Rep.ihom A).obj C` (the `G`-module `Homₖ(A,C)` with `g · f = C.ρ g ∘ f ∘ A.ρ
g⁻¹`), reused rather than redefined.

## Content of the proposition

* **(a)** `Hom_ℤ(A,C)` is again a level-compact `G`-module
  (`homRep_isLevelCompact`). Consequently, for the profinite Tate cohomology
  `Ĥⁱ(G,Hom(A,C))` of `profinite-cohom:tate-profinite`:
  * for `i ≤ 0` it carries a natural **profinite** topology
    (`tateProfinite_homRep_profinite`);
  * for `i ≥ 1` it carries the **discrete** topology — this is automatic, since
    for `i ≥ 1` `tateProfinite (homRep A C) i` is by
    `ContinuousCohomology.tateProfinite_of_pos` the inflation *colimit* of the
    discrete finite layers `Ĥⁱ(G/U, Hom(A,C)^U)`, hence discrete; no separate
    theorem is stated.

* **(b)** The cup-with-`inv` duality pairing induces a **continuous**
  homomorphism `θᵢ : Ĥⁱ(G,Hom(A,C)) → Ĥ²⁻ⁱ(G,A)^∨` (Pontryagin dual) for every
  `i`, with regimes compact→compact (`i ≤ 0`), discrete→discrete (`i ≥ 2`),
  discrete→profinite (`i = 1`). **This part is not scaffolded here**: `θᵢ` is
  built from the profinite Tate cup pairing `cor:profinite-cup-pairing`
  (`ContinuousCohomology`), which is *not yet on `main`* — it is the subject of the
  open scaffold task `profinite-cup-1-2`. Fabricating `θᵢ` (a `sorry`-typed map
  out of nothing) would violate the SOURCE.md faithfulness rule against
  placeholder objects, so it is deferred to the follow-up scaffold task
  `dual-1-1` (`depends_on` `profinite-cup-1-2`).

## r6 precision (`dual:topological-pairing`)

The finite-layer group `Ĥⁱ(G/U, Hom(A,C)^U)` need **not be finite**: it is the
Tate cohomology of the *finite* group `G/U` acting on the *compact* module
`Hom(A,C)^U = Hom_ℤ(A, C^U)`, hence compact of bounded exponent (annihilated by
`#(G/U)`) and profinite, but the coefficient module `C^U` is compact and in
general **not** finitely generated, so the finiteness statement of
`profinite-cohom:topology`(i) — which requires *finitely generated* coefficients —
does **not** apply. This is why the `i ≤ 0` profiniteness of `Ĥⁱ(G,Hom(A,C))` is
stated *directly* (`tateProfinite_homRep_profinite`) rather than via
`ContinuousCohomology.tateProfiniteProfiniteGrp`, whose hypothesis
`Module.Finite ℤ` fails for `Hom(A,C)`. By contrast the `A`-side layer
`Ĥ²⁻ⁱ(G/U, A^U)` *is* finite via `profinite-cohom:topology`(i)
(`ContinuousCohomology.finite_tateProfiniteLayer`), because `A` is finitely
generated. (When `A` is `ℤ`-free the `Hom` layers are finite too, by
`cf:nakayama-tate-profinite`; see `dual:topology-redundant`.)

## Reuse

* `Hom_ℤ(A,C)` : `Rep.ihom` (Mathlib) — not redefined.
* Level-compact structure : `ClassFieldTheory.IsLevelCompact` (`cf:level-compact`).
* Formation module : `ClassFieldTheory.FormationModule` (`cf:axioms`).
* Profinite Tate cohomology : `ContinuousCohomology.tateProfinite`
  (`profinite-cohom:tate-profinite`).
* Profinite groups : Mathlib `ProfiniteGrp`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ClassFieldTheory ContinuousCohomology
open scoped TensorProduct

namespace TateCohomology

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### Scaffold of the level-compact construction for `Hom(A,C)`

Blueprint `dual:topological-pairing`(a).  The proof of level-compactness of
`Hom(A,C)` is a per-layer topology construction, set up here and reduced to four
field lemmas discharged by the proof children `dual-3-1-{2,3,4}`.

The shared data:

* `homRepFix A hA : OpenNormalSubgroup G` — an open normal `V ⊴ G` acting
  trivially on `A`, from `exists_openNormal_fixed` (needs `IsDiscrete A` and
  `Module.Finite ℤ A`).
* `homRepGen A : Fin (homRepRank A) → A` — a finite generating family of `A`
  from `Module.Finite ℤ A`.
* `homRepW A hA U := U ⊓ V` — the layer used to receive `f aᵢ`; for `f` a
  `U`-fixed hom and `w ∈ W`, `w` acts trivially on `A` (via `V`) and fixes `f`
  (via `U`), so `f aᵢ ∈ C^W` (`homRep_layer_apply_mem`).
* `homRepEv A C hA U : Hom(A,C)^U →+ (Fin r → C^W)`, `f ↦ (f aᵢ)ᵢ` — an
  **injective** additive evaluation embedding (`homRepEv_injective`).
* `homRepLayerTopology` — the per-layer topology, induced along `homRepEv` from
  the product of the compact layers `hC.topology W`. -/

/-- The `A.hV2`/`C.hV2`-pinned linear-map type underlying the internal-hom
carrier `↑(homRep A C)`.  Writing this out with the `Rep`'s own module instances
`A.hV2`, `C.hV2` (rather than the bare `↑A →ₗ[ℤ] ↑C`, which `Module ℤ`
typeclass search resolves via `AddCommGroup.toIntModule`) avoids the `Module ℤ`
diamond, so `f.1 : homRepLM A C` typechecks and function application is available.
This is the same diamond navigated in `ContinuousCohomology.finite_tateProfiniteLayer`. -/
abbrev homRepLM (A C : Rep ℤ G) :=
  @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) ↑A ↑C _ _ A.hV2 C.hV2

/-- Apply an element `f` of the internal-hom carrier `↑(homRep A C)` to `a : ↑A`,
viewing `f` as the `A.hV2`/`C.hV2`-pinned linear map `homRepLM A C` it
definitionally is (so `FunLike` application is available without the `Module ℤ`
diamond). -/
@[implicit_reducible]
noncomputable def homRepApply (A C : Rep ℤ G) (f : ↑(homRep A C)) (a : ↑A) : ↑C :=
  DFunLike.coe (F := homRepLM A C) f a

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The `ρ`-action of the internal hom expressed through `homRepApply`
(`Rep.ihom_obj_ρ_apply` at the element level): `(g · f)(a) = g · f(g⁻¹ · a)`. -/
@[simp] theorem homRepApply_rho (A C : Rep ℤ G) (g : G) (f : ↑(homRep A C)) (a : ↑A) :
    homRepApply A C (((Rep.ihom A).obj C).ρ g f) a
      = C.ρ g (homRepApply A C f (A.ρ g⁻¹ a)) := by
  simp only [homRepApply]; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp] theorem homRepApply_add (A C : Rep ℤ G) (f f' : ↑(homRep A C)) (a : ↑A) :
    homRepApply A C (f + f') a = homRepApply A C f a + homRepApply A C f' a := by
  simp only [homRepApply]; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp] theorem homRepApply_zero (A C : Rep ℤ G) (a : ↑A) :
    homRepApply A C (0 : ↑(homRep A C)) a = 0 := by
  simp only [homRepApply]; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Argument-additivity of `homRepApply` over a finite sum (`map_sum` at the
`homRepApply` spelling). -/
@[simp] theorem homRepApply_argSum {ι : Type*} (A C : Rep ℤ G) (f : ↑(homRep A C)) (s : Finset ι)
    (a : ι → ↑A) :
    homRepApply A C f (∑ i ∈ s, a i) = ∑ i ∈ s, homRepApply A C f (a i) :=
  map_sum (G := homRepLM A C) f a s

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Argument-`ℤ`-homogeneity of `homRepApply` (`map_zsmul` at the `homRepApply`
spelling). -/
@[simp] theorem homRepApply_argZsmul (A C : Rep ℤ G) (f : ↑(homRep A C)) (n : ℤ) (a : ↑A) :
    homRepApply A C f (n • a) = n • homRepApply A C f a :=
  map_zsmul (F := homRepLM A C) f n a

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The `A.hV2`-pinned `Module.Finite` instance on `A` needed by
`exists_openNormal_fixed` (whose `[Module.Finite k A.V]` is over `A.hV2`).
Transported from the ambient `[Module.Finite ℤ A]` across the `Subsingleton
(Module ℤ ↑A)` diamond. -/
theorem homRep_finite_hV2 (A : Rep ℤ G) [Module.Finite ℤ A] :
    @Module.Finite ℤ ↑A _ _ A.hV2 := by
  convert (inferInstance : Module.Finite ℤ A) using 2

/-- An open normal subgroup `V ⊴ G` acting trivially on the discrete finitely
generated module `A` (`exists_openNormal_fixed`). -/
-- blueprint.tex dual:topological-pairing (a) (open normal V acting trivially on A)
noncomputable def homRepFix (A : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A) :
    OpenNormalSubgroup G :=
  haveI := homRep_finite_hV2 A
  (exists_openNormal_fixed (A := A) hA).choose

/-- `homRepFix A hA` acts trivially on `A`. -/
theorem homRepFix_spec (A : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A)
    (a : A) (g : ((homRepFix A hA : OpenNormalSubgroup G) : Subgroup G)) :
    A.ρ g a = a := by
  -- the spec lemma is the one place where the chosen witness is unfolded, through the
  -- equation lemma `homRepFix.eq_1` (a propositional rewrite, not a defeq step)
  have := homRep_finite_hV2 A
  revert g
  rw [homRepFix]
  intro g
  exact (exists_openNormal_fixed (A := A) hA).choose_spec a g

/-- A finite generating set of `A` (from `Module.Finite ℤ A`), over `A.hV2`. -/
noncomputable def homRepGenSet (A : Rep ℤ G) [Module.Finite ℤ A] : Finset ↑A :=
  (homRep_finite_hV2 A).fg_top.choose

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem homRepGenSet_span (A : Rep ℤ G) [Module.Finite ℤ A] :
    @Submodule.span ℤ ↑A _ _ A.hV2 (homRepGenSet A) = ⊤ :=
  (homRep_finite_hV2 A).fg_top.choose_spec

/-- The number `r` of generators of `A`. -/
@[implicit_reducible]
noncomputable def homRepRank (A : Rep ℤ G) [Module.Finite ℤ A] : ℕ :=
  (homRepGenSet A).card

/-- The generating family `a₁,…,a_r : A` indexed by `Fin r`. -/
-- blueprint.tex dual:topological-pairing (a) (generators a₁,…,a_r of A)
@[implicit_reducible]
noncomputable def homRepGen (A : Rep ℤ G) [Module.Finite ℤ A] :
    Fin (homRepRank A) → ↑A :=
  fun i => ((homRepGenSet A).equivFin.symm i : ↑A)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem range_homRepGen (A : Rep ℤ G) [Module.Finite ℤ A] :
    Set.range (homRepGen A) = (homRepGenSet A : Set ↑A) := by
  ext x
  simp only [homRepGen, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((homRepGenSet A).equivFin.symm i).property
  · intro hx
    exact ⟨(homRepGenSet A).equivFin ⟨x, hx⟩, by simp⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem homRepGen_span (A : Rep ℤ G) [Module.Finite ℤ A] :
    @Submodule.span ℤ ↑A _ _ A.hV2 (Set.range (homRepGen A)) = ⊤ := by
  rw [range_homRepGen]; exact homRepGenSet_span A

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Every element of `A` is a ℤ-combination of the generators `a₁,…,a_r`, using the
canonical (group) `zsmul` ℤ-action.  Stated over the default `Module ℤ ↑A` instance
(`AddCommGroup.toIntModule`, i.e. `zsmul`), obtained from the `A.hV2`-pinned
`homRepGen_span` via `Subsingleton (Module ℤ ↑A)`; this avoids the `Module ℤ`
diamond in downstream `map_zsmul` bookkeeping. -/
theorem homRepGen_repr (A : Rep ℤ G) [Module.Finite ℤ A] (a : ↑A) :
    ∃ c : Fin (homRepRank A) → ℤ, ∑ i, c i • homRepGen A i = a := by
  have hspan : Submodule.span ℤ (Set.range (homRepGen A)) = ⊤ := by
    have h2 := homRepGen_span A
    have hmod : A.hV2 = (inferInstance : Module ℤ ↑A) := Subsingleton.elim _ _
    rwa [hmod] at h2
  have hmem : a ∈ Submodule.span ℤ (Set.range (homRepGen A)) := hspan.ge Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  -- The statement's `•` is the raw `ZSMul` action on `A` (since the rc3 bump); the span lemma
  -- produces the `Module ℤ` action. They agree pointwise (`Int.cast_smul_eq_zsmul`).
  refine ⟨c, ?_⟩
  rw [← hc]
  exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℤ (c i) (homRepGen A i)).symm

/-- The layer `W := U ⊓ V` used to receive the values `f aᵢ`. -/
@[implicit_reducible]
noncomputable def homRepW (A : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A)
    (U : OpenSubgroup G) : OpenSubgroup G :=
  U ⊓ (homRepFix A hA).toOpenSubgroup

/-- **Layer membership of the evaluations** (`dual:topological-pairing`(a)).
For a `U`-fixed hom `f ∈ Hom(A,C)^U` and `W := U ⊓ V`, each value `f aᵢ` lies in
`C^W`: for `w ∈ W ⊆ V` the element `w⁻¹` fixes `aᵢ` (V acts trivially on `A`),
and `f` being `U`-fixed gives `C.ρ w (f aᵢ) = f aᵢ`. -/
-- blueprint.tex dual:topological-pairing (a) (f aᵢ ∈ C^W)
theorem homRep_layer_apply_mem (A C : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A)
    (U : OpenSubgroup G) (f : invSub (homRep A C) U) (i : Fin (homRepRank A)) :
    homRepApply A C f.val (homRepGen A i)
      ∈ invSub C (homRepW A hA U) := by
  rw [mem_invSub]
  intro w
  obtain ⟨hwU, hwV⟩ := OpenSubgroup.mem_inf.mp w.property
  -- `f` is `U`-fixed: `(homRep A C).ρ w f = f`.
  have hf := (mem_invSub.mp f.property) ⟨(w : G), hwU⟩
  have key := congrArg (fun z => homRepApply A C z (homRepGen A i)) hf
  simp only [homRepApply_rho] at key
  -- `w⁻¹ ∈ V` fixes the generator `aᵢ`.
  have htriv : A.ρ ((w : G)⁻¹) (homRepGen A i) = homRepGen A i :=
    homRepFix_spec A hA (homRepGen A i)
      ⟨(w : G)⁻¹, ((homRepFix A hA : OpenNormalSubgroup G) : Subgroup G).inv_mem hwV⟩
  rw [htriv] at key
  exact key

/-- **The per-layer evaluation embedding** `ev_U : Hom(A,C)^U →+ (Fin r → C^W)`,
`f ↦ (f aᵢ)ᵢ` (`dual:topological-pairing`(a)).  Additive, and **injective**
because the `aᵢ` generate `A` and `f` is linear (`homRepEv_injective`). -/
-- blueprint.tex dual:topological-pairing (a) (evaluation embedding ev_U)
@[implicit_reducible]
noncomputable def homRepEv (A C : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A)
    (U : OpenSubgroup G) :
    invSub (homRep A C) U →+ (Fin (homRepRank A) → invSub C (homRepW A hA U)) where
  toFun f := fun i =>
    ⟨homRepApply A C f.val (homRepGen A i),
      homRep_layer_apply_mem A C hA U f i⟩
  map_zero' := by
    funext i; exact Subtype.ext (by simp)
  map_add' f g := by
    funext i; exact Subtype.ext (by simp)

@[simp]
theorem homRepEv_apply_coe (A C : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A)
    (U : OpenSubgroup G) (f : invSub (homRep A C) U) (i : Fin (homRepRank A)) :
    ((homRepEv A C hA U f i : invSub C (homRepW A hA U)) : C)
      = homRepApply A C f.val (homRepGen A i) :=
  rfl

/-- The evaluation embedding is injective: two `U`-fixed homs agreeing on the
generators `aᵢ` agree everywhere. -/
-- blueprint.tex dual:topological-pairing (a) (ev_U injective)
theorem homRepEv_injective (A C : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A)
    (U : OpenSubgroup G) : Function.Injective (homRepEv A C hA U) := by
  intro f g h
  -- The per-generator equalities `f aᵢ = g aᵢ` (from `ev f = ev g`); `homRepGen`
  -- spans `A`, so `f.1 = g.1` by `LinearMap.ext_on_range`.  The final `ext_on_range`
  -- step is applied with the `Module ℤ` instance fully `@`-pinned to `A.hV2`/`C.hV2`
  -- (the internal-hom carrier's module) to avoid the `AddCommGroup.toIntModule` diamond.
  have hEq : ∀ i, homRepApply A C f.val (homRepGen A i)
      = homRepApply A C g.val (homRepGen A i) :=
    fun i => Subtype.ext_iff.mp (congr_fun h i)
  -- `homRepGen` spans `A`, so equality on the generators forces `f.1 = g.1`.
  -- `homRepApply _ _ f.1 a` is by definition `DFunLike.coe (F := homRepLM A C) f.1 a`,
  -- and `↑(homRep A C)` is defeq to the `A.hV2`/`C.hV2`-pinned `homRepLM A C`, so the
  -- per-generator equalities `hEq` feed directly into `LinearMap.ext_on_range`.
  have key : (f.val : homRepLM A C) = (g.val : homRepLM A C) :=
    @LinearMap.ext_on_range ℤ ℤ ↑A ↑C _ _ A.hV2 _ _ C.hV2 (RingHom.id ℤ)
      (Fin (homRepRank A)) (homRepGen A) f.val g.val (homRepGen_span A) hEq
  exact Subtype.ext key

/-- **The per-layer topology on `Hom(A,C)^U`** (`dual:topological-pairing`(a)):
the topology induced along the injective evaluation embedding `homRepEv` from the
product of the compact layers `C^W` (`hC.topology W`, `W := U ⊓ V`). -/
-- blueprint.tex dual:topological-pairing (a) (induced per-layer topology)
@[reducible] noncomputable def homRepLayerTopology (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) (U : OpenSubgroup G) :
    TopologicalSpace (invSub (homRep A C) U) :=
  TopologicalSpace.induced (homRepEv A C hA U)
    (@Pi.topologicalSpace (Fin (homRepRank A)) (fun _ => invSub C (homRepW A hA U))
      (fun _ => hC.topology (homRepW A hA U)))

/-- **Continuity of the evaluation embedding** for the induced per-layer topology
(`dual:topological-pairing`(a)).  Under `homRepLayerTopology` — the topology of the
*actual* level-compact structure on `Hom(A,C)` (`homRep_isLevelCompact` sets
`IsLevelCompact.topology := homRepLayerTopology`) — the evaluation embedding
`homRepEv : Hom(A,C)^U → ∏ᵢ C^W` is continuous, being the domain map of the induced
topology (`continuous_induced_dom`).

This is the continuity guarantee that a *free* `hlc : IsLevelCompact (homRep A C)`
does **not** provide: `IsLevelCompact` only guarantees `continuous_sigmaMap` (the
finite G/U-action is continuous), never continuity of evaluation at A-points.
Downstream finite-layer cup-cochain continuity (`finiteLayerCupChar_continuous`,
child `dual-1-3-1-1-1`) needs exactly this lemma, so it must be threaded through the
specific `homRepLayerTopology` rather than a free `hlc.topology`. -/
-- blueprint.tex dual:topological-pairing (a) (evaluation embedding is continuous)
theorem continuous_homRepEv (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) (U : OpenSubgroup G) :
    @Continuous _ _ (homRepLayerTopology A C hA hC U)
      (@Pi.topologicalSpace (Fin (homRepRank A)) (fun _ => invSub C (homRepW A hA U))
        (fun _ => hC.topology (homRepW A hA U)))
      (homRepEv A C hA U) := by
  let tPi : TopologicalSpace (Fin (homRepRank A) → invSub C (homRepW A hA U)) :=
    @Pi.topologicalSpace (Fin (homRepRank A)) (fun _ => invSub C (homRepW A hA U))
      (fun _ => hC.topology (homRepW A hA U))
  let tDom : TopologicalSpace (invSub (homRep A C) U) := homRepLayerTopology A C hA hC U
  exact continuous_iff_le_induced.2 le_rfl

/-- **Continuity of per-generator evaluation** (`dual:topological-pairing`(a)).
For each generator index `i`, the map `f ↦ f aᵢ : Hom(A,C)^U → C^W` is continuous
for `homRepLayerTopology` into the compact layer `C^W` (`hC.topology W`), by
composing `continuous_homRepEv` with the `i`-th coordinate projection. This is the
form in which the finite-layer cochain maps (built from `evalPairing`, whose
components evaluate a hom at the generators) consume evaluation continuity. -/
-- blueprint.tex dual:topological-pairing (a) (per-generator evaluation continuous)
theorem continuous_homRepEv_coord (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) (U : OpenSubgroup G)
    (i : Fin (homRepRank A)) :
    @Continuous _ _ (homRepLayerTopology A C hA hC U) (hC.topology (homRepW A hA U))
      (fun f => homRepEv A C hA U f i) := by
  let tDom : TopologicalSpace (invSub (homRep A C) U) := homRepLayerTopology A C hA hC U
  let tCod : TopologicalSpace (invSub C (homRepW A hA U)) := hC.topology (homRepW A hA U)
  let tPi : TopologicalSpace (Fin (homRepRank A) → invSub C (homRepW A hA U)) :=
    @Pi.topologicalSpace (Fin (homRepRank A)) (fun _ => invSub C (homRepW A hA U))
      (fun _ => hC.topology (homRepW A hA U))
  exact (continuous_apply i).comp (continuous_homRepEv A C hA hC U)

/-- **Conjugation stability of the layer `W = U ⊓ V`** (`dual:topological-pairing`(a)).
For `u ∈ U`, conjugation by `u` preserves `W = U ⊓ V`: the `U`-part because `U` is a
subgroup containing `u`, the `V`-part because `V = homRepFix` is an *open normal*
subgroup.  This is exactly the hypothesis needed to view `C.ρ u` as the level map
`sigmaMap C u : C^W → C^W` (`cf:level-compact`), landing in the *same* layer. -/
-- blueprint.tex dual:topological-pairing (a) (u ∈ U conjugates W = U ⊓ V into itself)
theorem homRepW_conj_mem (A : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A)
    (U : OpenSubgroup G) {u : G} (hu : u ∈ U) :
    ∀ v : G, v ∈ homRepW A hA U → u⁻¹ * v * u ∈ homRepW A hA U := by
  intro v hv
  rw [homRepW, OpenSubgroup.mem_inf] at hv ⊢
  obtain ⟨hvU, hvV⟩ := hv
  refine ⟨U.mul_mem (U.mul_mem (U.inv_mem hu) hvU) hu, ?_⟩
  -- `V = homRepFix` is normal, so `u⁻¹ v u = u⁻¹ v (u⁻¹)⁻¹ ∈ V`.
  have hnorm : ((homRepFix A hA).toSubgroup).Normal := (homRepFix A hA).isNormal'
  have hconj : u⁻¹ * v * (u⁻¹)⁻¹ ∈ (homRepFix A hA).toSubgroup :=
    hnorm.conj_mem v hvV u⁻¹
  simpa using hconj

/-- **The equation set carving out `range ev_U`** (`dual:topological-pairing`(a)).
A tuple `c = (cᵢ) ∈ (C^W)^r` lies in the range of `homRepEv` iff it satisfies:

* **(linear relations)** for every ℤ-combination `∑ᵢ nᵢ aᵢ = 0` among the
  generators `aᵢ = homRepGen A i`, one has `∑ᵢ nᵢ cᵢ = 0` — so the `cᵢ` define a
  well-defined ℤ-linear `f : A → C` with `f aᵢ = cᵢ`; and
* **(U-equivariance)** for each `u ∈ U`, index `i`, and coefficients `m` with
  `A.ρ u⁻¹ aᵢ = ∑ⱼ mⱼ aⱼ`, the reconstructed `f` is `U`-fixed on `aᵢ`, i.e.
  `C.ρ u (∑ⱼ mⱼ cⱼ) = cᵢ`, expressed through the *same-layer* level map
  `sigmaMap C u` (well-typed by `homRepW_conj_mem`).

Each clause is a *closed* condition in the compact product topology; see
`homRepEv_isClosed_set`, and `homRepEv_range_eq` for the identification with the
range. -/
-- blueprint.tex dual:topological-pairing (a) (linear-relation + U-equivariance equations)
@[implicit_reducible]
noncomputable def homRepEvSet (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (U : OpenSubgroup G) :
    Set (Fin (homRepRank A) → invSub C (homRepW A hA U)) :=
  { c |
    (∀ n : Fin (homRepRank A) → ℤ,
        (∑ i, n i • homRepGen A i) = 0 → (∑ i, n i • c i) = 0) ∧
    (∀ (u : U) (i : Fin (homRepRank A)) (m : Fin (homRepRank A) → ℤ),
        A.ρ (u : G)⁻¹ (homRepGen A i) = (∑ j, m j • homRepGen A j) →
        sigmaMap C (u : G) (homRepW_conj_mem A hA U u.property) (∑ j, m j • c j) = c i) }

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Lifting along the generators**: values `cᵢ ∈ C` satisfying every ℤ-linear relation of
the generators `aᵢ = homRepGen A i` (`∑ nᵢ aᵢ = 0 → ∑ nᵢ cᵢ = 0`, raw `ZSMul` action) are the
images of the generators under a ℤ-linear map `A → C`.  Extracted from `homRepEv_range_eq`
(backward direction). -/
theorem homRepGen_exists_lift (A : Rep ℤ G) [Module.Finite ℤ A] {C : Type*} [AddCommGroup C]
    (c : Fin (homRepRank A) → C)
    (hrel : ∀ n : Fin (homRepRank A) → ℤ,
      (∑ i, n i • homRepGen A i) = 0 → (∑ i, n i • c i) = 0) :
    ∃ f₀ : ↑A →ₗ[ℤ] C, ∀ i, f₀ (homRepGen A i) = c i := by
  have hspan : Submodule.span ℤ (Set.range (homRepGen A)) = ⊤ := by
    have h2 := homRepGen_span A
    have hmod : A.hV2 = (inferInstance : Module ℤ ↑A) := Subsingleton.elim _ _
    rwa [hmod] at h2
  set φ : (Fin (homRepRank A) → ℤ) →ₗ[ℤ] ↑A :=
    Fintype.linearCombination ℤ (homRepGen A) with hφ
  set g : (Fin (homRepRank A) → ℤ) →ₗ[ℤ] C := Fintype.linearCombination ℤ c with hg
  have hsurj : Function.Surjective φ := by
    rw [hφ]
    exact (span_range_eq_top_iff_surjective_fintypeLinearCombination ℤ
      (homRepGen A)).mp hspan
  have hle : LinearMap.ker φ ≤ LinearMap.ker g := by
    intro n hn
    rw [LinearMap.mem_ker] at hn ⊢
    rw [hφ, Fintype.linearCombination_apply] at hn
    rw [hg, Fintype.linearCombination_apply]
    -- `hrel` uses the raw `ZSMul` action, `hn` and the goal the `Module ℤ` action
    -- (they agree: `Int.cast_smul_eq_zsmul`).
    have h0 := hrel n (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using hn)
    simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h0
  refine ⟨(Submodule.liftQ (LinearMap.ker φ) g hle).comp
    (φ.quotKerEquivOfSurjective hsurj).symm.toLinearMap, fun i => ?_⟩
  have h : (Submodule.liftQ (LinearMap.ker φ) g hle).comp
      (φ.quotKerEquivOfSurjective hsurj).symm.toLinearMap (φ (Pi.single i 1))
        = g (Pi.single i 1) := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  -- `1 • x = x` for the `Module ℤ` action produced by `linearCombination`: a bare
  -- `rw [one_smul]` would synthesize the default `MulAction ℤ _` and fail to match, so
  -- the `A.hV2`-pinned action is named explicitly.
  have h1 : φ (Pi.single i 1) = homRepGen A i := by
    rw [hφ, Fintype.linearCombination_apply_single,
      @one_smul ℤ _ _ (@Module.toDistribMulAction ℤ _ _ _ A.hV2).toMulAction]
  have h2 : g (Pi.single i 1) = c i := by
    rw [hg, Fintype.linearCombination_apply_single, one_smul]
  rw [← h1, h, h2]

-- Long proof (≈70 tactic lines, was ≈110 before the extraction below), the three questions.
-- Necessary? Yes: two genuinely different directions — forward checks both clauses of
-- `homRepEvSet` on `ev f` (≈30 lines, mostly `map_sum`/`map_zsmul` through the hV2-pinned
-- carrier), backward assembles a `U`-fixed element of the internal hom from the values.
-- A lemma to extract? Done: the linear-algebra core of the backward direction (lifting values
-- along a spanning family that respect its relations) is now `homRepGen_exists_lift`; what is
-- left builds `fLM` with `A.hV2`/`C.hV2` pinned by hand (the internal-hom `Module ℤ` diamond)
-- and checks `U`-equivariance on the generators. Suboptimal or circular? No.
/-- **The range of `homRepEv` is the equation set** (`dual:topological-pairing`(a)).
Forward: `f U`-fixed and linear forces both clauses on `c = ev f`.  Backward: the
linear-relation clause reconstructs a well-defined ℤ-linear `f : A → C` with
`f aᵢ = cᵢ` (the `aᵢ` span `A`, `homRepGen_span`), and the `U`-equivariance clause
makes `f` a `U`-fixed element of `homRep A C`, so `c = ev f`. -/
-- blueprint.tex dual:topological-pairing (a) (range ev_U = defining-equation set)
theorem homRepEv_range_eq (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (U : OpenSubgroup G) :
    Set.range (homRepEv A C hA U) = homRepEvSet A C hA U := by
  ext c
  constructor
  · -- Forward: `c = ev f` satisfies both clauses.
    rintro ⟨f, rfl⟩
    set F : ↑A →+ ↑C := (f.val : homRepLM A C).toAddMonoidHom with hF
    have hap : ∀ x, homRepApply A C f.val x = F x := fun x =>
      (congrFun (LinearMap.toAddMonoidHom_coe (f.val : homRepLM A C)) x).symm
    refine ⟨?_, ?_⟩
    · -- linear relations
      intro n hn
      rw [← ZeroMemClass.coe_eq_zero]
      push_cast
      simp only [homRepEv_apply_coe, hap]
      have hs : (∑ i, n i • F (homRepGen A i)) = F (∑ i, n i • homRepGen A i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => (map_zsmul F (n i) (homRepGen A i)).symm)
      rw [hs, hn, map_zero]
    · -- U-equivariance
      intro u i m hmeq
      apply Subtype.ext
      rw [sigmaMap_apply]
      push_cast
      simp only [homRepEv_apply_coe, hap]
      have hf := (mem_invSub.mp f.property) u
      have key := congrArg (fun z => homRepApply A C z (homRepGen A i)) hf
      simp only [homRepApply_rho, hap] at key
      have hs : (∑ j, m j • F (homRepGen A j))
          = F (A.ρ (u : G)⁻¹ (homRepGen A i)) := by
        rw [hmeq, map_sum]
        exact Finset.sum_congr rfl (fun j _ => (map_zsmul F (m j) (homRepGen A j)).symm)
      rw [hs]; exact key
  · -- Backward: reconstruct a `U`-fixed hom `f` with `f aᵢ = cᵢ`.
    intro hset
    obtain ⟨hrel, hequivC⟩ := hset
    obtain ⟨f₀, hfa⟩ := homRepGen_exists_lift A
      (fun i => ((c i : invSub C (homRepW A hA U)) : C)) (fun n hn => by
        have h0 := congrArg Subtype.val (hrel n hn)
        push_cast at h0
        exact h0)
    let F₀ : ↑A →+ ↑C := f₀.toAddMonoidHom
    let fLM : ↑(homRep A C) :=
      @LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) ↑A ↑C _ _ A.hV2 C.hV2
        (@AddHom.mk ↑A ↑C _ _ (fun a => F₀ a) F₀.map_add)
        (by
          intro r x
          have h := @map_intCast_smul ↑A ↑C _ _ _ _ _
            F₀ ℤ ℤ _ _ A.hV2 C.hV2 r x
          simpa using h)
    have hapL : ∀ x, homRepApply A C fLM x = f₀ x := fun _ => by
      simp only [homRepApply, fLM, F₀, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.toAddMonoidHom_coe]
    have hfix : fLM ∈ invSub (homRep A C) U := by
      rw [mem_invSub]
      intro u
      have hgen : ∀ i, homRepApply A C ((homRep A C).ρ (u : G) fLM) (homRepGen A i)
          = homRepApply A C fLM (homRepGen A i) := by
        intro i
        rw [homRepApply_rho, hapL, hapL]
        obtain ⟨m, hm⟩ := homRepGen_repr A (A.ρ (u : G)⁻¹ (homRepGen A i))
        rw [← hm, map_sum]
        -- the `•` inside `f₀ (…)` is the raw `ZSMul` action (statement of `homRepGen_repr`)
        simp only [map_zsmul, hfa]
        have hequiv := hequivC u i m hm.symm
        have hc2 := congrArg (fun z : invSub C (homRepW A hA U) => (z : C)) hequiv
        rw [sigmaMap_apply] at hc2
        push_cast at hc2
        simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using hc2
      have key : ((homRep A C).ρ (u : G) fLM : homRepLM A C) = (fLM : homRepLM A C) :=
        @LinearMap.ext_on_range ℤ ℤ ↑A ↑C _ _ A.hV2 _ _ C.hV2 (RingHom.id ℤ)
          (Fin (homRepRank A)) (homRepGen A) _ _ (homRepGen_span A) hgen
      exact key
    refine ⟨⟨fLM, hfix⟩, ?_⟩
    funext i
    apply Subtype.ext
    rw [homRepEv_apply_coe]
    exact hfa i

/-- An implication with a fixed premise `P` into a closed condition is closed: the set
`{x | P → s x}` is `{x | s x}` (if `P`) or `univ` (if `¬P`).  Extracted from
`homRepEv_isClosed_set`, whose two clauses are intersections of such sets. -/
theorem isClosed_setOf_imp {X : Type*} [TopologicalSpace X] (P : Prop) {s : X → Prop}
    (hs : IsClosed {x | s x}) : IsClosed {x | P → s x} := by
  by_cases hP : P
  · simpa only [hP, forall_const] using hs
  · simpa only [hP, false_implies, Set.ofPred_true] using isClosed_univ

-- Long proof (≈40 tactic lines, was ≈60 before the extraction of `isClosed_setOf_imp`, which
-- replaced four copies of the "implication with a fixed premise is the equalizer or `univ`"
-- case split). The rest is the explicit `τC`/`τπ` instance setup the goal's `@`-topologies
-- force and one `isClosed_eq` per clause. Not suboptimal, not circular.
/-- **The equation set is closed** (`dual:topological-pairing`(a)) in the compact
product `(C^W)^r` (`τπ := Pi (hC.topology W)`).  Each defining equation equalizes
two continuous maps into the Hausdorff topological group `C^W` (`hC.t2Space`,
`hC.topologicalAddGroup`): coordinate projections (`continuous_apply`), integer
scalar multiples and finite sums (continuous in a topological add group), and the
`C.ρ u`-parts via `hC.continuous_sigmaMap`.  `homRepEvSet` is the intersection of
these closed equalizers, hence closed. -/
-- blueprint.tex dual:topological-pairing (a) (defining equations are closed conditions)
theorem homRepEv_isClosed_set (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) (U : OpenSubgroup G) :
    @IsClosed _
      (@Pi.topologicalSpace (Fin (homRepRank A))
        (fun _ => invSub C (homRepW A hA U)) (fun _ => hC.topology (homRepW A hA U)))
      (homRepEvSet A C hA U) := by
  classical
  -- Keep the compact-layer topology `τC`, its `T2`/topological-add-group
  -- structure, and the product topology `τπ` in scope so the continuity lemmas
  -- (`continuous_apply`, `continuous_zsmul`, `continuous_finset_sum`,
  -- `hC.continuous_sigmaMap`) and `isClosed_eq` fire against the intended
  -- instances supplied explicitly in the goal.
  let τC : TopologicalSpace (invSub C (homRepW A hA U)) := hC.topology (homRepW A hA U)
  have hT2 : @T2Space _ τC := hC.t2Space (homRepW A hA U)
  have hTG : @IsTopologicalAddGroup _ τC _ := hC.topologicalAddGroup (homRepW A hA U)
  let τπ : TopologicalSpace (Fin (homRepRank A) → invSub C (homRepW A hA U)) :=
    @Pi.topologicalSpace _ _ (fun _ => τC)
  change @IsClosed _ τπ (homRepEvSet A C hA U)
  rw [homRepEvSet, Set.ofPred_and]
  refine IsClosed.inter ?_ ?_
  · -- **Relation clause**: `⋂ n, {c | (∑ nᵢ aᵢ = 0) → (∑ nᵢ cᵢ = 0)}`, each an
    -- implication with a fixed premise into the equalizer `{c | ∑ nᵢ cᵢ = 0}`.
    rw [Set.ofPred_forall]
    refine isClosed_iInter (fun n => isClosed_setOf_imp _ ?_)
    exact isClosed_eq
      (continuous_finsetSum _ (fun i _ => (continuous_zsmul (n i)).comp (continuous_apply i)))
      continuous_const
  · -- **U-equivariance clause**: `⋂ u i m, {c | hyp → sigmaMap … = cᵢ}`, each an
    -- implication with a fixed premise into an equalizer of continuous maps into `C^W`.
    rw [Set.ofPred_forall]; refine isClosed_iInter (fun u => ?_)
    rw [Set.ofPred_forall]; refine isClosed_iInter (fun i => ?_)
    rw [Set.ofPred_forall]; refine isClosed_iInter (fun m => isClosed_setOf_imp _ ?_)
    exact isClosed_eq
      ((hC.continuous_sigmaMap (homRepW A hA U) (homRepW A hA U) (u : G)
          (homRepW_conj_mem A hA U u.property)).comp
        (continuous_finsetSum _ (fun j _ => (continuous_zsmul (m j)).comp (continuous_apply j))))
      (continuous_apply i)

/-- **CompactSpace field** of `IsLevelCompact (homRep A C)`
(`dual:topological-pairing`(a)): each layer `Hom(A,C)^U` is compact, being the
closed image of `homRepEv` in the compact product `(C^W)^r`. -/
-- blueprint.tex dual:topological-pairing (a) (layers Hom(A,C)^U compact)
theorem homRep_layer_compactSpace (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) :
    ∀ U : OpenSubgroup G, @CompactSpace _ (homRepLayerTopology A C hA hC U) := by
  intro U
  -- The compact layer topology on `C^W` (`W := U ⊓ V`) and the compact product
  -- topology on `(C^W)^r`.
  let τC : TopologicalSpace (invSub C (homRepW A hA U)) := hC.topology (homRepW A hA U)
  have : @CompactSpace _ τC := hC.compactSpace (homRepW A hA U)
  let τπ : TopologicalSpace (Fin (homRepRank A) → invSub C (homRepW A hA U)) :=
    Pi.topologicalSpace
  have : @CompactSpace _ τπ := Pi.compactSpace
  let τD : TopologicalSpace (invSub (homRep A C) U) := homRepLayerTopology A C hA hC U
  -- `ev_U` is an embedding for the induced topology (injective + inducing), and its
  -- image is closed in the compact product `(C^W)^r`, hence a closed embedding into a
  -- compact space — so `Hom(A,C)^U` is compact (`IsClosedEmbedding.compactSpace`).
  -- The closedness of the image (the linear-relation and `U`-equivariance equations
  -- carving out `range ev_U`) is discharged by the follow-up child `dual-3-1-2-1`.
  have hemb : Topology.IsClosedEmbedding (homRepEv A C hA U) :=
    { toIsInducing := ⟨rfl⟩
      injective := homRepEv_injective A C hA U
      isClosed_range := by
        -- `range ev_U` is the linear-relation + `U`-equivariance equation set
        -- (`homRepEv_range_eq`), which is closed in the compact product `(C^W)^r`
        -- (`homRepEv_isClosed_set`).
        rw [homRepEv_range_eq A C hA U]
        exact homRepEv_isClosed_set A C hA hC U }
  exact hemb.compactSpace

/-- **T2Space field** of `IsLevelCompact (homRep A C)`
(`dual:topological-pairing`(a)): each layer `Hom(A,C)^U` is Hausdorff, the induced
topology along the injective `homRepEv` into the Hausdorff product `(C^W)^r`. -/
-- blueprint.tex dual:topological-pairing (a) (layers Hom(A,C)^U Hausdorff)
theorem homRep_layer_t2Space (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) :
    ∀ U : OpenSubgroup G, @T2Space _ (homRepLayerTopology A C hA hC U) := by
  intro U
  -- The layer topology is induced along the injective additive embedding `homRepEv`
  -- from the product `(C^W)^r`, which is `T2` (`Pi.t2Space` from `hC.t2Space W`);
  -- an induced topology along an injective map into a `T2Space` is `T2`.
  let tW : TopologicalSpace (invSub C (homRepW A hA U)) := hC.topology (homRepW A hA U)
  let tPi : TopologicalSpace (Fin (homRepRank A) → invSub C (homRepW A hA U)) :=
    Pi.topologicalSpace
  let tU : TopologicalSpace (invSub (homRep A C) U) := homRepLayerTopology A C hA hC U
  have : T2Space (invSub C (homRepW A hA U)) := hC.t2Space (homRepW A hA U)
  have : T2Space (Fin (homRepRank A) → invSub C (homRepW A hA U)) := Pi.t2Space
  have hemb : Topology.IsEmbedding (homRepEv A C hA U) :=
    { eq_induced := rfl, injective := homRepEv_injective A C hA U }
  exact hemb.t2Space

/-- **IsTopologicalAddGroup field** of `IsLevelCompact (homRep A C)`
(`dual:topological-pairing`(a)): each layer `Hom(A,C)^U` is a topological additive
group, the group topology induced by the additive embedding `homRepEv` into the
topological group `(C^W)^r`. -/
-- blueprint.tex dual:topological-pairing (a) (layers Hom(A,C)^U topological groups)
theorem homRep_layer_topologicalAddGroup (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) :
    ∀ U : OpenSubgroup G, @IsTopologicalAddGroup _ (homRepLayerTopology A C hA hC U) _ := by
  intro U
  -- The additive embedding `homRepEv` induces the group topology from the product
  -- topological group `(C^W)^r` (`Pi.instIsTopologicalAddGroup` from
  -- `hC.topologicalAddGroup W`); `isTopologicalAddGroup_induced` transports it back.
  let tW : TopologicalSpace (invSub C (homRepW A hA U)) := hC.topology (homRepW A hA U)
  let tPi : TopologicalSpace (Fin (homRepRank A) → invSub C (homRepW A hA U)) :=
    Pi.topologicalSpace
  have : IsTopologicalAddGroup (invSub C (homRepW A hA U)) :=
    hC.topologicalAddGroup (homRepW A hA U)
  have : IsTopologicalAddGroup (Fin (homRepRank A) → invSub C (homRepW A hA U)) :=
    Pi.isTopologicalAddGroup
  exact isTopologicalAddGroup_induced (homRepEv A C hA U)

-- Long proof (≈60 tactic lines), the three questions. Necessary? Yes: continuity into the
-- induced (product-of-layers) topology is coordinatewise, and each coordinate must be rewritten
-- as a fixed ℤ-combination of `C`'s continuous layer maps (`hfun`, ≈25 lines, through the
-- hV2-pinned internal-hom carrier) before `continuous_finsetSum` applies. A lemma to extract?
-- The conjugation step `hσ'` (normality of `homRepFix`) is 8 lines used once; no reusable core
-- beyond what `homRepGen_repr` already provides. Suboptimal or circular? No.
-- The argument-linearity of `f` is taken through the `homRepApply_argSum`/`_argZsmul` API
-- lemmas (rather than unfolding `homRepApply` and running generic `map_sum`/`map_zsmul`,
-- which stall on `AddCommMonoid ?m` under `respectTransparency.types`).
/-- **continuous_sigmaMap field** of `IsLevelCompact (homRep A C)`
(`dual:topological-pairing`(a)): for `V' ⊆ σ U σ⁻¹` the action map
`σ : Hom(A,C)^U → Hom(A,C)^{V'}` is continuous, because those of `C` are
(`hC.continuous_sigmaMap`). -/
-- blueprint.tex dual:topological-pairing (a) (transition maps of Hom(A,C) continuous)
theorem homRep_continuous_sigmaMap (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) :
    ∀ (U V' : OpenSubgroup G) (σ : G) (hσ : ∀ v : G, v ∈ V' → σ⁻¹ * v * σ ∈ U),
      @Continuous _ _ (homRepLayerTopology A C hA hC U) (homRepLayerTopology A C hA hC V')
        (sigmaMap (homRep A C) σ hσ) := by
  intro U V' σ hσ
  -- The receiving layer `W(V') = V' ⊓ V` conjugates into `W(U) = U ⊓ V`: the `U`-part
  -- is `hσ`, and the `V`-part because `V = homRepFix A hA` is *normal* in `G`.
  have hσ' : ∀ w : G, w ∈ homRepW A hA V' → σ⁻¹ * w * σ ∈ homRepW A hA U := by
    intro w hw
    obtain ⟨hwV', hwV⟩ := OpenSubgroup.mem_inf.mp hw
    refine OpenSubgroup.mem_inf.mpr ⟨hσ w hwV', ?_⟩
    have hN := (homRepFix A hA).isNormal'
    have hconj : σ⁻¹ * w * σ ∈ (homRepFix A hA).toSubgroup := by
      simpa only [inv_inv] using hN.conj_mem w hwV σ⁻¹
    exact OpenSubgroup.mem_toSubgroup.mp hconj
  -- Install the per-layer topologies as instances so the standard `Continuous` API applies.
  let tU : TopologicalSpace (invSub (homRep A C) U) := homRepLayerTopology A C hA hC U
  let tWU : TopologicalSpace (invSub C (homRepW A hA U)) := hC.topology (homRepW A hA U)
  let tWV : TopologicalSpace (invSub C (homRepW A hA V')) := hC.topology (homRepW A hA V')
  have gWV : IsTopologicalAddGroup (invSub C (homRepW A hA V')) := hC.topologicalAddGroup _
  -- Continuity into the induced product target reduces to each coordinate `i`.
  refine continuous_induced_rng.mpr (continuous_pi (fun i => ?_))
  simp only [Function.comp_apply]
  -- Expand `A.ρ σ⁻¹ aᵢ` in the generating family `a₁,…,a_r` (they span `A`).
  obtain ⟨c, hc⟩ := homRepGen_repr A (A.ρ σ⁻¹ (homRepGen A i))
  -- The `i`-th coordinate of `ev_{V'} ∘ σ` is a fixed ℤ-combination of the continuous
  -- `C`-layer action maps `σ : C^{W(U)} → C^{W(V')}` post-composed with the coordinates
  -- of `ev_U`, hence continuous.
  have hfun :
      (fun f : invSub (homRep A C) U =>
          (homRepEv A C hA V') (sigmaMap (homRep A C) σ hσ f) i)
        = fun f => ∑ j, c j • (sigmaMap C σ hσ') (homRepEv A C hA U f j) := by
    funext f
    apply Subtype.ext
    rw [homRepEv_apply_coe]
    have hRHS :
        ((∑ j, c j • (sigmaMap C σ hσ') (homRepEv A C hA U f j) :
            invSub C (homRepW A hA V')) : ↑C)
          = ∑ j, c j • (((sigmaMap C σ hσ') (homRepEv A C hA U f j) :
              invSub C (homRepW A hA V')) : ↑C) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ => AddSubgroupClass.coe_zsmul _ _
    rw [sigmaMap_apply, homRepApply_rho, ← hc, hRHS]
    rw [homRepApply_argSum, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [homRepApply_argZsmul, map_zsmul, sigmaMap_apply, homRepEv_apply_coe]
  rw [hfun]
  -- Continuity of the coordinate combination.
  have hev : Continuous (homRepEv A C hA U) := continuous_induced_dom
  refine continuous_finsetSum Finset.univ (fun j _ => ?_)
  have hcoord : Continuous (fun f : invSub (homRep A C) U => homRepEv A C hA U f j) :=
    (continuous_apply j).comp hev
  have hsig : Continuous (fun f : invSub (homRep A C) U =>
      (sigmaMap C σ hσ') (homRepEv A C hA U f j)) :=
    (hC.continuous_sigmaMap (homRepW A hA U) (homRepW A hA V') σ hσ').comp hcoord
  -- `x ↦ (c j) • x` is continuous: the module `ℤ`-action equals the group `zsmul`.
  have hz' : Continuous (fun x : invSub C (homRepW A hA V') => c j • x) := by
    have heq : (fun x : invSub C (homRepW A hA V') => c j • x)
        = (fun x => (c j) • x) := funext fun x => int_smul_eq_zsmul _ (c j) x
    rw [heq]; exact continuous_zsmul (c j)
  exact hz'.comp hsig

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Extensionality for the internal-hom carrier** `↑(homRep A C)`: two homs
agreeing on every `a : A` (via `homRepApply`) are equal.  This is `DFunLike.ext`
for the `A.hV2`/`C.hV2`-pinned linear-map type `homRepLM A C` that `↑(homRep A C)`
is definitionally, and it lets the discreteness argument reason through the
diamond-safe `homRepApply` API rather than raw `Module.End` application. -/
theorem homRep_ext (A C : Rep ℤ G) {x y : ↑(homRep A C)}
    (h : ∀ a, homRepApply A C x a = homRepApply A C y a) : x = y :=
  DFunLike.ext (F := homRepLM A C) x y h

-- Long proof (≈65 tactic lines), the three questions. Necessary? Mostly: ≈25 lines build the
-- stabiliser `S` as a `Subgroup` by hand, because `(homRep A C).ρ` carries the internal-hom
-- `Module ℤ` diamond and Mathlib's `MulAction.stabilizer` would need a `MulAction` instance on
-- that carrier that does not exist diamond-free; the rest is the openness argument (finite
-- intersection of value-stabilisers inside `homRepFix`, then equality on generators). A lemma
-- to extract? Only `homRep_ext` (done); the stabiliser has a single consumer. Not circular.
/-- **Discreteness of `Hom(A,C)`** (`dual:topological-pairing`(a) / `cf:level-compact`).
If `A` is a discrete `G`-module finitely generated over `ℤ` and `C` is discrete,
then the internal hom `Hom_ℤ(A,C)` is again a **discrete** `G`-module.  This is the
discreteness carried by the blueprint's level-compact modules (a level-compact
module is *by definition* discrete).  Proof: the stabiliser of a hom `f` contains
the open subgroup `V ∩ ⋂ᵢ stab(f aᵢ)`, where `V = homRepFix` acts trivially on the
generators `aᵢ` of `A` and each value-stabiliser `stab(f aᵢ)` is open by
discreteness of `C`; a subgroup containing an open subgroup is open
(`Subgroup.isOpen_of_openSubgroup`). -/
-- blueprint.tex cf:level-compact (level-compact modules are discrete)
theorem isDiscrete_homRep (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsDiscrete C) : IsDiscrete (homRep A C) := by
  intro f
  -- The stabiliser of `f`, as a subgroup of `G`.
  -- The stabiliser closure is proved through the diamond-safe `homRepApply` API
  -- (`homRep_ext` + `homRepApply_rho`); the `A.ρ`/`C.ρ` `Module.End` lemmas are on
  -- ordinary `Rep`s and carry no diamond, unlike `(homRep A C).ρ` applied directly.
  let S : Subgroup G :=
    { carrier := {g : G | (homRep A C).ρ g f = f}
      one_mem' := homRep_ext A C (fun a => by
        simp only [map_one, one_apply_eq_self])
      mul_mem' := fun {g h} hg hh => homRep_ext A C (fun a => by
        -- Let the `C.ρ`/`A.ρ` expressions *arise* from `simp only [homRepApply_rho]`
        -- (instances resolved correctly) rather than annotating them by hand,
        -- which would re-trigger the `Module ℤ` diamond of the internal-hom carrier.
        have hg' : ∀ b, homRepApply A C ((homRep A C).ρ g f) b = homRepApply A C f b :=
          fun b => congrArg (fun z => homRepApply A C z b) hg
        have hh' : ∀ b, homRepApply A C ((homRep A C).ρ h f) b = homRepApply A C f b :=
          fun b => congrArg (fun z => homRepApply A C z b) hh
        simp only [homRepApply_rho] at hg' hh' ⊢
        simp only [mul_inv_rev, map_mul, mul_apply_eq_comp, hh', hg'])
      inv_mem' := fun {g} hg => homRep_ext A C (fun a => by
        have hg' : ∀ b, homRepApply A C ((homRep A C).ρ g f) b = homRepApply A C f b :=
          fun b => congrArg (fun z => homRepApply A C z b) hg
        simp only [homRepApply_rho, inv_inv] at hg' ⊢
        have key := hg' (A.ρ g a)
        simp only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          one_apply_eq_self] at key
        rw [← key]
        simp only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          one_apply_eq_self]) }
  suffices hS : IsOpen (S : Set G) by exact hS
  -- The open subgroup `V` acting trivially on `A`.
  set V := (homRepFix A hA).toOpenSubgroup with hV
  -- The (finite) intersection of value-stabilisers `stab(f aᵢ)`, open by `IsDiscrete C`.
  set T : Set G := ⋂ i : Fin (homRepRank A),
      {g : G | C.ρ g (homRepApply A C f (homRepGen A i)) = homRepApply A C f (homRepGen A i)}
    with hT
  have hTopen : IsOpen T := isOpen_iInter_of_finite (fun i => hC _)
  have hWopen : IsOpen ((V : Set G) ∩ T) := V.isOpen.inter hTopen
  have hW1 : (1 : G) ∈ (V : Set G) ∩ T := by
    refine ⟨V.one_mem, ?_⟩
    simp only [hT, Set.mem_iInter, Set.mem_ofPred_eq, map_one, one_apply_eq_self,
      implies_true]
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen hW1
  refine Subgroup.isOpen_of_openSubgroup S (U := N.toOpenSubgroup) ?_
  intro g hg
  have hgW : g ∈ (V : Set G) ∩ T := hN hg
  have hginvW : g⁻¹ ∈ (V : Set G) ∩ T := hN (N.toOpenSubgroup.toSubgroup.inv_mem hg)
  -- Goal: `(homRep A C).ρ g f = f`.  Check equality on the generators `aᵢ`.
  change (homRep A C).ρ g f = f
  have hEq : ∀ i, homRepApply A C ((homRep A C).ρ g f) (homRepGen A i)
      = homRepApply A C f (homRepGen A i) := by
    intro i
    rw [homRepApply_rho]
    -- `g⁻¹ ∈ V` fixes the generator `aᵢ`.
    have htriv : A.ρ g⁻¹ (homRepGen A i) = homRepGen A i :=
      homRepFix_spec A hA (homRepGen A i) ⟨g⁻¹, hginvW.1⟩
    rw [htriv]
    -- `g ∈ T` fixes the value `f aᵢ`.
    exact Set.mem_iInter.1 hgW.2 i
  -- The generators span `A`, so equality on them forces equality of the homs.
  have key : ((homRep A C).ρ g f : homRepLM A C) = (f : homRepLM A C) :=
    @LinearMap.ext_on_range ℤ ℤ ↑A ↑C _ _ A.hV2 _ _ C.hV2 (RingHom.id ℤ)
      (Fin (homRepRank A)) (homRepGen A) _ _ (homRepGen_span A) hEq
  exact key

/-- **(a) Level-compactness of `Hom(A,C)`** (`dual:topological-pairing`(a)).
If `C` is a level-compact formation module for the profinite group `G` and `A` is
a discrete `G`-module (`hA : IsDiscrete A`) finitely generated over `ℤ`, then
`Hom_ℤ(A,C)` is again a level-compact `G`-module.  The discreteness hypothesis is
essential: it provides the open normal `V ⊴ G` acting trivially on `A`.

Proof sketch (blueprint): for an open normal `V` acting trivially on `A` one has
`Hom(A,C)^V = Hom_ℤ(A, C^V)`, which is compact (a closed subgroup of `(C^V)^r`
via evaluation at generators `a₁,…,a_r`, `C^V` compact by level-compactness of
`C`); every layer `Hom(A,C)^U` is a closed subgroup of such a compact group and
the transition maps are continuous because those of `C` are. -/
-- blueprint.tex dual:topological-pairing (a) (Hom(A,C) is level-compact)
-- `hA : IsDiscrete A` is required by the blueprint: its proof opens by choosing an open
-- normal `V ⊴ G` acting trivially on `A`, which exists precisely because `A` is a discrete
-- (smooth) `G`-module finitely generated over `ℤ`.  `Module.Finite ℤ A` alone is insufficient.
theorem homRep_isLevelCompact (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) (fmC : FormationModule C) :
    Nonempty (IsLevelCompact (homRep A C)) :=
  -- `fmC` is unused by the proof but part of the `port-source` statement (sigdiff);
  -- the `have` silences the unused-variable linter without a `set_option`.
  have _ := fmC
  ⟨{ discrete := isDiscrete_homRep A C hA hC.isDiscrete
     topology := homRepLayerTopology A C hA hC
     compactSpace := homRep_layer_compactSpace A C hA hC
     t2Space := homRep_layer_t2Space A C hA hC
     topologicalAddGroup := homRep_layer_topologicalAddGroup A C hA hC
     continuous_sigmaMap := by exact homRep_continuous_sigmaMap A C hA hC }⟩

/-- **(a) Profinite topology on `Ĥⁱ(G,Hom(A,C))` for `i ≤ 0`**
(`dual:topological-pairing`(a)). A consequence of level-compactness of
`Hom(A,C)`: for `i ≤ 0` the profinite Tate cohomology `Ĥⁱ(G,Hom(A,C))` is a
profinite group, being the cofiltered limit along deflation of the finite layers
`Ĥⁱ(G/U, Hom(A,C)^U)`, each of which is compact of bounded exponent hence
profinite (the r6 precision above: compact but **not** necessarily finite).

Stated as the existence of a `ProfiniteGrp` whose underlying additive group is
`tateProfinite (homRep A C) i` (`ContinuousCohomology.tateProfinite`), the same
"topological incarnation" shape as
`ContinuousCohomology.tateProfinite_addEquiv_profiniteGrp` — but here the
`Module.Finite ℤ` hypothesis of `tateProfiniteProfiniteGrp` is unavailable for
`Hom(A,C)`, so the profinite structure must be built from the compact layers. -/
-- blueprint.tex dual:topological-pairing (a) (Ĥⁱ(G,Hom(A,C)) profinite for i ≤ 0)
-- `hA : IsDiscrete A` is required (see `homRep_isLevelCompact`): the profinite structure
-- descends from level-compactness of `Hom(A,C)`, which needs `A` discrete and finite over `ℤ`.
theorem tateProfinite_homRep_profinite (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) (fmC : FormationModule C) (i : ℤ) (hi : i ≤ 0) :
    ∃ P : ProfiniteGrp.{0},
      Nonempty (Additive ↥P ≃+ ↥(tateProfinite (homRep A C) i)) := by
  -- Obtain the level-compact structure on `Hom(A,C)`, then assemble the profinite
  -- deflation limit of the compact bounded-exponent finite layers (`dual-3-2-3`).
  obtain ⟨hlc⟩ := homRep_isLevelCompact A C hA hC fmC
  exact ⟨homRepProfiniteGrp A C hlc i hi, homRep_addEquiv_profiniteGrp A C hlc i hi⟩

/-! ## (b) The whole-group duality pairing `⟨-,-⟩ᵢ = inv ∘ (profinite cup)`

This section builds the named `ℚ/ℤ`-valued **duality pairing**
`⟨-,-⟩ᵢ : Ĥⁱ(G,Hom(A,C)) × Ĥ²⁻ⁱ(G,A) → ℚ/ℤ`, `⟨x,y⟩ᵢ = inv(x ∪ y)`
(blueprint `dual:topological-pairing`, the pairing whose adjoint is `θᵢ`).  It is
assembled from two ingredients that live in different apexes on `main`, glued
here:

* the **profinite cup** `ContinuousCohomology.exists_profiniteCupPairing`, applied to
  the evaluation pairing `evalPairing A C : Hom(A,C) ⊗ A ⟶ C`, gives a
  `ModuleCat ℤ` morphism `tateProfinite (Hom A C) i ⊗ tateProfinite A (2-i) ⟶
  tateProfinite C 2` (regime `i ≤ 0`);
* the **invariant map** `FormationModule.invMap_exists` gives
  `inv : ↥(continuousCohomology 2 (discreteModel C)) →+ ℚ/ℤ`, which we
  transport onto `↥(tateProfinite C 2)` via the colimit-apex identification
  `tateProfinite_two_continuousApex_addEquiv` (both are the filtered colimit
  `varinjlim_U Hⁿ(G/U, C^U)`; `profinite-cohom:colim`).
-/

/-- **The evaluation pairing** `Hom_ℤ(A,C) ⊗ A ⟶ C` (`dual:topological-pairing`), the `φ`
fed to the profinite cup product.  Reuses `groupCohomology.evalPairing` (the general
`k`-parametrized `(β_ _ _).hom ≫ (ihom.ev A).app C`) as a thin reducible alias with the
`homRep A C ⊗ A ⟶ C` orientation (`homRep A C = (Rep.ihom A).obj C = (ihom A).obj C`
definitionally), so the `rw`-motive recheck of the profinite-cup rewrites stays type-correct
at reducible transparency (where `homRep A C` and `(ihom A).obj C` are not syntactically equal). -/
-- blueprint.tex dual:topological-pairing (evaluation pairing `Hom(A,C) ⊗ A → C`)
noncomputable abbrev evalPairingHomRep (A C : Rep ℤ G) : homRep A C ⊗ A ⟶ C :=
  groupCohomology.evalPairing A C

-- blueprint.tex profinite-cohom:colim (bridge iso of finite-layer diagrams, deg 2)
/-- **The bridge natural iso of finite-layer diagrams at degree `2`**: the discrete
inflation diagram `finiteLayerSystem C 2` is componentwise-identically the homology
of the inhomogeneous continuous-cochain diagram, then bridged (`bridgeU`) to the
forgotten continuous finite-layer inflation system.  Packaged as a standalone
natural iso so that its action on the colimit coprojections is available for the
reflection identity (`dualityPairing_reflection`). -/
@[implicit_reducible]
noncomputable def apexNatIso (C : Rep ℤ G) :
    finiteLayerSystem C 2 ≅ finiteLayerSystemCont C 2 ⋙ forgetTopModuleCat ℤ :=
  (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro U V f
      simp only [Iso.refl_hom, Functor.comp_map]
      rfl) :
    finiteLayerSystem C 2 ≅
      finiteLayerCochainSystem C ⋙
        HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2) ≪≫
    (finiteLayerBridgeNatIso C 2).symm

-- blueprint.tex profinite-cohom:colim (tateProfinite ≅ continuousCohomology apex, deg 2)
/-- **Colimit-apex identification isomorphism** `Ĥ²(G,C) = tateProfinite C 2 ≅`
the (forgotten) continuous-cohomology apex.  Glue of the two colimit
presentations: `tateProfinite C 2 = colimit (finiteLayerSystem C 2)`
(`tateProfinite_of_pos`), transported along `apexNatIso` to the forgotten
continuous colimit and identified with its apex `continuousCohomology`.  This is
the *concrete* iso underlying the additive equivalence
`tateProfinite_two_continuousApex_addEquiv`; keeping it concrete (rather than a
bare `Nonempty` witness) is what makes its compatibility with the colimit legs
(`apexIso_hom_tateProfiniteι`) provable. -/
@[implicit_reducible]
noncomputable def apexIso (C : Rep ℤ G) (hCd : IsDiscrete C) :
    tateProfinite C 2 ≅
      (forgetTopModuleCat ℤ).obj (continuousCohomology 2 (discreteModel C)) :=
  eqToIso (tateProfinite_of_pos C 2 (by norm_num)) ≪≫
    Limits.HasColimit.isoOfNatIso (apexNatIso C) ≪≫
    Limits.colimit.isoColimitCocone ⟨_, isColimit_forgetFiniteLayerCocone C hCd 2⟩

/-- **Leg compatibility of `apexIso`**: the level-`U` inflation coprojection
`tateProfiniteι C 2 U` into `Ĥ²(G,C)`, followed by the apex identification,
equals the finite-layer bridge `bridgeU⁻¹` followed by the continuous inflation
leg `continuousInf`.  This is the reflection of `inf` compatibility across the
two colimit presentations, obtained from the colimit universal-property lemmas
`HasColimit.isoOfNatIso_ι_hom` and `colimit.isoColimitCocone_ι_hom`. -/
theorem apexIso_hom_tateProfiniteι (C : Rep ℤ G) (hCd : IsDiscrete C)
    (U : OpenNormalSubgroup G) :
    ContinuousCohomology.tateProfiniteι C 2 (by norm_num) U ≫ (apexIso C hCd).hom
      = (bridgeU C U 2).inv ≫
          (forgetTopModuleCat ℤ).map (continuousInf (discreteModel C) 2 (U : Subgroup G)) := by
  simp only [apexIso, ContinuousCohomology.tateProfiniteι, Iso.trans_hom, eqToIso.hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Int.reduceToNat]
  -- `Int.reduceToNat` normalises `tateProfiniteι`'s diagram index `Int.toNat 2` to the `2` of
  -- `apexNatIso`, so the colimit lemmas below match syntactically and plain `rw` fires.
  rw [Limits.HasColimit.ι_isoOfNatIso_hom_assoc (apexNatIso C) (Opposite.op U),
    Limits.colimit.isoColimitCocone_ι_hom]
  simp only [Functor.mapCocone_ι_app, finiteLayerCocone_ι_app, apexNatIso,
    finiteLayerBridgeNatIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  exact congrArg
    (· ≫ (forgetTopModuleCat ℤ).map (continuousInf (discreteModel C) 2 (U : Subgroup G)))
    (Category.id_comp _)

/-- **Apex additive equivalence** `Ĥ²(G,C) ≃+` continuous-cohomology apex, the
additive form of `apexIso`. -/
-- blueprint.tex profinite-cohom:colim (tateProfinite ≅ continuousCohomology apex, deg 2)
noncomputable def tateProfinite_two_continuousApex_addEquiv (C : Rep ℤ G) (hCd : IsDiscrete C) :
    ↥(tateProfinite C 2) ≃+
      ↥((forgetTopModuleCat ℤ).obj (continuousCohomology 2 (discreteModel C))) :=
  (apexIso C hCd).toLinearEquiv.toAddEquiv

/-- **The whole-group invariant map on the cup target** `invG C : ↥(tateProfinite
C 2) →+ ℚ/ℤ` (`dual:topological-pairing`, the `inv` of `⟨x,y⟩ᵢ = inv(x ∪ y)`).
Obtained from `FormationModule.invMap_exists` (which lands on the
`continuousCohomology` apex) by transporting along the apex identification
`apexIso`.  This is the injective invariant homomorphism
`Ĥ²(G,C) ↪ (1/#G)ℤ/ℤ ⊆ ℚ/ℤ`. -/
-- blueprint.tex dual:topological-pairing (whole-group invariant map on `Ĥ²(G,C)`)
noncomputable def invG (C : Rep ℤ G) (fmC : FormationModule C) (hCd : IsDiscrete C) :
    ↥(tateProfinite C 2) →+ QModZ :=
  (Classical.choose (FormationModule.invMap_exists fmC hCd)).comp
    (apexIso C hCd).hom.hom.toAddMonoidHom

/-- **Finite-layer restriction of `invG`** (the `inv ∘ inf = incl ∘ inv_{G/U}` leg
compatibility of `cf:inv-map`).  The whole-group invariant map applied to a class
inflated from the finite layer `U` (via `tateProfiniteι C 2 U`) equals the
finite-layer invariant map `inv_{G/U} = invLayer C fmC U` included into `ℚ/ℤ`.
Combines the leg compatibility `apexIso_hom_tateProfiniteι` with clause (a) of
`FormationModule.invMap_exists`. -/
-- blueprint.tex dual:topological-pairing (b) (inv ∘ inf = incl ∘ inv_{G/U})
theorem invG_tateProfiniteι (C : Rep ℤ G) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (U : OpenNormalSubgroup G)
    (z : ↥(groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) (2 : ℤ).toNat)) :
    invG C fmC hCd (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι C 2 (by norm_num) U) z)
      = ((invLayer C fmC U.toOpenSubgroup z : cyclicTarget _) : QModZ) := by
  have hspec := (Classical.choose_spec (FormationModule.invMap_exists fmC hCd)).1
  have h := ConcreteCategory.congr_hom (apexIso_hom_tateProfiniteι C hCd U) z
  -- Term-mode chain (default transparency handles `groupCohomology = homology`
  -- and `Int.toNat 2 = 2` defeq that `rw` motive-checking at `instances`
  -- transparency would reject).
  refine (congrArg (⇑(Classical.choose (FormationModule.invMap_exists fmC hCd))) h).trans ?_
  refine (congrArg (⇑(Classical.choose (FormationModule.invMap_exists fmC hCd)))
    (ModuleCat.comp_apply (bridgeU C U 2).inv
      ((forgetTopModuleCat ℤ).map (continuousInf (discreteModel C) 2 (U : Subgroup G))) z)).trans ?_
  refine (hspec U ((ModuleCat.Hom.hom (bridgeU C U 2).inv) z)).trans ?_
  exact congrArg (fun w => ((invLayer C fmC U.toOpenSubgroup w : cyclicTarget _) : QModZ))
    (Iso.inv_hom_id_apply (bridgeU C U 2) z)

/-- **The whole-group duality pairing** `⟨-,-⟩ᵢ` for `i ≤ 0`
(`dual:topological-pairing`): the additive bilinear map
`⟨x,y⟩ᵢ = invG (x ∪ y)`, `x ∪ y` the profinite cup for the evaluation pairing
`evalPairing A C`.  `i ≤ 0` is the `exists_profiniteCupPairing` regime
(`cor:profinite-cup-pairing`); the `m = 2 - i ≥ 1` positive factor is ordinary
cohomology, output degree `i + (2-i) = 2`.  The `Rep`-level composite is turned
into the underlying additive `↥ →+ ↥ →+ ℚ/ℤ` by uncurrying the `ModuleCat ℤ`
tensor. -/
-- blueprint.tex dual:topological-pairing (duality pairing ⟨-,-⟩ᵢ, i ≤ 0)
noncomputable def dualityPairing (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0) :
    ↥(tateProfinite (homRep A C) i) →+ ↥(tateProfinite A (2 - i)) →+ QModZ := by
  classical
  have hm : (1 : ℤ) ≤ 2 - i := by omega
  have hq : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdeg : i + (2 - i) = 2 := by ring
  -- the profinite cup `x ∪ y : tateProfinite (Hom A C) i ⊗ tateProfinite A (2-i) ⟶
  -- tateProfinite C (i+(2-i))` for the evaluation pairing, cast to degree 2.
  set cup :=
    Classical.choose (ContinuousCohomology.exists_profiniteCupPairing
      (homRep A C) A C (groupCohomology.evalPairing A C) i (2 - i) hi hm hq) with hcup
  let cupCast :
      tateProfinite (homRep A C) i ⊗ tateProfinite A (2 - i) ⟶ tateProfinite C 2 :=
    cup ≫ eqToHom (by rw [hdeg])
  -- uncurry the `ModuleCat ℤ` tensor by hand into a bi-additive map `↥ →+ ↥ →+ ℚ/ℤ`,
  -- avoiding the ℤ-module-instance diamond of `TensorProduct.curry`.
  exact
    { toFun := fun x =>
        { toFun := fun y => invG C fmC hCd (ModuleCat.Hom.hom cupCast (x ⊗ₜ[ℤ] y))
          map_zero' := by simp
          map_add' := fun y y' => by simp [TensorProduct.tmul_add] }
      map_zero' := by ext y; simp
      map_add' := fun x x' => by
        ext y
        simp [TensorProduct.add_tmul] }

/-- The defining value of `dualityPairing` (its rfl API lemma, the intended unfolding point
for consumers): `⟨x, y⟩ᵢ = invG (cupCast (x ⊗ y))`. -/
theorem dualityPairing_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (x : ↥(tateProfinite (homRep A C) i)) (y : ↥(tateProfinite A (2 - i))) :
    dualityPairing A C fmC hCd i hi x y =
      invG C fmC hCd (ModuleCat.Hom.hom
        (Classical.choose (ContinuousCohomology.exists_profiniteCupPairing
            (homRep A C) A C (groupCohomology.evalPairing A C) i (2 - i) hi (by omega) (by omega)) ≫
          eqToHom (by rw [show i + (2 - i) = 2 by ring]))
        (x ⊗ₜ[ℤ] y)) :=
  rfl

/-- **The whole-group duality pairing** `⟨-,-⟩ᵢ` for `i ≥ 2`
(`dual:topological-pairing`): the additive bilinear map `⟨x,y⟩ᵢ = invG (x ∪ y)`,
where now the negative Tate factor `Ĥ²⁻ⁱ(G,A)` (degree `2 - i ≤ 0`) occurs
**second**, so the cup is the *swapped* profinite pairing
`ContinuousCohomology.profiniteCupSwapped` (`cor:profinite-cup-pairing-swapped`)
applied to the evaluation pairing `evalPairing A C`, with positive factor
`p = i ≥ 1`, Tate factor `j = 2 - i ≤ 0`, output degree `p + j = 2`.  Same
hand-uncurrying as `dualityPairing`. -/
-- blueprint.tex dual:topological-pairing (duality pairing ⟨-,-⟩ᵢ, i ≥ 2)
noncomputable def dualityPairingSwapped (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i) :
    ↥(tateProfinite (homRep A C) i) →+ ↥(tateProfinite A (2 - i)) →+ QModZ := by
  classical
  have hp : (1 : ℤ) ≤ i := by omega
  have hj : (2 - i : ℤ) ≤ 0 := by omega
  have hpj : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdeg : i + (2 - i) = 2 := by ring
  -- the swapped profinite cup `x ∪ y : tateProfinite (Hom A C) i ⊗ tateProfinite A (2-i)
  -- ⟶ tateProfinite C (i+(2-i))`, cast to degree 2.
  let cupCast :
      tateProfinite (homRep A C) i ⊗ tateProfinite A (2 - i) ⟶ tateProfinite C 2 :=
    ContinuousCohomology.profiniteCupSwapped (homRep A C) A C (groupCohomology.evalPairing A C)
        i (2 - i) hp hj hpj ≫ eqToHom (by rw [hdeg])
  exact
    { toFun := fun x =>
        { toFun := fun y => invG C fmC hCd (ModuleCat.Hom.hom cupCast (x ⊗ₜ[ℤ] y))
          map_zero' := by simp
          map_add' := fun y y' => by simp [TensorProduct.tmul_add] }
      map_zero' := by ext y; simp
      map_add' := fun x x' => by
        ext y
        simp [TensorProduct.add_tmul] }

/-! ## (b) The adjoint pairing map `θᵢ`

Blueprint `dual:topological-pairing`(b): the duality pairing `⟨-,-⟩ᵢ` has an
**adjoint**
  `θᵢ : Ĥⁱ(G,Hom(A,C)) → Ĥ²⁻ⁱ(G,A)^∨`,  `θᵢ(x) = ⟨x,-⟩ᵢ`,
valuing each `x` in the (Pontryagin) dual `Ĥ²⁻ⁱ(G,A)^∨ = Hom_cts(Ĥ²⁻ⁱ(G,A),
ℚ/ℤ)`.  On the level of *abstract* additive groups the adjoint is literally the
curried pairing `⟨-,-⟩ᵢ : Ĥⁱ(G,Hom(A,C)) →+ (Ĥ²⁻ⁱ(G,A) →+ ℚ/ℤ)` already built
above — the codomain `Ĥ²⁻ⁱ(G,A) →+ QModZ` is exactly the underlying additive
group of the dual `Ĥ²⁻ⁱ(G,A)^∨`.  So `θᵢ` is defined here (as an
`AddMonoidHom` into the algebraic dual) in the two regimes whose pairing exists
on `main`:

* `thetaLeZero` (`i ≤ 0`, compact source): the adjoint of `dualityPairing`.
* `thetaGeTwo` (`i ≥ 2`, discrete source): the adjoint of `dualityPairingSwapped`.

The remaining `i = 1` regime needs the positive×positive profinite cup pairing
`Ĥ¹(G,Hom(A,C)) × Ĥ¹(G,A) → Ĥ²(G,C)` (both factors in ordinary degree `1`),
which is **not** on `main` — neither `exists_profiniteCupPairing` (needs a factor
`≤ 0`) nor `profiniteCupSwapped` (needs a factor `≤ 0`) applies.  It is deferred
to the follow-up task `dual-1-2`.

**Continuity** — the deliverable's per-regime continuity of `θᵢ` (compact→compact
for `i ≤ 0`, discrete→discrete for `i ≥ 2`, discrete→profinite for `i = 1`) — is
*not* stated here: a faithful `Continuous θᵢ` requires a **topological** dual
`Ĥ²⁻ⁱ(G,A)^∨ = Hom_cts(-, ℚ/ℤ)` with its compact-open topology, which does not
exist on `main` (the project deliberately avoids Mathlib `PontryaginDual`/
`AddCircle`, and there are no `TopologicalSpace` instances on `tateProfinite _ i`
— topology is carried only through the `ProfiniteGrp` incarnations of `dual-1`).
Stating continuity therefore needs that dual-topology infrastructure first; it is
deferred to the follow-up task `dual-1-3`, with the actual continuity proofs to
`dual-3`. -/

/-- **The adjoint pairing map** `θᵢ` for `i ≤ 0` (`dual:topological-pairing`(b)):
`θᵢ(x) = ⟨x,-⟩ᵢ ∈ Ĥ²⁻ⁱ(G,A)^∨`, the adjoint of `dualityPairing`.  As an abstract
additive map this *is* `dualityPairing`, whose codomain `Ĥ²⁻ⁱ(G,A) →+ QModZ` is
the underlying group of the dual.  (The topological/continuity refinement of the
codomain is deferred to `dual-1-3`; see the section comment.) -/
-- blueprint.tex dual:topological-pairing (b) (adjoint pairing θᵢ, i ≤ 0)
@[implicit_reducible]
noncomputable def thetaLeZero (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0) :
    ↥(tateProfinite (homRep A C) i) →+ ↥(tateProfinite A (2 - i)) →+ QModZ :=
  dualityPairing A C fmC hCd i hi

/-- **The adjoint pairing map** `θᵢ` for `i ≥ 2` (`dual:topological-pairing`(b)):
the adjoint of the swapped duality pairing `dualityPairingSwapped`. -/
-- blueprint.tex dual:topological-pairing (b) (adjoint pairing θᵢ, i ≥ 2)
@[implicit_reducible]
noncomputable def thetaGeTwo (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i) :
    ↥(tateProfinite (homRep A C) i) →+ ↥(tateProfinite A (2 - i)) →+ QModZ :=
  dualityPairingSwapped A C fmC hCd i hi

/-! ### Finite-layer reflection of the duality pairing (deliverable 4)

The profinite reflection `⟨x,y⟩ᵢ = inv_{G/U}( def_U(x) ∪ y_U )` characterising
`dualityPairing` through the finite-layer duality pairings `inv_{G/U} ∘ tateCup`
(`dual:topological-pairing`(b)).  Concretely, on the negative Hom-factor the
whole-group class is read at a finite layer by the deflation-limit projection
`tateProfiniteπ`; on the positive `A`-factor the finite-layer class `y_U` is
inflated by the colimit coprojection `tateProfiniteι`; and the whole-group
invariant map `invG` restricts to the finite-layer invariant map `inv_{G/U}`
(`invLayer`) on the target.  This pins `dualityPairing` down without any
tautological stand-in (SOURCE.md faithfulness). -/

/-- **The finite-layer duality pairing** `inv_{G/U} ∘ (x_U ∪ y_U)`
(`dual:topological-pairing`(b), the `⟨-,-⟩ᵢ` at the layer `U`), for `i ≤ 0`: the
finite-layer cup product `profiniteLayerCup` (`= tateCup` through the coefficient
map `Hom(A,C)^U ⊗ A^U → C^U`) followed by the finite-layer invariant map
`inv_{G/U} = invLayer C fmC U : H²(G/U, C^U) ≃+ (1/[G:U])ℤ/ℤ ⊆ ℚ/ℤ`.  Packaged
as the bi-additive map on the finite layers `Ĥⁱ(G/U, Hom(A,C)^U) × H^{2-i}(G/U,
A^U) → ℚ/ℤ`; uncurried by hand as in `dualityPairing`. -/
-- blueprint.tex dual:topological-pairing (b) (finite-layer pairing inv_{G/U} ∘ tateCup)
noncomputable def finiteLayerDualityPairing (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (i : ℤ) (hi : i ≤ 0) (U : OpenNormalSubgroup G) :
    ↥(tateCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i) →+
      ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat) →+ QModZ := by
  classical
  haveI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
  have hm : (1 : ℤ) ≤ 2 - i := by omega
  have hq : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdeg : (i + (2 - i)).toNat = (2 : ℕ) := by omega
  have hobj : groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) (i + (2 - i)).toNat
      = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 := by rw [hdeg]
  -- `x_U ∪ y_U : Ĥⁱ(G/U,Hom(A,C)^U) ⊗ H^{2-i}(G/U,A^U) ⟶ H²(G/U,C^U)`, cast to deg 2.
  let plc :
      tateCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i ⊗
          groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat ⟶
        groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 :=
    ContinuousCohomology.profiniteLayerCup (homRep A C) A C (groupCohomology.evalPairing A C)
      i (2 - i) hm hq U ≫
      eqToHom hobj
  exact
    { toFun := fun a =>
        { toFun := fun b =>
            ((invLayer C fmC U.toOpenSubgroup (ModuleCat.Hom.hom plc (a ⊗ₜ[ℤ] b))
                : cyclicTarget _) : QModZ)
          map_zero' := by simp
          map_add' := fun b b' => by
            simp [TensorProduct.tmul_add] }
      map_zero' := by ext b; simp
      map_add' := fun a a' => by
        ext b
        simp [TensorProduct.add_tmul] }

omit [TotallyDisconnectedSpace G] in
/-- The defining value of `finiteLayerDualityPairing` (its rfl API lemma):
`inv_{G/U} (plc (a ⊗ b))`. -/
theorem finiteLayerDualityPairing_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (i : ℤ) (hi : i ≤ 0) (U : OpenNormalSubgroup G)
    (a : ↥(tateCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i))
    (b : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat)) :
    finiteLayerDualityPairing A C fmC i hi U a b =
      ((invLayer C fmC U.toOpenSubgroup
        (ModuleCat.Hom.hom
          (ContinuousCohomology.profiniteLayerCup (homRep A C) A C
              (groupCohomology.evalPairing A C)
              i (2 - i) (by omega) (by omega) U ≫
            eqToHom (by rw [show (i + (2 - i)).toNat = 2 by omega]))
          (a ⊗ₜ[ℤ] b)) : cyclicTarget _) : QModZ) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Degree-cast compatibility of the inflation coprojection** `tateProfiniteι`.
For `n = 2` (in `ℤ`), reading a finite-layer class into `Ĥⁿ(G,C)` and then
transporting the target along `n = 2` equals casting the layer degree `n.toNat = 2`
first and then coprojecting into `Ĥ²(G,C)`.  A pure `eqToHom`/degree bookkeeping
lemma, proved by substituting `n = 2`. -/
theorem tateProfiniteι_deg_cast (C : Rep ℤ G) {n : ℤ} (hn : ¬ n ≤ 0) (hn2 : n = 2)
    (U : OpenNormalSubgroup G) (hd : tateProfinite C n = tateProfinite C 2)
    (hobj : groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) n.toNat
      = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2)
    (w : ↥(groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) n.toNat)) :
    ModuleCat.Hom.hom (eqToHom hd)
        (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι C n hn U) w)
      = ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι C 2 (by norm_num) U)
          (ModuleCat.Hom.hom (eqToHom hobj) w) := by
  subst hn2
  rfl

/-- **Finite-layer reflection of `dualityPairing`** (deliverable 4,
`dual:topological-pairing`(b)), regime `i ≤ 0`.  For every open normal `U`, the
whole-group pairing `⟨x, y⟩ᵢ` evaluated on a class `y = inf(y_U)` inflated from
the finite layer equals the finite-layer duality pairing `inv_{G/U}(def_U(x) ∪
y_U)`, where `def_U(x) = tateProfiniteπ x` is the deflation of `x` to the layer
`U`.  This is the profinite reflection of `x ∪ y = inf(x_U ∪ y_U)` composed with
the invariant-map leg compatibility `inv ∘ inf = incl ∘ inv_{G/U}`, and it pins
`dualityPairing` down (a bare-existence or `describe : Prop` stand-in is
deliberately avoided, SOURCE.md faithfulness). -/
-- blueprint.tex dual:topological-pairing (b) (⟨x,y⟩ᵢ = inv_{G/U}(def_U x ∪ y_U), i ≤ 0)
theorem dualityPairing_reflection (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (U : OpenNormalSubgroup G)
    (x : ↥(tateProfinite (homRep A C) i))
    (yU : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat)) :
    dualityPairing A C fmC hCd i hi x
        (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι A (2 - i) (by omega) U) yU)
      = finiteLayerDualityPairing A C fmC i hi U
          (ModuleCat.Hom.hom (tateProfiniteπ (homRep A C) i hi U) x) yU := by
  classical
  have hm : (1 : ℤ) ≤ 2 - i := by omega
  have hq : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdegℤ : i + (2 - i) = 2 := by ring
  have hdegN : (i + (2 - i)).toNat = 2 := by omega
  have hobj : groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) (i + (2 - i)).toNat
      = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 := by rw [hdegN]
  have hchar := Classical.choose_spec (ContinuousCohomology.exists_profiniteCupPairing
      (homRep A C) A C (groupCohomology.evalPairing A C) i (2 - i) hi hm hq) U
  have hcharApp := ConcreteCategory.congr_hom hchar (x ⊗ₜ[ℤ] yU)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hcharApp
  -- Reduce the LHS `dualityPairing` application to `invG (cupCast (x ⊗ inf y_U))`.
  rw [dualityPairing_apply]
  rw [ModuleCat.comp_apply, hcharApp,
    tateProfiniteι_deg_cast C (by omega) hdegℤ U (by rw [hdegℤ]) hobj,
    invG_tateProfiniteι]
  -- Reduce the RHS `finiteLayerDualityPairing` application to the same `invLayer` value.
  rw [finiteLayerDualityPairing_apply]
  rw [ModuleCat.comp_apply]

/-! ### The `i ≥ 2` regime (swapped cup, negative `A`-factor second)

For `i ≥ 2` the positive Hom-factor `Ĥⁱ(G,Hom(A,C))` is ordinary cohomology
(`i ≥ 1`) and occurs **first**, while the `A`-factor `Ĥ²⁻ⁱ(G,A)` has `2 - i ≤ 0`
(negative Tate factor) and occurs **second**.  So the whole-group pairing is
built from the **swapped** profinite cup `ContinuousCohomology.profiniteCupSwapped`
(`cor:profinite-cup-pairing-swapped`), with `p = i ≥ 1`, `j = 2 - i ≤ 0`,
`p + j = 2 ≥ 1`.  These mirror the `i ≤ 0` declarations `dualityPairing` /
`finiteLayerDualityPairing` / `dualityPairing_reflection`. -/

/-- **The whole-group duality pairing** `⟨-,-⟩ᵢ` for `i ≥ 2`
(`dual:topological-pairing`(b), negative Tate factor `Ĥ²⁻ⁱ(G,A)` second):
`⟨x,y⟩ᵢ = invG (x ∪ y)`, where `x ∪ y` is the **swapped** profinite cup
`ContinuousCohomology.profiniteCupSwapped` for the evaluation pairing `evalPairing A
C` — first factor `x ∈ Ĥⁱ(G,Hom(A,C))` in ordinary degree `p = i ≥ 1`, second
factor `y ∈ Ĥ²⁻ⁱ(G,A)` in negative Tate degree `j = 2 - i ≤ 0`, output degree
`i + (2-i) = 2`.  The `Rep`-level composite is uncurried by hand into the
underlying additive `↥ →+ ↥ →+ ℚ/ℤ` as in `dualityPairing`. -/
-- blueprint.tex dual:topological-pairing (duality pairing ⟨-,-⟩ᵢ, i ≥ 2, swapped cup)
noncomputable def dualityPairing₂ (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i) :
    ↥(tateProfinite (homRep A C) i) →+ ↥(tateProfinite A (2 - i)) →+ QModZ := by
  classical
  have hp : (1 : ℤ) ≤ i := by omega
  have hj : (2 - i : ℤ) ≤ 0 := by omega
  have hpj : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdeg : i + (2 - i) = 2 := by ring
  -- the swapped profinite cup `x ∪ y : tateProfinite (Hom A C) i ⊗ tateProfinite A (2-i) ⟶
  -- tateProfinite C (i+(2-i))` for the evaluation pairing, cast to degree 2.
  let cupCast :
      tateProfinite (homRep A C) i ⊗ tateProfinite A (2 - i) ⟶ tateProfinite C 2 :=
    ContinuousCohomology.profiniteCupSwapped (homRep A C) A C (groupCohomology.evalPairing A C)
      i (2 - i) hp hj hpj ≫
      eqToHom (by rw [hdeg])
  -- uncurry the `ModuleCat ℤ` tensor by hand into a bi-additive map `↥ →+ ↥ →+ ℚ/ℤ`.
  exact
    { toFun := fun x =>
        { toFun := fun y => invG C fmC hCd (ModuleCat.Hom.hom cupCast (x ⊗ₜ[ℤ] y))
          map_zero' := by simp
          map_add' := fun y y' => by simp [TensorProduct.tmul_add] }
      map_zero' := by ext y; simp
      map_add' := fun x x' => by
        ext y
        simp [TensorProduct.add_tmul] }

/-- The defining value of `dualityPairing₂` (its rfl API lemma):
`⟨x, y⟩ᵢ = invG (profiniteCupSwapped (x ⊗ y))`, cast to degree 2. -/
theorem dualityPairing₂_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (x : ↥(tateProfinite (homRep A C) i)) (y : ↥(tateProfinite A (2 - i))) :
    dualityPairing₂ A C fmC hCd i hi x y =
      invG C fmC hCd (ModuleCat.Hom.hom
        (ContinuousCohomology.profiniteCupSwapped (homRep A C) A C
            (groupCohomology.evalPairing A C) i (2 - i)
            (by omega) (by omega) (by omega) ≫
          eqToHom (by rw [show i + (2 - i) = 2 by ring]))
        (x ⊗ₜ[ℤ] y)) :=
  rfl

/-- `thetaGeTwo` (the adjoint of `dualityPairingSwapped`) is the duality pairing
`dualityPairing₂`: the two pairings are built from the same swapped cup by the same
hand-uncurrying.  The rfl API lemma consumers rewrite with instead of unfolding. -/
theorem thetaGeTwo_eq_dualityPairing₂ (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i) :
    thetaGeTwo A C fmC hCd i hi = dualityPairing₂ A C fmC hCd i hi :=
  rfl

/-- `thetaLeZero` (the adjoint of `dualityPairing`) is `dualityPairing` itself.  The rfl API
lemma consumers rewrite with instead of unfolding. -/
theorem thetaLeZero_eq_dualityPairing (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0) :
    thetaLeZero A C fmC hCd i hi = dualityPairing A C fmC hCd i hi :=
  rfl

/-- **The finite-layer duality pairing** for `i ≥ 2` (`dual:topological-pairing`(b),
the `⟨-,-⟩ᵢ` at the layer `U`, swapped roles): the swapped finite-layer cup
`profiniteLayerCup A (Hom(A,C)) C ((β_ A (Hom(A,C))).hom ≫ evalPairing) (2-i) i`
(negative `A`-factor first, positive Hom-factor second — the graded-commutativity
orientation of `profiniteCupSwapped_graded_comm`) followed by the finite-layer
invariant map `inv_{G/U} = invLayer C fmC U`.  Packaged as the bi-additive map on
the finite layers `Ĥ²⁻ⁱ(G/U, A^U) × Hⁱ(G/U, Hom(A,C)^U) → ℚ/ℤ`; uncurried by
hand as in `finiteLayerDualityPairing`.  This is a REAL term (no `describe : Prop`
tautology), per SOURCE.md faithfulness. -/
-- blueprint.tex dual:topological-pairing (b) (finite-layer swapped pairing, i ≥ 2)
noncomputable def finiteLayerDualityPairing₂ (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (i : ℤ) (hi : 2 ≤ i) (U : OpenNormalSubgroup G) :
    ↥(tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i)) →+
      ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat) →+
        QModZ := by
  classical
  haveI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
  have hm : (1 : ℤ) ≤ i := by omega
  have hq : (1 : ℤ) ≤ (2 - i) + i := by omega
  have hdeg : ((2 - i) + i).toNat = (2 : ℕ) := by omega
  have hobj : groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) ((2 - i) + i).toNat
      = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 := by rw [hdeg]
  -- `y_U ∪ x_U : Ĥ²⁻ⁱ(G/U,A^U) ⊗ Hⁱ(G/U,Hom(A,C)^U) ⟶ H²(G/U,C^U)`, cast to deg 2,
  -- via the swapped coefficient pairing `(β_ A (Hom(A,C))).hom ≫ evalPairing`.
  let plc :
      tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i) ⊗
          groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat ⟶
        groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 :=
    ContinuousCohomology.profiniteLayerCup A (homRep A C) C
        ((β_ A (homRep A C)).hom ≫ groupCohomology.evalPairing A C) (2 - i) i hm hq U ≫
      eqToHom hobj
  exact
    { toFun := fun a =>
        { toFun := fun b =>
            ((invLayer C fmC U.toOpenSubgroup (ModuleCat.Hom.hom plc (a ⊗ₜ[ℤ] b))
                : cyclicTarget _) : QModZ)
          map_zero' := by simp
          map_add' := fun b b' => by
            simp [TensorProduct.tmul_add] }
      map_zero' := by ext b; simp
      map_add' := fun a a' => by
        ext b
        simp [TensorProduct.add_tmul] }

omit [TotallyDisconnectedSpace G] in
/-- The defining value of `finiteLayerDualityPairing₂` (its rfl API lemma). -/
theorem finiteLayerDualityPairing₂_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (i : ℤ) (hi : 2 ≤ i) (U : OpenNormalSubgroup G)
    (a : ↥(tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i)))
    (b : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat)) :
    finiteLayerDualityPairing₂ A C fmC i hi U a b =
      ((invLayer C fmC U.toOpenSubgroup
        (ModuleCat.Hom.hom (ContinuousCohomology.profiniteLayerCup A (homRep A C) C
              ((β_ A (homRep A C)).hom ≫ groupCohomology.evalPairing A C)
              (2 - i) i (by omega) (by omega) U ≫
            eqToHom (by rw [show ((2 - i) + i).toNat = 2 by omega]))
          (a ⊗ₜ[ℤ] b)) : cyclicTarget _) : QModZ) :=
  rfl

-- Long proof (≈85 tactic lines), the three questions. Necessary? Yes: the mathematical content
-- is the core identity `hcore` (≈20 lines, the same chain as `dualityPairing_reflection` for the
-- braided cup); the remainder moves the graded-commutativity sign of
-- `profiniteCupSwapped_graded_comm` out of a `ModuleCat` composite and past the additive `invG`
-- without crossing the `Module ℤ`/`zsmul` diamond, which costs explicit `SMulCommClass`
-- witnesses and a `map_intCast_smul` step. A lemma to extract? The sign extraction is specific to
-- this one swapped regime (no second consumer); the `_apply` lemmas of the pairings already
-- replaced the two unfolding `change`s. Suboptimal or circular? No.
/-- **Finite-layer reflection of `dualityPairing₂`** (`dual:topological-pairing`(b),
regime `i ≥ 2`).  For every open normal `U`, the whole-group swapped pairing
`⟨x, y⟩ᵢ` evaluated on a Hom-class `x = inf(x_U)` inflated from the finite layer
equals the finite-layer swapped duality pairing `inv_{G/U}(def_U(y) ∪ x_U)`,
where `def_U(y) = tateProfiniteπ y` is the deflation of the negative `A`-factor
`y` to the layer `U` and `x_U` is the inflated positive Hom-factor.  This is the
profinite reflection of the swapped cup via `profiniteCupSwapped_graded_comm`
(the negative `A`-factor deflated, the positive Hom-factor inflated), composed
with the invariant-map leg compatibility `inv ∘ inf = incl ∘ inv_{G/U}`.  It pins
`dualityPairing₂` down without any tautological stand-in (SOURCE.md faithfulness).

Proof deferred to `dual-3`; it ties together `profiniteCupSwapped_graded_comm`
(with the finite-layer characterization of `exists_profiniteCupPairing`) and
`FormationModule.invMap_exists`'s leg compatibility transported along
`tateProfinite_two_continuousApex_addEquiv`. -/
-- The identity carries the graded-commutativity sign `(-1)^{(i*(2-i)).natAbs}`
-- (= `-1` for odd `i`, e.g. `i = 3`): the whole-group `profiniteCupSwapped`
-- carries that sign by definition (`profiniteCupSwapped_graded_comm`), while
-- The graded-commutativity sign `(-1)^{(i*(2-i)).natAbs}` (which the whole-group
-- `profiniteCupSwapped` carries by definition, `profiniteCupSwapped_graded_comm`,
-- and is `-1` for odd `i`, e.g. `i = 3`) appears explicitly on the finite-layer
-- side: the sign-free statement would be false for odd `i`.
-- blueprint.tex dual:topological-pairing (b)
-- (⟨x,y⟩ᵢ = (-1)^{i(2-i)} inv_{G/U}(def_U y ∪ x_U), i ≥ 2)
theorem dualityPairing₂_reflection (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (U : OpenNormalSubgroup G)
    (xU : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) i.toNat))
    (y : ↥(tateProfinite A (2 - i))) :
    dualityPairing₂ A C fmC hCd i hi
        (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι (homRep A C) i (by omega) U) xU)
        y
      = ((-1 : ℤ) ^ (i * (2 - i)).natAbs) • finiteLayerDualityPairing₂ A C fmC i hi U
          (ModuleCat.Hom.hom (tateProfiniteπ A (2 - i) (by omega) U) y) xU := by
  classical
  have hp : (1 : ℤ) ≤ i := by omega
  have hj : (2 - i : ℤ) ≤ 0 := by omega
  have hpj : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hpj' : (1 : ℤ) ≤ (2 - i) + i := by omega
  have hdegℤ : i + (2 - i) = 2 := by ring
  have hdegℤ' : (2 - i) + i = 2 := by ring
  have hdegN : ((2 - i) + i).toNat = 2 := by omega
  have hobj : groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) ((2 - i) + i).toNat
      = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 := by rw [hdegN]
  -- The braided profinite cup `bsw` (negative `A`-factor `2-i` first, positive
  -- Hom-factor `i` second) and its finite-layer characterization.
  set bsw := Classical.choose (ContinuousCohomology.exists_profiniteCupPairing
      A (homRep A C) C ((β_ A (homRep A C)).hom ≫ groupCohomology.evalPairing A C)
      (2 - i) i hj hp hpj')
      with hbswdef
  have hbsw := Classical.choose_spec (ContinuousCohomology.exists_profiniteCupPairing
      A (homRep A C) C ((β_ A (homRep A C)).hom ≫ groupCohomology.evalPairing A C)
      (2 - i) i hj hp hpj')
  -- Graded commutativity of the swapped cup.
  have hgc := ContinuousCohomology.profiniteCupSwapped_graded_comm (homRep A C) A C
      (groupCohomology.evalPairing A C) i (2 - i) hp hj hpj bsw hbsw
  -- Finite-layer characterization of `bsw` evaluated on `y ⊗ xU`.
  have hcharApp := ConcreteCategory.congr_hom (hbsw U) (y ⊗ₜ[ℤ] xU)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hcharApp
  -- Reduce the LHS `dualityPairing₂` application to `invG (cupCast (inf x_U ⊗ y))`.
  rw [dualityPairing₂_apply]
  -- The un-signed core identity (single combined degree cast), mirroring
  -- `dualityPairing₁_reflection`/`dualityPairing_reflection`.
  have hcore :
      invG C fmC hCd (ModuleCat.Hom.hom
          ((β_ (tateProfinite (homRep A C) i) (tateProfinite A (2 - i))).hom ≫ bsw ≫
            eqToHom (show tateProfinite C (2 - i + i) = tateProfinite C 2 by rw [hdegℤ']))
          (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι (homRep A C) i (by omega) U) xU
            ⊗ₜ[ℤ] y))
        = finiteLayerDualityPairing₂ A C fmC i hi U
            (ModuleCat.Hom.hom (tateProfiniteπ A (2 - i) (by omega) U) y) xU := by
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply, hcharApp,
      tateProfiniteι_deg_cast C (by omega) hdegℤ' U (by rw [hdegℤ']) hobj,
      invG_tateProfiniteι]
    rw [finiteLayerDualityPairing₂_apply]
    rw [ModuleCat.comp_apply]
  -- It remains to reduce the whole-group swapped cup `cupCast = profiniteCupSwapped
  -- … ≫ eqToHom` to `((-1)^{i(2-i)}) • (braided ≫ eqToHom)` (via `hgc`), pull the
  -- graded-commutativity sign out of the composition and past the additive `invG`,
  -- combine the two degree casts, and apply `hcore`.  All the mathematical content
  -- is in `hcore`; the remaining step is pure `ModuleCat` scalar-action plumbing.
  -- Rewrite the whole-group swapped cup by graded commutativity (`hgc`), then push
  -- the graded-commutativity sign (carried on morphisms by `ModuleCat.instSMulHom`,
  -- the codomain `Module ℤ`-action lifted to hom-spaces) through `ModuleCat.Hom.hom`
  -- and `LinearMap.comp` down to the element level, just inside the trailing degree
  -- cast; the additive composite `invG ∘ (eqToHom cast)` then absorbs it via
  -- `map_intCast_smul` (`(↑n) • - = n • -`, the unique `ℤ`-module action) — never
  -- crossing the `Module ℤ`/`zsmul` instance diamond on `ModuleCat ℤ`.
  rw [hgc]
  -- `SMulCommClass ℤ ℤ -` on the layer carriers (needed for `LinearMap.smul_apply`
  -- to fire on the `ModuleCat.instSMulHom` scalar action).
  have hcc1 : SMulCommClass ℤ ℤ ↥(tateProfinite C (i + (2 - i))) :=
    ⟨fun a b x => by rw [smul_smul, smul_smul, mul_comm]⟩
  have hcc2 : SMulCommClass ℤ ℤ ↥(tateProfinite C 2) :=
    ⟨fun a b x => by rw [smul_smul, smul_smul, mul_comm]⟩
  -- Unfold the composite `LinearMap`s and pull the graded-commutativity sign
  -- (carried on morphisms by `ModuleCat.instSMulHom`) through `ModuleCat.Hom.hom`
  -- and `LinearMap.comp` down to the element level, just inside the trailing degree
  -- cast `eqToHom ₂ : tateProfinite C (i+(2-i)) = tateProfinite C 2`.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply]
  -- The sign is now a `Module ℤ`-scalar sitting inside the additive composite
  -- `invG ∘ (eqToHom₂ cast)`; that composite absorbs it via `map_intCast_smul`
  -- (`(↑n) • - = n • -`, unique `ℤ`-module action), never crossing a diamond.
  refine (map_intCast_smul
    ((invG C fmC hCd).comp (ModuleCat.Hom.hom
      (eqToHom (show tateProfinite C (i + (2 - i)) = tateProfinite C 2 by
        rw [hdegℤ]))).toAddMonoidHom) ℤ ℤ _ _).trans ?_
  rw [Int.cast_id]
  congr 1
  -- Unfold the composite additive map `invG ∘ (eqToHom₂ cast)`, refold the two
  -- `ModuleCat.Hom.hom` applications into a single composite and combine the two
  -- degree casts (`eqToHom_trans`) so the braided core is exactly `hcore`'s morphism.
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, ← ModuleCat.comp_apply,
    eqToHom_trans, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply]
  exact hcore

/-! ### The `i = 1` regime (ordinary both-positive cup)

For `i = 1` **both** factors are positive ordinary cohomology: the Hom-factor
`Ĥ²⁻¹(G,A) = Ĥ¹(G,A)` reads as ordinary `H¹`, and the pairing partner
`Ĥ¹(G,Hom(A,C))` is likewise ordinary `H¹`.  So the whole-group pairing is built
from the ordinary both-positive profinite cup
`ContinuousCohomology.exists_profiniteCupPairingPos` (`cor:profinite-cup-pairing`,
positive range), with `p = q = 1`, output degree `1 + 1 = 2` — NOT
`exists_profiniteCupPairing` (needs a factor `≤ 0`) nor `profiniteCupSwapped`
(needs the second factor `≤ 0`).  These mirror the other regimes'
`dualityPairing` / `finiteLayerDualityPairing` / `dualityPairing_reflection`. -/

/-- **The whole-group duality pairing** `⟨-,-⟩₁` for `i = 1`
(`dual:topological-pairing`(b), ordinary both-positive cup):
`⟨x,y⟩₁ = invG (x ∪ y)`, where `x ∪ y` is the ordinary both-positive profinite
cup `ContinuousCohomology.exists_profiniteCupPairingPos` for the evaluation pairing
`evalPairing A C` — first factor `x ∈ Ĥ¹(G,Hom(A,C))` in ordinary degree `p = 1`,
second factor `y ∈ Ĥ¹(G,A)` in ordinary degree `q = 1`, output degree
`1 + 1 = 2`.  The `Rep`-level composite is uncurried by hand into the underlying
additive `↥ →+ ↥ →+ ℚ/ℤ` as in `dualityPairing`. -/
-- blueprint.tex dual:topological-pairing (duality pairing ⟨-,-⟩ᵢ, i = 1, both-positive cup)
noncomputable def dualityPairing₁ (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) :
    ↥(tateProfinite (homRep A C) 1) →+ ↥(tateProfinite A 1) →+ QModZ := by
  classical
  have hdeg : (1 : ℤ) + 1 = 2 := by norm_num
  -- the ordinary both-positive profinite cup `x ∪ y : tateProfinite (Hom A C) 1 ⊗
  -- tateProfinite A 1 ⟶ tateProfinite C (1+1)` for the evaluation pairing, cast to deg 2.
  set cup :=
    Classical.choose (ContinuousCohomology.exists_profiniteCupPairingPos
      (homRep A C) A C (groupCohomology.evalPairing A C) 1 1 le_rfl le_rfl) with hcup
  let cupCast :
      tateProfinite (homRep A C) 1 ⊗ tateProfinite A 1 ⟶ tateProfinite C 2 :=
    cup ≫ eqToHom (by rw [hdeg])
  -- uncurry the `ModuleCat ℤ` tensor by hand into a bi-additive map `↥ →+ ↥ →+ ℚ/ℤ`.
  exact
    { toFun := fun x =>
        { toFun := fun y => invG C fmC hCd (ModuleCat.Hom.hom cupCast (x ⊗ₜ[ℤ] y))
          map_zero' := by simp
          map_add' := fun y y' => by simp [TensorProduct.tmul_add] }
      map_zero' := by ext y; simp
      map_add' := fun x x' => by
        ext y
        simp [TensorProduct.add_tmul] }

/-- The defining value of `dualityPairing₁` (its rfl API lemma). -/
theorem dualityPairing₁_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    (x : ↥(tateProfinite (homRep A C) 1)) (y : ↥(tateProfinite A 1)) :
    dualityPairing₁ A C fmC hCd x y =
      invG C fmC hCd (ModuleCat.Hom.hom
        (Classical.choose (ContinuousCohomology.exists_profiniteCupPairingPos
            (homRep A C) A C (groupCohomology.evalPairing A C) 1 1 le_rfl le_rfl) ≫
          eqToHom (by rw [show (1 : ℤ) + 1 = 2 by norm_num]))
        (x ⊗ₜ[ℤ] y)) :=
  rfl

/-- **The finite-layer duality pairing** for `i = 1` (`dual:topological-pairing`(b),
the `⟨-,-⟩₁` at the layer `U`): the ordinary both-positive finite-layer cup
`profiniteLayerCupPos (homRep A C) A C (evalPairing A C) 1 1 … U`
(`H¹(G/U,Hom(A,C)^U) ⊗ H¹(G/U,A^U) ⟶ H²(G/U,C^U)`) followed by the finite-layer
invariant map `inv_{G/U} = invLayer C fmC U`.  Packaged as the bi-additive map on
the finite layers `H¹(G/U, Hom(A,C)^U) × H¹(G/U, A^U) → ℚ/ℤ`; uncurried by hand
as in `finiteLayerDualityPairing`.  This is a REAL term (no `describe : Prop`
tautology), per SOURCE.md faithfulness. -/
-- blueprint.tex dual:topological-pairing (b) (finite-layer both-positive pairing, i = 1)
noncomputable def finiteLayerDualityPairing₁ (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (U : OpenNormalSubgroup G) :
    ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) (1 : ℤ).toNat) →+
      ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (1 : ℤ).toNat) →+ QModZ := by
  classical
  haveI : ((U.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := U.isNormal'
  have hdeg : ((1 : ℤ) + 1).toNat = 2 := by omega
  have hobj : groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) ((1 : ℤ) + 1).toNat
      = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 := by rw [hdeg]
  -- `x_U ∪ y_U : H¹(G/U,Hom(A,C)^U) ⊗ H¹(G/U,A^U) ⟶ H²(G/U,C^U)` (ordinary both-positive cup).
  let plc :
      MonoidalCategory.tensorObj
          (groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) (1 : ℤ).toNat)
          (groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (1 : ℤ).toNat) ⟶
        groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 :=
    ContinuousCohomology.profiniteLayerCupPos (homRep A C) A C (groupCohomology.evalPairing A C)
      1 1 le_rfl le_rfl U ≫
      eqToHom hobj
  exact
    { toFun := fun a =>
        { toFun := fun b =>
            ((invLayer C fmC U.toOpenSubgroup (ModuleCat.Hom.hom plc (a ⊗ₜ[ℤ] b))
                : cyclicTarget _) : QModZ)
          map_zero' := by rw [TensorProduct.tmul_zero, map_zero, map_zero]; rfl
          map_add' := fun b b' => by
            rw [TensorProduct.tmul_add, map_add, map_add]; rfl }
      map_zero' := by
        ext b
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
        rw [TensorProduct.zero_tmul, map_zero, map_zero]; rfl
      map_add' := fun a a' => by
        ext b
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply]
        rw [TensorProduct.add_tmul, map_add, map_add]; rfl }

omit [TotallyDisconnectedSpace G] in
/-- The defining value of `finiteLayerDualityPairing₁` (its rfl API lemma). -/
theorem finiteLayerDualityPairing₁_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (U : OpenNormalSubgroup G)
    (a : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) (1 : ℤ).toNat))
    (b : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (1 : ℤ).toNat)) :
    finiteLayerDualityPairing₁ A C fmC U a b =
      ((invLayer C fmC U.toOpenSubgroup
        (ModuleCat.Hom.hom (ContinuousCohomology.profiniteLayerCupPos (homRep A C) A C
              (groupCohomology.evalPairing A C) 1 1 le_rfl le_rfl U ≫
            eqToHom (by rw [show ((1 : ℤ) + 1).toNat = 2 by omega]))
          (a ⊗ₜ[ℤ] b)) : cyclicTarget _) : QModZ) :=
  rfl

/-- **Finite-layer reflection of `dualityPairing₁`** (`dual:topological-pairing`(b),
regime `i = 1`).  For every open normal `U`, the whole-group pairing `⟨x, y⟩₁`
evaluated on classes `x = inf(x_U)`, `y = inf(y_U)` **both** inflated from the
finite layer equals the finite-layer duality pairing `inv_{G/U}(x_U ∪ y_U)`.
Since both factors are positive (ordinary cohomology, inflation colimits), both
legs are inflated by the colimit coprojection `tateProfiniteι` — this is the
profinite reflection of the ordinary both-positive cup
`x ∪ y = inf(x_U ∪ y_U)` (`exists_profiniteCupPairingPos`'s finite-layer
characterization) composed with the invariant-map leg compatibility
`inv ∘ inf = incl ∘ inv_{G/U}`.  It pins `dualityPairing₁` down without any
tautological stand-in (SOURCE.md faithfulness).

Proof deferred to `dual-3`; it ties together the double-colimit finite-layer
characterization (`Classical.choose_spec` of `exists_profiniteCupPairingPos`,
both factors inflated via `tateProfiniteι`) and `FormationModule.invMap_exists`'s
leg compatibility transported along `tateProfinite_two_continuousApex_addEquiv`,
followed by `inv_{G/U} = invLayer C fmC U`. -/
-- blueprint.tex dual:topological-pairing (b) (⟨x,y⟩₁ = inv_{G/U}(x_U ∪ y_U), i = 1)
theorem dualityPairing₁_reflection (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    (U : OpenNormalSubgroup G)
    (xU : ↥(groupCohomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) (1 : ℤ).toNat))
    (yU : ↥(groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (1 : ℤ).toNat)) :
    dualityPairing₁ A C fmC hCd
        (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι (homRep A C) 1 (by omega) U) xU)
        (ModuleCat.Hom.hom (ContinuousCohomology.tateProfiniteι A 1 (by omega) U) yU)
      = finiteLayerDualityPairing₁ A C fmC U xU yU := by
  classical
  have hdegℤ : (1 : ℤ) + 1 = 2 := by norm_num
  have hdegN : ((1 : ℤ) + 1).toNat = 2 := by omega
  have hobj : groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) ((1 : ℤ) + 1).toNat
      = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) 2 := by rw [hdegN]
  have hchar := Classical.choose_spec (ContinuousCohomology.exists_profiniteCupPairingPos
      (homRep A C) A C (groupCohomology.evalPairing A C) 1 1 le_rfl le_rfl) U
  have hcharApp := ConcreteCategory.congr_hom hchar (xU ⊗ₜ[ℤ] yU)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at hcharApp
  -- Reduce the LHS `dualityPairing₁` application to `invG (cupCast (inf x_U ⊗ inf y_U))`.
  rw [dualityPairing₁_apply]
  rw [ModuleCat.comp_apply, hcharApp,
    tateProfiniteι_deg_cast C (by omega) hdegℤ U (by rw [hdegℤ]) hobj,
    invG_tateProfiniteι]
  -- Reduce the RHS `finiteLayerDualityPairing₁` application to the same `invLayer` value.
  rw [finiteLayerDualityPairing₁_apply]
  rw [ModuleCat.comp_apply]

/-- **The adjoint pairing map** `θ₁` for `i = 1` (`dual:topological-pairing`(b)):
`θ₁(x) = ⟨x,-⟩₁ ∈ Ĥ¹(G,A)^∨`, the adjoint of the ordinary both-positive duality
pairing `dualityPairing₁`.  As an abstract additive map this *is*
`dualityPairing₁`, whose codomain `Ĥ¹(G,A) →+ QModZ` is the underlying group of
the dual — matching `thetaLeZero`/`thetaGeTwo`.  (The topological/continuity
refinement of the codomain is deferred to `dual-1-3`.) -/
-- blueprint.tex dual:topological-pairing (b) (adjoint pairing θᵢ, i = 1)
@[implicit_reducible]
noncomputable def thetaOne (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) :
    ↥(tateProfinite (homRep A C) 1) →+ ↥(tateProfinite A 1) →+ QModZ :=
  dualityPairing₁ A C fmC hCd

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The degree-2 finite-layer class group is finite** (`cf:inv-map`, `cf:axioms`):
`H²(G/V, C^V)` is finite, because for a class formation the invariant map
`inv_{G/V} : H²(G/V, C^V) ≃ (1/[G:V])ℤ/ℤ ≅ ℤ/[G:V]ℤ` is an isomorphism onto the
**finite** cyclic target.  This is what makes the invariant-map leg of the
finite-layer duality character continuous automatically (discrete finite codomain). -/
-- blueprint.tex cf:inv-map (H²(G/V,C^V) ≅ (1/[G:V])ℤ/ℤ finite)
theorem finiteLayerClassGroup_finite (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (V : OpenNormalSubgroup G) :
    Finite ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2) := by
  have : ((V.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := V.isNormal'
  have hne : ((V.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index ≠ 0 := by
    have := fmC.index_ne_zero (⊤ : OpenSubgroup G) V.toOpenSubgroup le_top
    rwa [layerIndex_top] at this
  have : NeZero ((V.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index := ⟨hne⟩
  have : Finite ↥(cyclicTarget ((V.toOpenSubgroup : OpenSubgroup G) : Subgroup G).index) :=
    Finite.of_equiv _ (cyclicTargetAddEquivZMod hne).toEquiv.symm
  exact Finite.of_equiv _ (invLayer C fmC V.toOpenSubgroup).toEquiv.symm
end TateCohomology
