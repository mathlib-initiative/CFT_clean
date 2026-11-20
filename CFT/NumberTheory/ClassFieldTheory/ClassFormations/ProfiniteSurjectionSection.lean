/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Continuous set-sections of surjections of profinite additive groups

This module records the standard **continuous-section** theorem for profinite
groups, phrased additively for the level-compact Tate coefficient modules:

> A continuous surjective additive-group homomorphism `f : M → N` between compact
> Hausdorff totally-disconnected (profinite) topological additive groups admits a
> continuous *set-theoretic* section `s : N → M` (a continuous map, not
> necessarily additive) with `f ∘ s = id`.

It is the compact-module prerequisite behind the Tate `tateδ` continuity engine:
the blueprint's assertion (`\label{cf:tate-les-lc}`(i), blueprint.tex
~7250–7356) that *sections of surjections of compact modules are continuous*.

## Why this is a genuine theorem (not automatic)

A general continuous surjection of compact Hausdorff spaces need **not** admit a
continuous section (there are counterexamples already for compact metric
spaces). What makes the section exist here is the *profinite group* structure:
the classical fact that every continuous epimorphism of profinite groups splits
continuously as a map of topological spaces (equivalently, admits a continuous
transversal). The section is only set-theoretic — it is generally **not** an
additive homomorphism, since the extension `0 → ker f → M → N → 0` need not
split as groups.

## Provenance / citation

This is a named standard result:

* Serre, *Galois Cohomology*, I §1.2, Prop. 1 (existence of a continuous
  section of a profinite surjection);
* Ribes–Zalesskii, *Profinite Groups* (2nd ed.), Prop. 2.2.2.

## Reuse audit (Mathlib-absent)

Searched: `Mathlib/Topology/Category/Profinite/{Projective,EffectiveEpi}.lean`
(projectives in `Profinite` are the extremally disconnected spaces, so a general
profinite object is *not* projective — this does not give the section),
`Mathlib/Topology/Algebra/ClopenNhdofOne.lean` and the profinite-group category,
and for `Continuous`/`Function.RightInverse` section lemmas throughout
`Mathlib/Topology`. Mathlib has no continuous-section-of-profinite-surjection
lemma. The naive route "assemble a section as a cofiltered limit of finite-level
sections" fails: continuous (locally constant) sections do **not** form a closed
subset of the pointwise-limit space, and the finite-level sections `N/f(U) →
M/U` do not descend along the transition maps (they refine the *wrong* way), so
`nonempty_sections_of_finite_cofiltered_system` does not apply directly. The
actual proof is the transfinite/Zorn refinement of Serre / Ribes–Zalesskii.

Per `SOURCE.md` sorry-policy clause 2 (genuinely external and Mathlib-absent
standard fact, invoked as such by the blueprint) it is stated faithfully and
was closed with a `cited` sorry (as the repository still does for
`nonempty_continuousNormalizedSection_of_finite_kernel` in
`CFT/Foundations/ExtensionClassification.lean`) until the proof below.

## Proof

The proof here is Serre's Zorn refinement, written without quotient spaces. A
*section datum* (`SectionData`) is a pair `(S, T)`: a subgroup `S ≤ ker f` and a closed
set `T ⊆ M`, stable under `S`, meeting every fibre of `f` in exactly one `S`-coset.
Chains have lower bounds (intersect; Cantor's intersection theorem in the compact `M`),
so Zorn gives a minimal datum. If `S ≠ ⊥`, pick `s₀ ∈ S \ {0}` and an open subgroup `U`
missing `s₀` (`IsTopologicalAddGroup.exist_openAddSubgroup_sub_clopen_nhds_of_zero`);
cutting `T` down to a closed union of `U`-cosets meeting every coset of `S + U` in one
`U`-coset gives the smaller datum `(S ⊓ U, T ∩ C)`. Hence `S = ⊥`, so `f|T` is a
continuous bijection from a compact space onto a Hausdorff one, whose inverse is the
section (`Continuous.continuous_symm_of_equiv_compact_to_t2`).
-/

@[expose] public section

namespace ClassFieldTheory

universe u v

section ContinuousSectionAux

variable {M : Type u} [AddCommGroup M] [TopologicalSpace M]
  {N : Type v} [AddCommGroup N]

/-- Book-keeping for the Zorn argument behind
`exists_continuous_section_of_surjective_profinite` (Serre, *Galois Cohomology* I §1.2
Prop. 1, written without quotient spaces): the closed set `T ⊆ M` is stable under
translation by the subgroup `S ≤ ker f`, meets every fibre of `f`, and meets each fibre in a
single `S`-coset. For `S = ⊥` the restriction `f|T` is bijective, and its inverse is the
section. -/
private structure SectionData (f : M →+ N) (p : AddSubgroup M × Set M) : Prop where
  isClosed : IsClosed p.2
  le_ker : p.1 ≤ f.ker
  add_mem : ∀ x ∈ p.2, ∀ s ∈ p.1, x + s ∈ p.2
  surj : ∀ y, ∃ x ∈ p.2, f x = y
  sub_mem : ∀ x ∈ p.2, ∀ x' ∈ p.2, f x = f x' → x - x' ∈ p.1

/-- A nonempty chain of section data has a lower bound: intersect the subgroups and the
closed sets. Surjectivity of the intersection is Cantor's intersection theorem in the
compact space `M`. -/
private theorem SectionData.exists_lowerBound [CompactSpace M] [TopologicalSpace N]
    [T2Space N] {f : M →+ N} (hf : Continuous f)
    (c : Set (AddSubgroup M × Set M)) (hc : c ⊆ {p | SectionData f p})
    (hchain : IsChain (· ≥ ·) c) (q : AddSubgroup M × Set M) (hq : q ∈ c) :
    ∃ lb ∈ {p | SectionData f p}, ∀ z ∈ c, lb ≤ z := by
  refine ⟨(⨅ p ∈ c, p.1, ⋂ p ∈ c, p.2), ⟨?_, ?_, ?_, ?_, ?_⟩, fun z hz ↦
    ⟨iInf₂_le z hz, Set.biInter_subset_of_mem hz⟩⟩
  · exact isClosed_biInter fun p hp ↦ (hc hp).isClosed
  · exact (iInf₂_le q hq).trans (hc hq).le_ker
  · intro x hx s hs
    simp only [Set.mem_iInter, AddSubgroup.mem_iInf] at hx hs ⊢
    exact fun p hp ↦ (hc hp).add_mem x (hx p hp) s (hs p hp)
  · intro y
    have : Nonempty c := ⟨⟨q, hq⟩⟩
    have hcl : ∀ p : c, IsClosed (p.val.2 ∩ f ⁻¹' {y}) := fun p ↦
      (hc p.property).isClosed.inter (isClosed_singleton.preimage hf)
    have hdir : Directed (· ⊇ ·) (fun p : c ↦ p.val.2 ∩ f ⁻¹' {y}) := by
      rintro ⟨p, hp⟩ ⟨p', hp'⟩
      rcases eq_or_ne p p' with rfl | hne
      · exact ⟨⟨p, hp⟩, le_rfl, le_rfl⟩
      rcases hchain hp hp' hne with h | h
      · exact ⟨⟨p', hp'⟩, Set.inter_subset_inter_left _ h.2, le_rfl⟩
      · exact ⟨⟨p, hp⟩, le_rfl, Set.inter_subset_inter_left _ h.2⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun p : c ↦ p.val.2 ∩ f ⁻¹' {y}) hdir (fun p ↦ (hc p.property).surj y)
      (fun p ↦ (hcl p).isCompact) hcl
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Subtype.forall] at hx
    exact ⟨x, Set.mem_iInter₂.2 fun p hp ↦ (hx p hp).1, (hx q hq).2⟩
  · intro x hx x' hx' hxx'
    simp only [Set.mem_iInter, AddSubgroup.mem_iInf] at hx hx' ⊢
    exact fun p hp ↦ (hc hp).sub_mem x (hx p hp) x' (hx' p hp) hxx'

omit [TopologicalSpace M] in
/-- A choice of coset representatives for `V`, as a function `M → M`: `r x ∈ x + V`, and `r`
is constant on `V`-cosets. -/
private theorem exists_cosetRep (V : AddSubgroup M) :
    ∃ r : M → M, (∀ x, r x - x ∈ V) ∧ ∀ x v, v ∈ V → r (x + v) = r x := by
  refine ⟨fun x ↦ (QuotientAddGroup.mk x : M ⧸ V).out, fun x ↦ ?_, fun x v hv ↦ ?_⟩
  · obtain ⟨v, hv⟩ := QuotientAddGroup.mk_out_eq_add V x
    simp only [hv, add_sub_cancel_left, v.property]
  · exact congrArg Quotient.out (QuotientAddGroup.eq.2 (by simpa using V.neg_mem hv))

/-- A set that is a union of cosets of an open subgroup `U` is closed (its complement is a
union of `U`-cosets too). -/
private theorem isClosed_of_forall_sub_mem [IsTopologicalAddGroup M] (U : OpenAddSubgroup M)
    {C : Set M} (key : ∀ x y, y - x ∈ U → (x ∈ C ↔ y ∈ C)) : IsClosed C :=
  isOpen_compl_iff.1 <| isOpen_iff_forall_mem_open.2 fun x hx ↦
    ⟨{y | y - x ∈ U}, fun y hy hyC ↦ hx ((key x y hy).2 hyC),
      U.isOpen.preimage (continuous_sub_right x), by simp⟩

/-- The refinement step: if `(S, T)` is section data and `U` is an open subgroup, then
`(S ⊓ U, T ∩ C)` is section data, where `C` is a clopen union of `U`-cosets meeting every
coset of `S ⊔ U` in exactly one `U`-coset (Serre's fibre product
`M/(S ∩ U) ≅ M/S ×_{M/(S+U)} M/U`, with a set-section of `M/U → M/(S+U)`). -/
private theorem SectionData.exists_refine [IsTopologicalAddGroup M] {f : M →+ N}
    {S : AddSubgroup M} {T : Set M} (hST : SectionData f (S, T)) (U : OpenAddSubgroup M) :
    ∃ C : Set M, SectionData f (S ⊓ U.toAddSubgroup, T ∩ C) := by
  set V : AddSubgroup M := S ⊔ U.toAddSubgroup
  -- `r x` is a chosen representative of the coset `x + V`.
  obtain ⟨r, hr, hrV⟩ := exists_cosetRep V
  have hSV : ∀ s ∈ S, s ∈ V := fun s hs ↦ AddSubgroup.mem_sup_left hs
  have hUV : ∀ u ∈ U, u ∈ V := fun u hu ↦ AddSubgroup.mem_sup_right hu
  set C : Set M := {x | x - r x ∈ U}
  have key : ∀ x y, y - x ∈ U → (x ∈ C ↔ y ∈ C) := fun x y hxy ↦ by
    have hy : y = x + (y - x) := by abel
    simp only [C, Set.mem_ofPred_eq]
    rw [hy, hrV x _ (hUV _ hxy)]
    constructor
    · intro hx
      simpa [add_sub_right_comm] using U.add_mem hx hxy
    · intro hx
      have := U.sub_mem hx hxy
      rwa [add_sub_right_comm, add_sub_cancel_right] at this
  have hCclosed : IsClosed C := isClosed_of_forall_sub_mem U key
  refine ⟨C, hST.isClosed.inter hCclosed, inf_le_left.trans hST.le_ker, ?_, ?_, ?_⟩
  · rintro x ⟨hxT, hxC⟩ s hs
    rw [AddSubgroup.mem_inf] at hs
    exact ⟨hST.add_mem x hxT s hs.1, (key x (x + s) (by simpa using hs.2)).1 hxC⟩
  · intro y
    obtain ⟨x, hxT, rfl⟩ := hST.surj y
    obtain ⟨s, hs, u, hu, hsu⟩ := AddSubgroup.mem_sup.1 (hr x)
    refine ⟨x + s, ⟨hST.add_mem x hxT s hs, ?_⟩, ?_⟩
    · change x + s - r (x + s) ∈ U
      rw [hrV x s (hSV s hs)]
      have : x + s - r x = -u := by rw [← sub_eq_iff_eq_add'.2 hsu.symm]; abel
      rw [this]
      exact U.neg_mem hu
    · rw [map_add, hST.le_ker hs, add_zero]
  · rintro x ⟨hxT, hxC⟩ x' ⟨hx'T, hx'C⟩ hxx'
    have hS := hST.sub_mem x hxT x' hx'T hxx'
    refine AddSubgroup.mem_inf.2 ⟨hS, ?_⟩
    have hrx : r x = r x' := by
      have := hrV x' (x - x') (hSV _ hS)
      rwa [add_sub_cancel] at this
    have : x - x' = (x - r x) - (x' - r x') := by rw [hrx]; abel
    rw [this]
    exact U.sub_mem hxC hx'C

end ContinuousSectionAux

/-- **Continuous set-section of a surjection of profinite additive groups**
(blueprint `cf:tate-les-lc`(i), blueprint.tex ~7250–7356: "sections of
surjections of compact modules are continuous").

Let `M`, `N` be compact Hausdorff totally-disconnected (profinite) topological
additive groups and `f : M →+ N` a continuous surjective additive-group
homomorphism. Then `f` admits a continuous set-theoretic section: a continuous
map `s : N → M` (not required to be additive) with `f (s y) = y` for all `y`,
i.e. `Function.RightInverse s f`.

This is the classical continuous-splitting theorem for profinite groups
(Serre, *Galois Cohomology* I §1.2 Prop. 1; Ribes–Zalesskii, *Profinite Groups*
Prop. 2.2.2), proved by Zorn's lemma on section data (`SectionData`). -/
-- blueprint.tex cf:tate-les-lc(i) (continuous sections of surjections of compact modules)
theorem exists_continuous_section_of_surjective_profinite
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
    {N : Type v} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]
    (f : M →+ N) (hf : Continuous f) (hsurj : Function.Surjective f) :
    ∃ s : N → M, Continuous s ∧ Function.RightInverse s f := by
  -- Serre, Galois Cohomology I.1.2 Prop. 1; Ribes-Zalesskii, Profinite Groups 2.2.2.
  -- Zorn: a minimal section datum `(S, T)` (see `SectionData`) below `(ker f, M)` ...
  obtain ⟨⟨S, T⟩, -, hmin⟩ := zorn_ge_nonempty₀ {p : AddSubgroup M × Set M | SectionData f p}
    (fun c hc hchain q hq ↦ SectionData.exists_lowerBound hf c hc hchain q hq) (f.ker, Set.univ)
    ⟨isClosed_univ, le_rfl, fun _ _ _ _ ↦ Set.mem_univ _,
      fun y ↦ (hsurj y).imp fun _ hx ↦ ⟨Set.mem_univ _, hx⟩,
      fun x _ x' _ h ↦ by rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]⟩
  have hST : SectionData f (S, T) := hmin.prop
  -- ... has `S = ⊥`: otherwise an open subgroup `U` missing some `s₀ ∈ S` refines it.
  have hbot : ∀ s ∈ S, s = 0 := by
    intro s₀ hs₀
    by_contra hne
    obtain ⟨W, hW, h0W, hs₀W⟩ := exists_isClopen_of_totally_separated (Ne.symm hne)
    obtain ⟨U, hUW⟩ := IsTopologicalAddGroup.exist_openAddSubgroup_sub_clopen_nhds_of_zero hW h0W
    obtain ⟨C, hC⟩ := hST.exists_refine U
    have hle := hmin.2 hC ⟨inf_le_left, Set.inter_subset_left⟩
    exact hs₀W (hUW (AddSubgroup.mem_inf.1 (hle.1 hs₀)).2)
  -- Then `f|T : T → N` is a continuous bijection from a compact space to a Hausdorff one.
  have : CompactSpace T := isCompact_iff_compactSpace.1 hST.isClosed.isCompact
  have hbij : Function.Bijective (fun x : T ↦ f x) :=
    ⟨fun x x' h ↦ Subtype.ext (sub_eq_zero.1 (hbot _ (hST.sub_mem x x.property x' x'.property h))),
      fun y ↦ (hST.surj y).elim fun x hx ↦ ⟨⟨x, hx.1⟩, hx.2⟩⟩
  have he : Continuous (Equiv.ofBijective _ hbij) := by
    rw [Equiv.coe_ofBijective]
    exact hf.comp continuous_subtypeVal
  exact ⟨fun y ↦ ((Equiv.ofBijective _ hbij).symm y : M),
    continuous_subtypeVal.comp he.continuous_symm_of_equiv_compact_to_t2,
    fun y ↦ Equiv.ofBijective_apply_symm_apply _ hbij y⟩

end ClassFieldTheory
